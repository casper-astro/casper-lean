/- The literal two-word static delay has a two-bit/four-word implementation.
On a continuously enabled fixed-type prefix, its data and the older
one-bit/two-word helper both give the same two-word delay. -/
import CasperLean.Blocks.DelayBramEnPlusBridge
import CasperLean.Blocks.CountLimitedEnabledProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem count_true (t : ℕ) : enabledCount (fun _ => true) t=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [enabledCount,ih]

private theorem bpe_lookup (ins : Array BpeStream) (T k s : ℕ) (hs : s≤T) :
    (bpeAt (bpeInput ins T k) T 0)[s]?.getD none=(ins[k]?.bind (·[s]?)).getD none := by
  rw [←spramInput_eq_sample]
  simp [bpeAt,bpeInput,runBlockStreams,spramInput,Array.getD_eq_getD_getElem?,show s<T+1 by omega]
  cases ins[k]? <;> simp

private theorem cnt_sample (w : ℕ) (hw : 1<2^w) (ins : Array BpeStream) (T : ℕ)
    (hen : ∀s≤T,(ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩)
    (t : ℕ) (ht : t≤T) :
    (((countLimitedSem w 1 true #[ins.getD 1 #[]] T)[0]?.getD #[])[t]?).getD none =
      some ⟨{w:=w},t%2⟩ := by
  have he : ∀s≤T,(#[ins.getD 1 #[]][0]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if (fun _ => true) s then 1 else 0⟩ := by
    intro s hs
    simp [Array.getD_eq_getD_getElem?,←spramInput_eq_sample,spramInput] at *
    exact hen s hs
  have h := countLimitedSem_enabled_value w 1 T t hw #[ins.getD 1 #[]]
    (fun _ => true) he ht
  simpa [countLimitedSem_eq, count_true,show t<T+1 by omega] using h

private theorem bpe_lib_one (ins : Array BpeStream) (T : ℕ)
    (ref : String) (ps : List (String × String)) (nin : ℕ)
    (sem : Array BpeStream → ℕ → BpeOutputs) (srcs : List BpeStream) :
    bpeAt (runBlockStreams ins T (.lib ref ps nin 1 sem) srcs) T 0 =
      (sem srcs.toArray T)[0]?.getD (Array.replicate (T+1) none) := by
  simp [bpeAt,runBlockStreams]

private theorem cnt_stream (ins : Array BpeStream) (T : ℕ) :
    bpeAt (bpeCount 2 ins T) T 0=
      (countLimitedSem 2 1 true #[ins.getD 1 #[]] T)[0]?.getD #[] := by
  have h := countLimitedSem_prefix 2 1 T true
    #[bpeAt (bpeInput ins T 1) T 0] #[ins.getD 1 #[]] (by
      intro s hs
      have hh := bpe_lookup ins T 1 s hs
      simp [spramInput,Array.getD_eq_getD_getElem?] at *
      cases hi : ins[1]? <;> simp [hi] at * <;> exact hh)
  unfold bpeCount delayBramEnPlusCounter
  rw [bpe_lib_one]
  change ((countLimitedSem 2 1 true #[bpeAt (bpeInput ins T 1) T 0] T)[0]?).getD
    (Array.replicate (T+1) none)=_
  rw [h]
  simp only [countLimitedSem_eq]
  rfl

/-- With continuously enabled, fixed-type data, the actual two-delay
static graph yields two storage cycles plus its output latency. -/
theorem delayBramEnPlus_two_source_value (L fuel : ℕ) (ins : Array BpeStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (he : ∀ s≤T,(ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩)
    (ht : t≤T) :
    ((Netlist.sem fuel (.ok (delayBramEnPlusDrawing 2 L)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (2+L) 0 x t⟩ := by
  let src := #[bpeAt (bpeCount 2 ins T) T 0,bpeAt (bpeInput ins T 0) T 0,
    bpeAt (bpeInput ins T 1) T 0]
  have ha : ∀ s≤T,(src[0]?.bind (·[s]?)).getD none=some ⟨{w:=2},s%2⟩ := by
    intro s hs
    simpa [src,cnt_stream] using cnt_sample 2 (by decide) ins T he s hs
  have hd : ∀ s≤T,(src[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    intro s hs
    simpa [src,bpe_lookup ins T 0 s hs] using hx s hs
  have hw : ∀ s≤T,(src[2]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩ := by
    intro s hs
    simpa [src,bpe_lookup ins T 1 s hs] using he s hs
  have hr := spramSem_sync_ring 4 2 L T (by decide) (by decide) src ty x
    {w:=2} (fun _ => ⟨{w:=1,bool:=true},1⟩) ha hd hw (by simp)
  have hram : bpeAt (bpeRam 2 L ins T) T 0 =
      (Array.range (T+1)).map (fun s => some ⟨ty,delayed (2+L) 0 x s⟩) := by
    unfold bpeRam delayBramEnPlusRam
    rw [bpe_lib_one]
    change (spramSem 4 L false src T)[0]?.getD (Array.replicate (T+1) none)=_
    rw [hr]
    simp
  rw [delayBramEnPlusDrawing_sem]
  simp [bpeOutputs,hram,show t<T+1 by omega]

/-- The older one-bit/two-word helper has the same data trace on the same
continuously enabled fixed-type prefix. -/
theorem delayBramEnPlus_two_helper_value (L : ℕ) (ins : Array BpeStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (he : ∀ s≤T,(ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩)
    (ht : t≤T) :
    ((delayBramEnPlusSem 2 L ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed (2+L) 0 x t⟩ := by
  let cnt := (countLimitedSem 1 1 true #[ins.getD 1 #[]] T)[0]?.getD #[]
  let src := #[cnt,ins.getD 0 #[],ins.getD 1 #[]]
  have ha : ∀ s≤T,(src[0]?.bind (·[s]?)).getD none=some ⟨{w:=1},s%2⟩ := by
    intro s hs
    simpa [src,cnt] using cnt_sample 1 (by decide) ins T he s hs
  have hd : ∀ s≤T,(src[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩ := by
    intro s hs
    have hh := hx s hs
    cases h : ins[0]? <;> simp [src,Array.getD_eq_getD_getElem?,h] at hh ⊢; exact hh
  have hw : ∀ s≤T,(src[2]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩ := by
    intro s hs
    have hh := he s hs
    cases h : ins[1]? <;> simp [src,Array.getD_eq_getD_getElem?,h] at hh ⊢; exact hh
  have hr := spramSem_sync_ring_value 2 2 L T t (by decide) (by decide) src ty x
    {w:=1} (fun _ => ⟨{w:=1,bool:=true},1⟩) ha hd hw (by simp) ht
  change ((spramSem 2 L false src T)[0]?.bind (·[t]?)).getD none=_
  exact hr

/-- Under that physical prefix, the actual static source drawing and the
older helper agree sample by sample, despite their different internal sizes. -/
theorem delayBramEnPlus_two_source_helper_value (L fuel : ℕ) (ins : Array BpeStream)
    (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T,(ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (he : ∀ s≤T,(ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},1⟩)
    (ht : t≤T) :
    ((Netlist.sem fuel (.ok (delayBramEnPlusDrawing 2 L)) ins T)[0]?.bind (·[t]?)).getD none =
      ((delayBramEnPlusSem 2 L ins T)[0]?.bind (·[t]?)).getD none := by
  rw [delayBramEnPlus_two_source_value L fuel ins T t ty x hx he ht,
    delayBramEnPlus_two_helper_value L ins T t ty x hx he ht]

end Casper.Blocks

