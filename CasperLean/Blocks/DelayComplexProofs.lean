import CasperLean.Blocks.DelayComplexComplete

namespace Casper.Blocks
open Casper.HW

@[simp] theorem dcDefault_sample (xs : Array (Array (Option TV))) (T k t : ℕ) :
    ((xs[k]?.getD (dcNone T))[t]?).getD none =
      (xs[k]?.bind (·[t]?)).getD none := by
  cases h : xs[k]? <;> simp [h,dcNone,Array.getElem?_replicate]
  split <;> rfl

def dcRe (p : DelayComplexP) (v : ℕ → TV) (s : ℕ) : ℕ :=
  (v s).bits / 2^((v s).ty.w-p.nBits) % 2^p.nBits

def dcIm (p : DelayComplexP) (v : ℕ → TV) (s : ℕ) : ℕ :=
  (v s).bits % 2^p.nBits

/-- Prefix interface admissibility concerns inputs only. Arbitrary signedness,
Boolean metadata, binary points, raw payloads and all widths at least n are admitted. -/
def DelayComplexInput (p : DelayComplexP) (ins : Array (Array (Option TV)))
    (T : ℕ) (v : ℕ → TV) : Prop :=
  ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (v s) ∧ p.nBits ≤ (v s).ty.w

theorem dcPart_values (p : DelayComplexP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (v : ℕ → TV) (hx : DelayComplexInput p ins T v) (ht : t≤T) :
    (dcPart p ins T 0)[t]?.getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},dcRe p v t⟩ ∧
    (dcPart p ins T 1)[t]?.getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},dcIm p v t⟩ := by
  have h := cToRi_complete_sem p.nBits p.binPt 64 T t #[dcInput ins T] ht
  have hh := hx t ht
  simpa [CToRiSample,dcInput,show t<T+1 by omega,hh.1,hh.2,
    dcPart,dcSplit,dcRe,dcIm] using h

/-- Actual child executables, not assumed child correctness: the BRAM proof
uses counter/ring/RAM execution, the slice proof uses its generated Delay. -/
theorem dcChild_value (p : DelayComplexP) (hp : DelayComplexValid p) (hd : p.delay ≠ 0)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) (ht : t≤T) :
    (((delayComplexChildSem p ins T)[0]?).bind (·[t]?)).getD none =
      some ⟨ty,delayed p.delay 0 x t⟩ := by
  cases hb : p.useBram with
  | false =>
    simpa [delayComplexChildSem,delayComplexChild,hb] using
      delaySlrSync_value p.delay hd ins T t ty x hx ht
  | true =>
    have hg : p.bramLatency+1<p.delay := (hp hb).resolve_left hd
    simpa [delayComplexChildSem,delayComplexChild,hb] using
      delayBramSync_sem_value p.delay p.bramLatency false hg 64 T t ins ty x hx ht

theorem dcDelay_values (p : DelayComplexP) (hp : DelayComplexValid p) (hd : p.delay ≠ 0)
    (ins : Array (Array (Option TV))) (T t : ℕ) (v : ℕ → TV)
    (hx : DelayComplexInput p ins T v) (ht : t≤T) :
    (dcDelay p ins T 0)[t]?.getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.delay 0 (dcRe p v) t⟩ ∧
    (dcDelay p ins T 1)[t]?.getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},delayed p.delay 0 (dcIm p v) t⟩ := by
  constructor
  · simpa [dcDelay] using dcChild_value p hp hd #[dcPart p ins T 0] T t
      {w:=p.nBits,arith:=.signed,bp:=p.binPt} (dcRe p v)
      (by intro s hs; simpa using (dcPart_values p ins T s v hx hs).1) ht
  · simpa [dcDelay] using dcChild_value p hp hd #[dcPart p ins T 1] T t
      {w:=p.nBits,arith:=.signed,bp:=p.binPt} (dcIm p v)
      (by intro s hs; simpa using (dcPart_values p ins T s v hx hs).2) ht

/-- Independent result specification: ordered real upper field and imaginary
lower field, exact delay and canonical unsigned packing metadata. -/
def DelayComplexSample (p : DelayComplexP) (v : ℕ → TV) (t : ℕ) (out : Option TV) : Prop :=
  out = some ⟨{w:=p.nBits+p.nBits},
    (if t<p.delay then 0 else
      ((v (t-p.delay)).bits / 2^((v (t-p.delay)).ty.w-p.nBits) % 2^p.nBits) * 2^p.nBits +
      (v (t-p.delay)).bits % 2^p.nBits)⟩

theorem delayComplex_complete (p : DelayComplexP) (hp : DelayComplexValid p)
    (hd : p.delay ≠ 0) (ins : Array (Array (Option TV))) (T t : ℕ)
    (v : ℕ → TV) (hx : DelayComplexInput p ins T v) (ht : t≤T) :
    DelayComplexSample p v t
      ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none) := by
  rw [delayComplex_run]
  simp only [Array.getElem?_singleton, ↓reduceIte, Option.bind_some, dcDefault_sample]
  have h := riToC_complete_sample T t #[dcDelay p ins T 0,dcDelay p ins T 1] ht
  have hdv := dcDelay_values p hp hd ins T t v hx ht
  simp only [Array.getElem?_singleton,Array.getElem?_push,Array.size_singleton,
    Nat.reduceLT,Option.bind_some] at h
  simp [RiToCSample,hdv.1,hdv.2] at h
  change _ = _ at h
  change _ = _
  have ho : ((dcJoin p ins T)[0]?.bind (·[t]?)).getD none =
    some ⟨{w:=p.nBits+p.nBits},
      delayed p.delay 0 (dcRe p v) t * 2^p.nBits + delayed p.delay 0 (dcIm p v) t⟩ := by
    simpa only [dcJoin,Netlist.sem] using h
  rw [ho]
  by_cases hs : t<p.delay
  · simp [hs,delayed_of_lt 0 (dcRe p v) hs,delayed_of_lt 0 (dcIm p v) hs]
  · simp [hs,delayed_of_le 0 (dcRe p v) (by omega : p.delay≤t),
      delayed_of_le 0 (dcIm p v) (by omega : p.delay≤t),dcRe,dcIm]

/-- Exhaustive parameter partition: the exact BRAM init error is proved on
its entire invalid domain; every other parameter record generates the drawing. -/
theorem delayComplex_parameter_partition (p : DelayComplexP) :
    ((p.useBram=true ∧ p.delay≠0 ∧ p.delay≤p.bramLatency+1) ∧
      delayComplex p = .error
        "delay_bram_init: delay value must be greater than BRAM Latency + 1") ∨
    (DelayComplexValid p ∧ delayComplex p = .ok (delayComplexDrawing p)) := by
  by_cases h : p.useBram=true ∧ p.delay≠0 ∧ p.delay≤p.bramLatency+1
  · exact Or.inl ⟨h,by simp [delayComplex,h]⟩
  · have hv : DelayComplexValid p := by
      intro hb
      by_cases hz : p.delay=0
      · exact Or.inl hz
      · exact Or.inr (by by_contra hn; exact h ⟨hb,hz,by omega⟩)
    exact Or.inr ⟨hv,delayComplex_generate p hv⟩

/-- Zero is a successful no-storage drawing, with no output from either child. -/
theorem dcChild_zero (p : DelayComplexP) (hz : p.delay=0)
    (ins : Array (Array (Option TV))) (T : ℕ) : delayComplexChildSem p ins T = #[] := by
  cases hb : p.useBram with
  | false => simpa only [delayComplexChildSem,delayComplexChild,hb,Bool.false_eq_true,↓reduceIte,hz] using
      delaySlrSync_zero ins T
  | true =>
    unfold delayComplexChildSem delayComplexChild
    simp only [hb,↓reduceIte,delayBramSyncParams,hz,delayBram,Int.natCast_zero,
      beq_self_eq_true,↓reduceIte]
    change (Netlist.mk [] [] _).run ins T = #[]
    simp [Netlist.run]

theorem delayComplex_zero (p : DelayComplexP) (hz : p.delay=0)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t≤T) :
    ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none) = none := by
  rw [delayComplex_run]
  simp only [Array.getElem?_singleton, ↓reduceIte, Option.bind_some, dcDefault_sample]
  have h := riToC_complete_sample T t #[dcNone T,dcNone T] ht
  have hz0 : dcDelay p ins T 0 = dcNone T := by simp [dcDelay,dcChild_zero p hz]
  have hz1 : dcDelay p ins T 1 = dcNone T := by simp [dcDelay,dcChild_zero p hz]
  simpa [dcJoin,Netlist.sem,hz0,hz1,RiToCSample,dcNone,Array.getElem?_replicate,
    show t<T+1 by omega] using h

/-- Exhaustive supported resolved-domain split, including the legitimate empty
startup configuration. No legal branch is removed by a positive-delay premise. -/
theorem delayComplex_all_modes (p : DelayComplexP) (hp : DelayComplexValid p)
    (ins : Array (Array (Option TV))) (T t : ℕ) (v : ℕ → TV)
    (hx : DelayComplexInput p ins T v) (ht : t≤T) :
    (p.delay=0 ∧ ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none)=none) ∨
    (p.delay≠0 ∧ DelayComplexSample p v t
      ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none)) := by
  by_cases hz : p.delay=0
  · exact Or.inl ⟨hz,delayComplex_zero p hz ins T t ht⟩
  · exact Or.inr ⟨hz,delayComplex_complete p hp hz ins T t v hx ht⟩

/-- Public generator semantics, with the exact source guard and no fuel premise. -/
theorem delayComplex_sem_complete (p : DelayComplexP) (hp : DelayComplexValid p)
    (hd : p.delay≠0) (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (v : ℕ → TV) (hx : DelayComplexInput p ins T v) (ht : t≤T) :
    DelayComplexSample p v t
      (((Netlist.sem fuel (delayComplex p) ins T)[0]?.bind (·[t]?)).getD none) := by
  rw [delayComplex_generate p hp]
  exact delayComplex_complete p hp hd ins T t v hx ht

/-- Exact typed startup value for both implementations. -/
theorem delayComplex_startup (p : DelayComplexP) (hp : DelayComplexValid p)
    (hd : p.delay≠0) (ins : Array (Array (Option TV))) (T t : ℕ)
    (v : ℕ → TV) (hx : DelayComplexInput p ins T v) (ht : t≤T) (hs : t<p.delay) :
    ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none) =
      some ⟨{w:=p.nBits+p.nBits},0⟩ := by
  have h := delayComplex_complete p hp hd ins T t v hx ht
  simpa [DelayComplexSample,hs] using h

/-- Exact sample identity/order and timing after fill; width gaps and overlaps
are preserved from the two source slices. -/
theorem delayComplex_after (p : DelayComplexP) (hp : DelayComplexValid p)
    (hd : p.delay≠0) (ins : Array (Array (Option TV))) (T t : ℕ)
    (v : ℕ → TV) (hx : DelayComplexInput p ins T v) (ht : t≤T) (hs : p.delay≤t) :
    ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none) =
      some ⟨{w:=p.nBits+p.nBits},dcRe p v (t-p.delay)*2^p.nBits+dcIm p v (t-p.delay)⟩ := by
  have h := delayComplex_complete p hp hd ins T t v hx ht
  simpa [DelayComplexSample,dcRe,dcIm,show ¬t<p.delay by omega] using h

/-- No enable/reset pins or hidden parent bypass: the complete six-node parent
contains exactly one external input and one external output. -/
theorem delayComplex_interface (p : DelayComplexP) :
    (delayComplexDrawing p).blocks.length=6 ∧
    (delayComplexDrawing p).wires.length=6 ∧
    (delayComplexDrawing p).prim .din=some (.inport 1) ∧
    (delayComplexDrawing p).prim .dout=some (.outport 1) ∧
    (∀ b k, (b,.inport k) ∈ (delayComplexDrawing p).blocks → b=.din ∧ k=1) ∧
    (∀ b k, (b,.outport k) ∈ (delayComplexDrawing p).blocks → b=.dout ∧ k=1) := by
  simp [delayComplexDrawing,Netlist.prim,delayComplexChildPrim]

/-- Numerical and bit-field contract, including zero-width model fields. There
is no overflow, no exchange of real/imaginary fields, and no metadata residue
from the signed intermediate components. -/
theorem delayComplex_numerical (p : DelayComplexP) (hp : DelayComplexValid p)
    (hd : p.delay≠0) (ins : Array (Array (Option TV))) (T t : ℕ)
    (v : ℕ → TV) (hx : DelayComplexInput p ins T v) (ht : t≤T) :
    ∃ out, ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none)=some out ∧
      out.ty={w:=p.nBits+p.nBits} ∧ out.bits<2^(p.nBits+p.nBits) ∧
      out.bits / 2^p.nBits = delayed p.delay 0 (dcRe p v) t ∧
      out.bits % 2^p.nBits = delayed p.delay 0 (dcIm p v) t ∧
      out.val=(out.bits:ℤ) := by
  let r := delayed p.delay 0 (dcRe p v) t
  let i := delayed p.delay 0 (dcIm p v) t
  have hb : 0<2^p.nBits := by positivity
  have hr : r<2^p.nBits := by
    dsimp [r,delayed]
    split
    · exact Nat.mod_lt _ hb
    · exact hb
  have hi : i<2^p.nBits := by
    dsimp [i,delayed]
    split
    · exact Nat.mod_lt _ hb
    · exact hb
  have hv : ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none)=
      some ⟨{w:=p.nBits+p.nBits},r*2^p.nBits+i⟩ := by
    have h := delayComplex_complete p hp hd ins T t v hx ht
    by_cases hs : t<p.delay
    · simpa [DelayComplexSample,r,i,delayed,show ¬p.delay≤t by omega,hs] using h
    · simpa [DelayComplexSample,r,i,delayed,show p.delay≤t by omega,hs,dcRe,dcIm] using h
  refine ⟨_,hv,rfl,?_,?_,?_,?_⟩
  · rw [Nat.pow_add]
    have hm := Nat.mul_le_mul_right (2^p.nBits) (show r+1≤2^p.nBits by omega)
    change r*2^p.nBits+i<2^p.nBits*2^p.nBits
    nlinarith
  · change (r*2^p.nBits+i)/2^p.nBits=r
    rw [Nat.mul_comm r,Nat.mul_add_div hb,Nat.div_eq_of_lt hi,Nat.add_zero]
  · change (r*2^p.nBits+i)%2^p.nBits=i
    simpa [Nat.mul_comm,Nat.mod_eq_of_lt hi] using
      Nat.mul_add_mod (2^p.nBits) r i
  · simp [TV.val,Casper.Fixed.ofBits]

/-- Nonempty canonical inputs produce a present typed output at every finite
cycle, for every supported nonzero delay and both storage implementations. -/
theorem delayComplex_productive (p : DelayComplexP) (hp : DelayComplexValid p)
    (hd : p.delay≠0) (hn : 0<p.nBits) (T t : ℕ) (ht : t≤T) :
    ∃ ins v out, DelayComplexInput p ins T v ∧
      (∀ s, 0<(v s).ty.w ∧ (v s).bits<2^(v s).ty.w) ∧
      ((((delayComplexDrawing p).run ins T)[0]?.bind (·[t]?)).getD none)=some out ∧
      out.ty={w:=p.nBits+p.nBits} := by
  let v : ℕ → TV := fun _ => ⟨{w:=p.nBits+p.nBits},0⟩
  let ins := #[(List.range (T+1)).toArray.map fun _ => some (v 0)]
  have hx : DelayComplexInput p ins T v := by
    intro s hs
    simp [ins,v,show s<T+1 by omega]
  have h := delayComplex_complete p hp hd ins T t v hx ht
  simp only [DelayComplexSample] at h
  refine ⟨ins,v,_,hx,?_,h,rfl⟩
  intro s
  exact ⟨by dsimp [v];omega,by dsimp [v];positivity⟩

/-- A temporal/nonidentity and field-order witness on an actual slice-storage
run: raw 1001 splits as real=10,imag=01, starts at zero, and returns 1001 at t=1. -/
theorem delayComplex_nonidentity :
    let p : DelayComplexP := ⟨1,2,-1,false,0⟩
    let ins := #[#[some (⟨{w:=4},9⟩ : TV),some (⟨{w:=4},9⟩ : TV)]]
    ((((delayComplexDrawing p).run ins 1)[0]?.bind (·[0]?)).getD none)=some ⟨{w:=4},0⟩ ∧
    ((((delayComplexDrawing p).run ins 1)[0]?.bind (·[1]?)).getD none)=some ⟨{w:=4},9⟩ := by
  let p : DelayComplexP := ⟨1,2,-1,false,0⟩
  let ins := #[#[some (⟨{w:=4},9⟩ : TV),some (⟨{w:=4},9⟩ : TV)]]
  let v : ℕ → TV := fun _ => ⟨{w:=4},9⟩
  have hp : DelayComplexValid p := by simp [DelayComplexValid,p]
  have hx : DelayComplexInput p ins 1 v := by
    intro s hs
    have h : s=0 ∨ s=1 := by omega
    rcases h with rfl|rfl <;> simp [ins,v,p]
  have h0 := delayComplex_complete p hp (by decide) ins 1 0 v hx (by omega)
  have h1 := delayComplex_complete p hp (by decide) ins 1 1 v hx (by omega)
  exact ⟨by simpa [DelayComplexSample,p,v] using h0,
    by simpa [DelayComplexSample,p,v] using h1⟩

end Casper.Blocks
