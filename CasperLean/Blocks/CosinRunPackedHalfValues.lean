/- Actual Float ROM lookup and packed-component execution for half-cycle cosin. -/
import CasperLean.Blocks.CosinRunPackedHalfInputs
import CasperLean.Blocks.BusRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Address-pipeline startup reads entry zero; it does not suppress ROM reads. -/
def cosinRunPackedHalfWordTrace (p : CosinP) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed p.bramLatency 0 (fun t => cosinRomWord p (p.tableBits+1)
    (delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunHalfAddress p false (theta s)) t))

def cosinRunPackedHalfComponent (p : CosinP) (q word : ℕ) : ℕ :=
  if q=0 then word / 2^p.nBits % 2^p.nBits else word % 2^p.nBits

def cosinRunPackedHalfFlagTrace (p : CosinP) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed (cosinRunAddressLatency p+p.bramLatency) 0 (fun s => cosinRunHalfFlagBit p false (theta s))

/-- Exact packed source execution, preserving sign control for unrestricted raw theta. -/
def cosinRunPackedHalfData (p : CosinP) (theta : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  delayed (p.negLatency+p.muxLatency) 0
    (cosinRunInvertSelected p (cosinRunPackedHalfFlagTrace p theta)
      (fun t => cosinRunPackedHalfComponent p q (cosinRunPackedHalfWordTrace p theta t)))

private theorem csph_rom_comb (p : CosinP) (a : ℕ) (ha : a<2^p.tableBits) :
    (cosinRunPackedHalfPrims p .rom).evalComb [⟨{w:=p.tableBits},a⟩] =
      some ⟨{w:=2*p.nBits},cosinRomWord p (p.tableBits+1) a⟩ := by
  simp [cosinRunPackedHalfPrims,Prim.evalComb,cosinRunPackedHalfWords,ha,
    Array.getD_eq_getD_getElem?]

variable (p : CosinP) (hb : 2≤p.tableBits) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include h0 h1 hx hb

/-- Primitive ROM output, including its own zero initialization and exact source vector lookup. -/
theorem cosinRunPackedHalfRom_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfRom p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nBits},cosinRunPackedHalfWordTrace p theta t⟩ := by
  let z := delayed (cosinRunAddressLatency p) 0 (fun s => cosinRunHalfAddress p false (theta s))
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunPackedHalfAddress p ins T false) T 1)[s]?.getD none=some ⟨{w:=p.tableBits},z s⟩ := by
    simpa [cosinRunAt,run_sample_default,z] using cosinRunPackedHalfAddress_value p hb h0 h1 ins T theta hx false s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (cosinRunPackedHalfPrims p .rom).evalComb [⟨{w:=p.tableBits},z s⟩] =
        some ⟨{w:=2*p.nBits},cosinRomWord p (p.tableBits+1) (z s)⟩ := by
    apply csph_rom_comb
    unfold z delayed
    split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  unfold cosinRunPackedHalfRom
  exact run_unary_delayed ins T (cosinRunPackedHalfPrims p .rom)
    (cosinRunAt (cosinRunPackedHalfAddress p ins T false) T 1) rfl rfl
    (by intro n h; cases h) (fun s => ⟨{w:=p.tableBits},z s⟩) {w:=2*p.nBits}
    (fun s => cosinRomWord p (p.tableBits+1) (z s)) hi hc t ht

/-- The real `c_to_ri` runner recovers the two signed ROM component words. -/
theorem cosinRunPackedHalfSplit_value (q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((cosinRunPackedHalfSplit p ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunPackedHalfComponent p q (cosinRunPackedHalfWordTrace p theta t)⟩ := by
  let input := #[cosinRunAt (cosinRunPackedHalfRom p ins T) T 0]
  have hi : (input[0]?.bind (·[t]?)).getD none=some ⟨{w:=2*p.nBits},cosinRunPackedHalfWordTrace p theta t⟩ := by
    simpa [input,cosinRunAt,run_sample_default] using cosinRunPackedHalfRom_value p hb h0 h1 ins T theta hx t ht
  unfold cosinRunPackedHalfSplit
  simp only [cosinRunPackedHalfPrims]
  rw [run_lib_sample ins T _ _ 1 2 _ _ q t hq]
  change (((cToRi p.nBits p.binPt).run input T)[q]?.bind (·[t]?)).getD none = _
  interval_cases q
  · rw [cToRi_run_eq_eval_re p.nBits p.binPt T t 0 input ht]
    exact cToRi_eval_re p.nBits p.binPt (fun port s => (input[port-1]?.bind (·[s]?)).getD none)
      (cosinRunPackedHalfWordTrace p theta t) t 4 hi (by omega)
  · rw [cToRi_run_eq_eval_im p.nBits p.binPt T t 0 input ht]
    exact cToRi_eval_im p.nBits p.binPt (fun port s => (input[port-1]?.bind (·[s]?)).getD none)
      (cosinRunPackedHalfWordTrace p theta t) t 4 hi (by omega)

/-- The actual invert children use the translated sign flag, including current-sample gating. -/
theorem cosinRunPackedHalfInvertStage_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedHalfInvertStage p ins T q)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedHalfData p theta (if q then 1 else 0) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedHalfFlagBram p ins T q) T 0,
    cosinRunAt (cosinRunPackedHalfSplit p ins T) T (if q then 1 else 0),
    cosinRunAt (if q then cosinRunPackedHalfMiscBram p ins T else cosinRunPackedHalfConstant p ins T) T 0]
  have hflag (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},cosinRunPackedHalfFlagTrace p theta s⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default,cosinRunPackedHalfFlagTrace] using
      cosinRunPackedHalfFlagBram_value p hb h0 h1 ins T theta hx q s hs
  have hdata (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunPackedHalfComponent p (if q then 1 else 0) (cosinRunPackedHalfWordTrace p theta s)⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using
      cosinRunPackedHalfSplit_value p hb h0 h1 ins T theta hx (if q then 1 else 0) s (by cases q <;> simp) hs
  have h := cosinRunInvert_sem_control p srcs T 64 (cosinRunPackedHalfFlagTrace p theta)
    (fun s => cosinRunPackedHalfComponent p (if q then 1 else 0) (cosinRunPackedHalfWordTrace p theta s))
    (by
      intro s _
      unfold cosinRunPackedHalfFlagTrace delayed
      split_ifs
      · exact Nat.mod_lt _ (by decide)
      · omega) hflag hdata t ht
  unfold cosinRunPackedHalfInvertStage
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunPackedHalfPrims,cosinRunPackedHalfInvert] <;>
    rw [run_lib_sample ins T _ _ 3 2 _ _ 0 t (by omega)] <;> exact h

/-- Both physical outputs of the actual packed parent, before imposing generator preconditions. -/
theorem cosinRunPackedHalfStreams_value (q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((cosinRunPackedHalfStreams p ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedHalfData p theta q t⟩ := by
  interval_cases q
  · cases hm : p.misc <;>
      simpa [cosinRunPackedHalfStreams,cosinRunAt,run_sample_default,hm] using
        cosinRunPackedHalfInvertStage_value p hb h0 h1 ins T theta hx false t ht
  · cases hm : p.misc <;>
      simpa [cosinRunPackedHalfStreams,cosinRunAt,run_sample_default,hm] using
        cosinRunPackedHalfInvertStage_value p hb h0 h1 ins T theta hx true t ht

/-- Actual generated packed cosin returns the exact source ROM execution on a finite prefix. -/
theorem cosinRunPackedHalf_sem_value (h : CosinRunPackedHalf p)
    (hbr : p.bram="BRAM" ∨ p.bram="distributed RAM") (fuel q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedHalfData p theta q t⟩ := by
  rw [cosinRunPackedHalf_sem p h hb hbr]
  exact cosinRunPackedHalfStreams_value p hb h0 h1 ins T theta hx q t hq ht

end Casper.Blocks
