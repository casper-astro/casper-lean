/- Actual Float ROM lookup and packed-component execution for full-cycle cosin. -/
import CasperLean.Blocks.CosinRunPackedInputs
import CasperLean.Blocks.BusRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Address-pipeline startup reads entry zero; it does not suppress ROM reads. -/
def cosinRunPackedWordTrace (p : CosinP) (theta : ℕ → ℕ) : ℕ → ℕ :=
  delayed p.bramLatency 0 (fun t => cosinRomWord p p.tableBits
    (delayed (cosinRunAddressLatency p) 0 (fun s => theta s % 2^p.tableBits) t))

def cosinRunPackedComponent (p : CosinP) (q word : ℕ) : ℕ :=
  if q=0 then word / 2^p.nBits % 2^p.nBits else word % 2^p.nBits

/-- Exact source execution: delayed address lookup, BRAM startup, split, and invert pipeline.
This retains generated Float constants rather than replacing them with ideal trigonometry. -/
def cosinRunPackedData (p : CosinP) (theta : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  delayed (p.negLatency+p.muxLatency) 0
    (fun t => cosinRunPackedComponent p q (cosinRunPackedWordTrace p theta t))

private theorem csp_rom_comb (p : CosinP) (a : ℕ) (ha : a<2^p.tableBits) :
    (cosinRunPackedPrims p .rom).evalComb [⟨{w:=p.tableBits},a⟩] =
      some ⟨{w:=2*p.nBits},cosinRomWord p p.tableBits a⟩ := by
  simp [cosinRunPackedPrims,Prim.evalComb,cosinRunPackedWords,ha,
    Array.getD_eq_getD_getElem?]

variable (p : CosinP) (h0 : p.output0="cos") (h1 : p.output1="-sin")
  (ins : Array (Array (Option TV))) (T : ℕ) (theta : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=p.tableBits},theta s⟩)
include h0 h1 hx

/-- Primitive ROM output, including its own zero initialization and exact source vector lookup. -/
theorem cosinRunPackedRom_value (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedRom p ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.nBits},cosinRunPackedWordTrace p theta t⟩ := by
  let z := delayed (cosinRunAddressLatency p) 0 (fun s => theta s % 2^p.tableBits)
  have hi (s : ℕ) (hs : s≤T) :
      (cosinRunAt (cosinRunPackedAddress p ins T false) T 1)[s]?.getD none=some ⟨{w:=p.tableBits},z s⟩ := by
    simpa [cosinRunAt,run_sample_default,z] using cosinRunPackedAddress_value p h0 h1 ins T theta hx false s hs
  have hc (s : ℕ) (_hs : s≤T) :
      (cosinRunPackedPrims p .rom).evalComb [⟨{w:=p.tableBits},z s⟩] =
        some ⟨{w:=2*p.nBits},cosinRomWord p p.tableBits (z s)⟩ := by
    apply csp_rom_comb
    unfold z delayed
    split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  unfold cosinRunPackedRom
  exact run_unary_delayed ins T (cosinRunPackedPrims p .rom)
    (cosinRunAt (cosinRunPackedAddress p ins T false) T 1) rfl rfl
    (by intro n h; cases h) (fun s => ⟨{w:=p.tableBits},z s⟩) {w:=2*p.nBits}
    (fun s => cosinRomWord p p.tableBits (z s)) hi hc t ht

/-- The real `c_to_ri` runner recovers the two signed ROM component words. -/
theorem cosinRunPackedSplit_value (q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((cosinRunPackedSplit p ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunPackedComponent p q (cosinRunPackedWordTrace p theta t)⟩ := by
  let input := #[cosinRunAt (cosinRunPackedRom p ins T) T 0]
  have hi : (input[0]?.bind (·[t]?)).getD none=some ⟨{w:=2*p.nBits},cosinRunPackedWordTrace p theta t⟩ := by
    simpa [input,cosinRunAt,run_sample_default] using cosinRunPackedRom_value p h0 h1 ins T theta hx t ht
  unfold cosinRunPackedSplit
  simp only [cosinRunPackedPrims]
  rw [run_lib_sample ins T _ _ 1 2 _ _ q t hq]
  change (((cToRi p.nBits p.binPt).run input T)[q]?.bind (·[t]?)).getD none = _
  interval_cases q
  · rw [cToRi_run_eq_eval_re p.nBits p.binPt T t 0 input ht]
    exact cToRi_eval_re p.nBits p.binPt (fun port s => (input[port-1]?.bind (·[s]?)).getD none)
      (cosinRunPackedWordTrace p theta t) t 4 hi (by omega)
  · rw [cToRi_run_eq_eval_im p.nBits p.binPt T t 0 input ht]
    exact cToRi_eval_im p.nBits p.binPt (fun port s => (input[port-1]?.bind (·[s]?)).getD none)
      (cosinRunPackedWordTrace p theta t) t 4 hi (by omega)

/-- False direct-address flags select the ordinary data branch of the actual invert children. -/
theorem cosinRunPackedInvertStage_value (q : Bool) (t : ℕ) (ht : t≤T) :
    ((cosinRunPackedInvertStage p ins T q)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedData p theta (if q then 1 else 0) t⟩ := by
  let srcs := #[cosinRunAt (cosinRunPackedFlagBram p ins T q) T 0,
    cosinRunAt (cosinRunPackedSplit p ins T) T (if q then 1 else 0),
    cosinRunAt (if q then cosinRunPackedMiscBram p ins T else cosinRunPackedConstant p ins T) T 0]
  have hflag (s : ℕ) (hs : s≤T) : (srcs[0]?.bind (·[s]?)).getD none=some ⟨{w:=1,bool:=true},0⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using cosinRunPackedFlagBram_value p h0 h1 ins T q s hs
  have hdata (s : ℕ) (hs : s≤T) : (srcs[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},
        cosinRunPackedComponent p (if q then 1 else 0) (cosinRunPackedWordTrace p theta s)⟩ := by
    simpa [srcs,cosinRunAt,run_sample_default] using
      cosinRunPackedSplit_value p h0 h1 ins T theta hx (if q then 1 else 0) s (by cases q <;> simp) hs
  have h := cosinRunInvert_sem_value p srcs T 64
    (fun s => cosinRunPackedComponent p (if q then 1 else 0) (cosinRunPackedWordTrace p theta s)) hflag hdata t ht
  unfold cosinRunPackedInvertStage
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true,cosinRunPackedPrims,cosinRunPackedInvert] <;>
    rw [run_lib_sample ins T _ _ 3 2 _ _ 0 t (by omega)] <;> exact h

/-- Both physical outputs of the actual packed parent, before imposing generator preconditions. -/
theorem cosinRunPackedStreams_value (q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((cosinRunPackedStreams p ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedData p theta q t⟩ := by
  interval_cases q
  · cases hm : p.misc <;>
      simpa [cosinRunPackedStreams,cosinRunAt,run_sample_default,hm] using
        cosinRunPackedInvertStage_value p h0 h1 ins T theta hx false t ht
  · cases hm : p.misc <;>
      simpa [cosinRunPackedStreams,cosinRunAt,run_sample_default,hm] using
        cosinRunPackedInvertStage_value p h0 h1 ins T theta hx true t ht

/-- Actual generated packed cosin returns the exact source ROM execution on a finite prefix. -/
theorem cosinRunPacked_sem_value (h : CosinRunPackedDirect p) (hbits : 3≤p.tableBits)
    (hb : p.bram="BRAM" ∨ p.bram="distributed RAM") (fuel q t : ℕ) (hq : q<2) (ht : t≤T) :
    ((Netlist.sem fuel (cosin p) ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{w:=p.nBits,arith:=.signed,bp:=p.binPt},cosinRunPackedData p theta q t⟩ := by
  rw [cosinRunPacked_sem p h hbits hb]
  exact cosinRunPackedStreams_value p h0 h1 ins T theta hx q t hq ht

end Casper.Blocks
