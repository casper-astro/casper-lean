/- ROM-faithful settled and startup behavior of the generated eight-coefficient table. -/
import CasperLean.Blocks.CoeffGenTableEightValues
import CasperLean.Blocks.CosinRunPackedTiming
import CasperLean.Core.ComplexBits

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Total latency of the actual source cosin child, including both mux stages. -/
def coeffGenEightLatency (p : CoeffGenP) : ℕ := cosinLatency (cgEightCosinP p)

@[simp] theorem coeffGenEightLatency_eq (p : CoeffGenP) :
    coeffGenEightLatency p = p.addLatency+p.convLatency+p.bramLatency+2 := by
  simp [coeffGenEightLatency,cosinLatency,cgEightCosinP]
  omega

/-- The packed output fits its physical width at every cycle, including startup. -/
theorem coeffGenEightValue_fits (p : CoeffGenP) (rst en : ℕ → Bool) (t : ℕ) :
    (coeffGenEightValue p rst en t).bits < 2^(2*p.coeffBitWidth) := by
  apply Casper.ComplexBits.packed_lt
  · simpa [cgEightCosinP] using cosinRunPackedData_fitted (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t
  · simpa [cgEightCosinP] using cosinRunPackedData_fitted (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t

/-- Only the ROM and final mux stages produce initial zero; address fill can emit entry zero. -/
theorem coeffGenEightValue_startup (p : CoeffGenP) (rst en : ℕ → Bool) (t : ℕ)
    (ht : t<p.bramLatency+1) : coeffGenEightValue p rst en t=⟨{w:=2*p.coeffBitWidth},0⟩ := by
  have h0 := cosinRunPackedData_startup (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t
    (by simpa [cgEightCosinP] using ht)
  have h1 := cosinRunPackedData_startup (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t
    (by simpa [cgEightCosinP] using ht)
  simp [coeffGenEightValue,h0,h1]

/-- After full latency the actual ROM selects the earlier bit-reversed counter address. -/
theorem coeffGenEightValue_after (p : CoeffGenP) (rst en : ℕ → Bool) (t : ℕ)
    (ht : coeffGenEightLatency p≤t) : coeffGenEightValue p rst en t =
      ⟨{w:=2*p.coeffBitWidth},
        d2u p.coeffBitWidth (p.coeffBitWidth-1)
          (genVal "cos" 0 3 (coeffGenEightTheta p rst en (t-coeffGenEightLatency p))) * 2^p.coeffBitWidth +
        d2u p.coeffBitWidth (p.coeffBitWidth-1)
          (genVal "-sin" 0 3 (coeffGenEightTheta p rst en (t-coeffGenEightLatency p)))⟩ := by
  have hf := coeffGenEight_theta_fits p rst en (t-coeffGenEightLatency p)
  have h0 := cosinRunPackedData_after (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t (by omega) ht
  have h1 := cosinRunPackedData_after (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t (by omega) ht
  change cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t =
    d2u p.coeffBitWidth (p.coeffBitWidth-1)
      (genVal "cos" 0 3 (coeffGenEightTheta p rst en (t-coeffGenEightLatency p)%8)) at h0
  change cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t =
    d2u p.coeffBitWidth (p.coeffBitWidth-1)
      (genVal "-sin" 0 3 (coeffGenEightTheta p rst en (t-coeffGenEightLatency p)%8)) at h1
  rw [Nat.mod_eq_of_lt hf] at h0 h1
  unfold coeffGenEightValue
  rw [h0,h1]

/-- This startup statement is for the original generated parent and its actual children. -/
theorem coeffGenEight_sem_startup (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenEightControls p ins T) (fuel t : ℕ) (ht : t≤T) (hs : t<p.bramLatency+1) :
    ((Netlist.sem fuel (coeffGen (cgEightParams p) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},0⟩ := by
  rw [coeffGenEight_sem_value p ins T controls fuel t ht,coeffGenEightValue_startup p controls.rst controls.en t hs]


/-- Between output-register fill and full address fill, ROM entry zero is already visible. -/
theorem coeffGenEightValue_entry_zero (p : CoeffGenP) (rst en : ℕ → Bool) (t : ℕ)
    (hlo : p.bramLatency+1≤t) (hhi : t<coeffGenEightLatency p) :
    coeffGenEightValue p rst en t = ⟨{w:=2*p.coeffBitWidth},
      d2u p.coeffBitWidth (p.coeffBitWidth-1) (genVal "cos" 0 3 0) * 2^p.coeffBitWidth +
      d2u p.coeffBitWidth (p.coeffBitWidth-1) (genVal "-sin" 0 3 0)⟩ := by
  have h0 := cosinRunPackedData_entry_zero (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t
    (by omega) (by simpa [cgEightCosinP] using hlo) hhi
  have h1 := cosinRunPackedData_entry_zero (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t
    (by omega) (by simpa [cgEightCosinP] using hlo) hhi
  change cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p rst en) 0 t =
    d2u p.coeffBitWidth (p.coeffBitWidth-1) (genVal "cos" 0 3 0) at h0
  change cosinRunPackedData (cgEightCosinP p) (coeffGenEightTheta p rst en) 1 t =
    d2u p.coeffBitWidth (p.coeffBitWidth-1) (genVal "-sin" 0 3 0) at h1
  unfold coeffGenEightValue
  rw [h0,h1]

/-- Actual generated output after its full source latency, with no ideal-Float substitution. -/
theorem coeffGenEight_sem_after (p : CoeffGenP) (ins : Array CGTableStream) (T : ℕ)
    (controls : CoeffGenEightControls p ins T) (fuel t : ℕ) (ht : t≤T)
    (hfull : coeffGenEightLatency p≤t) :
    ((Netlist.sem fuel (coeffGen (cgEightParams p) none) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=2*p.coeffBitWidth},
        d2u p.coeffBitWidth (p.coeffBitWidth-1)
          (genVal "cos" 0 3 (coeffGenEightTheta p controls.rst controls.en (t-coeffGenEightLatency p))) * 2^p.coeffBitWidth +
        d2u p.coeffBitWidth (p.coeffBitWidth-1)
          (genVal "-sin" 0 3 (coeffGenEightTheta p controls.rst controls.en (t-coeffGenEightLatency p)))⟩ := by
  rw [coeffGenEight_sem_value p ins T controls fuel t ht,
    coeffGenEightValue_after p controls.rst controls.en t hfull]

end Casper.Blocks
