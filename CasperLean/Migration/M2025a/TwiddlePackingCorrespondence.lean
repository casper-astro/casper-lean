/- Checked actual wiring at the stage3 twiddle coefficient/multiplier cutpoints.
The legal phase history is supplied compositionally; the phase counter/reset/
bit-reversal wrapper is not assumed proved. -/
import CasperLean.Migration.M2025a.CapturedTwiddleWiring

namespace Casper.Migration.M2025a.TwiddlePacking
open Casper.Migration.M2025a.Stage3Packing
open Casper.FFT Casper.Blocks

def eval (sources : Nat → Nat → Nat) (ref : Nat × Nat) : Nat := sources ref.1 ref.2

def sources (a b : Fin (2^36)) (sync : Bool) (cos negativeSin : Fin (2^18))
    (misc : Nat → Nat) : Nat → Nat → Nat
  | 0,bit => bitAt a.val bit
  | 1,bit => bitAt b.val bit
  | 2,bit => bitAt sync.toNat bit
  | 3,bit => bitAt cos.val bit
  | 4,bit => bitAt negativeSin.val bit
  | 5,bit => misc bit
  | _,_ => 0

/-- Every input bus bit matches the packed73-bit word, under the declared
physical port interpretation and the actual captured wire map. -/
theorem actual_pack (a b : Fin (2^36)) (sync : Bool) (cos negativeSin : Fin (2^18))
    (misc : Nat → Nat) (bit : Fin 73) :
    eval (sources a b sync cos negativeSin misc)
      (TwiddleWiring.pack73.getD bit.val (999,999)) = bitAt (pack73 a b sync).val bit.val := by
  rw [TwiddleWiring.pack73_checked]
  by_cases ha : bit.val<36
  · simp only [ha,ite_true,eval,sources]
    exact (bit_a a b sync ⟨bit.val,ha⟩).symm
  · by_cases hs : bit.val=36
    · simp only [ha,ite_false,hs,ite_true,eval,sources]
      rw [bit_sync]
      cases sync <;> rfl
    · simp only [ha,ite_false,hs,eval,sources]
      have hb : bit.val-37<36 := by omega
      have he : bit.val-37+37=bit.val := by omega
      simpa only [he] using (bit_b a b sync ⟨bit.val-37,hb⟩).symm

/-- Exact real-high/negative-sine-low coefficient bus order. -/
theorem actual_coefficient (a b : Fin (2^36)) (sync : Bool) (cos negativeSin : Fin (2^18))
    (misc : Nat → Nat) (bit : Fin 36) :
    eval (sources a b sync cos negativeSin misc)
      (TwiddleWiring.coefficient36.getD bit.val (999,999)) =
      bitAt (coefficient36 cos negativeSin).val bit.val := by
  rw [TwiddleWiring.coefficient36_checked]
  by_cases hl : bit.val<18
  · simp only [hl,ite_true,eval,sources]
    have h := bitAt_field [18,18] (coefficient36 cos negativeSin).val 1 bit.val hl
    simpa [coefficient_imaginary] using h
  · simp only [hl,ite_false,eval,sources]
    have hb : bit.val-18<18 := by omega
    have he : bit.val-18+18=bit.val := by omega
    have h := bitAt_field [18,18] (coefficient36 cos negativeSin).val 0 (bit.val-18) hb
    simpa [coefficient_real,he] using h

def payload (a b : Nat → Fin (2^36)) (sync : Nat → Bool) (t : Nat) : Fin (2^73) :=
  pack73 (a t) (b t) (sync t)

def returned (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (t : Nat) : Nat → Nat :=
  fun bit => if h : bit<73 then
    (CoefficientInterface.run theta (payload a b sync) rise t).misc ⟨bit,h⟩ else 0

/-- Actual high36-bit unpacking selects B from the same input sample as the
coefficient phase at t-6. No multiplier output is an assumption. -/
theorem actual_unpacked_b (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t)
    (cos negativeSin : Fin (2^18)) (bit : Fin 36) :
    eval (sources (a t) (b t) (sync t) cos negativeSin (returned theta a b sync rise t))
      (TwiddleWiring.unpackB36.getD bit.val (999,999)) = bitAt (b (t-6)).val bit.val := by
  rw [TwiddleWiring.unpackB36_checked]
  simp only [eval,sources,returned]
  have hb : bit.val+37<73 := by omega
  simp only [hb,dite_eq_left]
  rw [CoefficientInterface.misc_after theta (payload a b sync) rise clock0 t ht]
  exact bit_b (a (t-6)) (b (t-6)) (sync (t-6)) bit

/-- Actual low37-bit unpacking forwards A bits and the sync bit from t-6. -/
theorem actual_unpacked_misc (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t)
    (cos negativeSin : Fin (2^18)) (bit : Fin 37) :
    eval (sources (a t) (b t) (sync t) cos negativeSin (returned theta a b sync rise t))
      (TwiddleWiring.unpackMisc37.getD bit.val (999,999)) =
      if bit.val<36 then bitAt (a (t-6)).val bit.val else (sync (t-6)).toNat := by
  rw [TwiddleWiring.unpackMisc37_checked]
  simp only [eval,sources,returned]
  have hb : bit.val<73 := by omega
  simp only [hb,dite_eq_left]
  rw [CoefficientInterface.misc_after theta (payload a b sync) rise clock0 t ht]
  by_cases ha : bit.val<36
  · simp only [ha,ite_true]
    exact bit_a (a (t-6)) (b (t-6)) (sync (t-6)) ⟨bit.val,ha⟩
  · have he : bit.val=36 := by omega
    simpa [payload,he] using bit_sync (a (t-6)) (b (t-6)) (sync (t-6))

/-- Coefficient outputs and all downstream B/sync/A fields are aligned under
an arbitrary legal phase history. Actual phase-counter generation is separate. -/
theorem coefficient_alignment (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (ht : 6≤t) :
    (CoefficientInterface.run theta (payload a b sync) rise t).cos =
      cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords false (theta (t-6)).val ∧
    (CoefficientInterface.run theta (payload a b sync) rise t).negativeSin =
      cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords true (theta (t-6)).val := by
  exact ⟨(CoefficientInterface.alignment theta (payload a b sync) rise clock0 t ht).1,
    (CoefficientInterface.alignment theta (payload a b sync) rise clock0 t ht).2.1⟩

theorem coefficient_fits (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) : CoefficientNet.run q theta rise t < 2^18 := by
  by_cases ht : 6≤t
  · rw [CoefficientNet.after q theta rise clock0 t ht]
    have h (phase : Fin 4) : cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords q phase.val < 2^18 := by
      fin_cases phase <;> cases q <;> decide +kernel
    exact h (theta (t-6))
  · by_cases hs : t<3
    · rw [CoefficientNet.startup q theta rise clock0 t hs]
      decide +kernel
    · rw [CoefficientNet.prefill q theta rise clock0 t (by omega) (by omega)]
      decide +kernel

def coefficientAt (q : Bool) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t = true) (t : Nat) : Fin (2^18) :=
  ⟨CoefficientNet.run q theta rise t,coefficient_fits q theta rise clock0 t⟩

/-- Instantiate the captured coefficient ordering with the proved coefficient
component itself; signed18-bit fit is derived, not supplied as a new pin premise. -/
theorem actual_coefficient_at (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) (bit : Fin 36) :
    eval (sources (a t) (b t) (sync t) (coefficientAt false theta rise clock0 t)
      (coefficientAt true theta rise clock0 t) (returned theta a b sync rise t))
      (TwiddleWiring.coefficient36.getD bit.val (999,999)) =
      bitAt (Casper.concat [(CoefficientNet.run false theta rise t,18),
        (CoefficientNet.run true theta rise t,18)]) bit.val := by
  simpa only [coefficient36,coefficientPieces,coefficientAt] using
    actual_coefficient (a t) (b t) (sync t) (coefficientAt false theta rise clock0 t)
      (coefficientAt true theta rise clock0 t) (returned theta a b sync rise t) bit

#print axioms actual_pack
#print axioms actual_coefficient
#print axioms actual_unpacked_b
#print axioms actual_unpacked_misc
#print axioms coefficient_alignment
#print axioms coefficient_fits
#print axioms actual_coefficient_at
end Casper.Migration.M2025a.TwiddlePacking
