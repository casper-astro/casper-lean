/- Composition at the actual multiplier operand cutpoints. The preceding exact
wire-map and coefficient-interface theorems justify the normalized word streams.
Actual phase counter/reset/bit-reversal and later add/convert remain separate. -/
import CasperLean.Migration.M2025a.CapturedProducts
import CasperLean.Migration.M2025a.TwiddlePackingCorrespondence

namespace Casper.Migration.M2025a.ProductComposition
open Casper.Fixed Casper.FFT Casper.Blocks
open Casper.Migration.M2025a.SignedProduct
open Casper.Migration.M2025a.TwiddlePacking
open Casper.Migration.M2025a.Stage3Packing

def coefficientWord (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Fin (2^36) :=
  coefficient36 (coefficientAt false theta rise clock0 t) (coefficientAt true theta rise clock0 t)

def dataWord (b : Nat → Fin (2^36)) (t : Nat) : Fin (2^36) :=
  if 6≤t then b (t-6) else ⟨0,by decide⟩

def phasePort : Field → Bool | .real => false | .imaginary => true

theorem select_coefficient (f : Field) (theta : Nat → Fin 4) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) :
    (select f (coefficientWord theta rise clock0 t)).val = CoefficientNet.run (phasePort f) theta rise t := by
  cases f
  · simpa [select,coefficientWord,coefficientAt,phasePort] using
      coefficient_real (coefficientAt false theta rise clock0 t) (coefficientAt true theta rise clock0 t)
  · simpa [select,coefficientWord,coefficientAt,phasePort] using
      coefficient_imaginary (coefficientAt false theta rise clock0 t) (coefficientAt true theta rise clock0 t)

/-- The normalized coefficient word is justified bit-for-bit by the captured
coefficient-to-multiplier wiring and the proved coefficient component. -/
theorem coefficient_input_bits (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (bit : Fin 36) :
    TwiddlePacking.eval (TwiddlePacking.sources (a t) (b t) (sync t)
      (coefficientAt false theta rise clock0 t) (coefficientAt true theta rise clock0 t)
      (returned theta a b sync rise t)) (TwiddleWiring.coefficient36.getD bit.val (999,999)) =
      bitAt (coefficientWord theta rise clock0 t).val bit.val := by
  simpa only [coefficientWord,coefficient36,coefficientPieces,coefficientAt] using
    actual_coefficient_at theta a b sync rise clock0 t bit

/-- The actual captured B-input map equals the normalized delayed word on every
physical input bit, including startup; it is not an assumed operand equality. -/
theorem data_input_bits (theta : Nat → Fin 4) (a b : Nat → Fin (2^36)) (sync : Nat → Bool)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (bit : Fin 36) :
    TwiddlePacking.eval (TwiddlePacking.sources (a t) (b t) (sync t)
      (coefficientAt false theta rise clock0 t) (coefficientAt true theta rise clock0 t)
      (returned theta a b sync rise t)) (TwiddleWiring.unpackB36.getD bit.val (999,999)) =
      bitAt (dataWord b t).val bit.val := by
  by_cases ht : 6≤t
  · simpa [dataWord,ht] using actual_unpacked_b theta a b sync rise clock0 t ht
      (coefficientAt false theta rise clock0 t) (coefficientAt true theta rise clock0 t) bit
  · rw [TwiddleWiring.unpackB36_checked]
    simp only [TwiddlePacking.eval,TwiddlePacking.sources,returned]
    have hb : bit.val+37<73 := by omega
    simp only [hb,dite_eq_left]
    rw [CoefficientInterface.misc_startup theta (payload a b sync) rise clock0 t (by omega)]
    simp [dataWord,ht,bitAt]

/-- Accepted coefficient6-cycle data/sideband alignment plus the captured2-cycle
product pipeline yields exact full signed products from common input samplet-8.
This is a compositional statement, not a theorem of the phase-generation wrapper. -/
theorem canonical_after8 (af bf : Field) (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 8≤t) :
    ∃ word, run (canonical af bf) (coefficientWord theta rise clock0) (dataWord b) rise t = some word ∧
      ofBits true 36 word =
        ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords
          (phasePort af) (theta (t-8)).val) * ofBits true 18 (select bf (b (t-8))).val := by
  obtain ⟨word,hw,hd⟩ := canonical_decoded af bf (coefficientWord theta rise clock0) (dataWord b)
    rise clock0 t (by omega)
  refine ⟨word,hw,?_⟩
  rw [select_coefficient] at hd
  rw [CoefficientNet.after (phasePort af) theta rise clock0 (t-2) (by omega)] at hd
  have he : t-2-6=t-8 := by omega
  simpa only [dataWord,show 6≤t-2 by omega,ite_true,he] using hd

theorem rere_after8 (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 8≤t) :
    ∃ word, run ProductCapture.rere (coefficientWord theta rise clock0) (dataWord b) rise t = some word ∧
      ofBits true 36 word =
        ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords
          false (theta (t-8)).val) * ofBits true 18 (select .real (b (t-8))).val := by
  rw [ProductCapture.rere_checked]
  exact canonical_after8 .real .real theta b rise clock0 t ht

theorem imim_after8 (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 8≤t) :
    ∃ word, run ProductCapture.imim (coefficientWord theta rise clock0) (dataWord b) rise t = some word ∧
      ofBits true 36 word =
        ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords
          true (theta (t-8)).val) * ofBits true 18 (select .imaginary (b (t-8))).val := by
  rw [ProductCapture.imim_checked]
  exact canonical_after8 .imaginary .imaginary theta b rise clock0 t ht

theorem imre_after8 (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 8≤t) :
    ∃ word, run ProductCapture.imre (coefficientWord theta rise clock0) (dataWord b) rise t = some word ∧
      ofBits true 36 word =
        ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords
          true (theta (t-8)).val) * ofBits true 18 (select .real (b (t-8))).val := by
  rw [ProductCapture.imre_checked]
  exact canonical_after8 .imaginary .real theta b rise clock0 t ht

theorem reim_after8 (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 8≤t) :
    ∃ word, run ProductCapture.reim (coefficientWord theta rise clock0) (dataWord b) rise t = some word ∧
      ofBits true 36 word =
        ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords
          false (theta (t-8)).val) * ofBits true 18 (select .imaginary (b (t-8))).val := by
  rw [ProductCapture.reim_checked]
  exact canonical_after8 .real .imaginary theta b rise clock0 t ht

#print axioms coefficient_input_bits
#print axioms data_input_bits
#print axioms canonical_after8
#print axioms rere_after8
#print axioms imim_after8
#print axioms imre_after8
#print axioms reim_after8
end Casper.Migration.M2025a.ProductComposition
