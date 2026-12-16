/- Compose the captured four full products with the captured37-bit combiner.
This stops at the converter input; phase-generation and conversion remain open. -/
import CasperLean.Migration.M2025a.CapturedCombine
import CasperLean.Migration.M2025a.ProductComposition

namespace Casper.Migration.M2025a.ComplexProduct
open Casper.Fixed Casper.FFT Casper.Blocks
open Casper.Migration.M2025a.SignedProduct
open Casper.Migration.M2025a.ProductComposition

/-- Exact normalized product word. Its existence and fit follow from the proved
captured product pipeline, rather than an expected result supplied as premise. -/
def productWord (af bf : Field) (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Fin (2^36) :=
  ⟨(SignedProduct.run (SignedProduct.canonical af bf) (coefficientWord theta rise clock0) (dataWord b) rise t).getD 0,by
    rw [SignedProduct.canonical_run af bf _ _ rise clock0 t]
    simp only [Option.getD_some]
    split
    · change toBits 36 _ < 2^36
      exact toBits_lt _ _
    · decide +kernel⟩

theorem productWord_decoded (af bf : Field) (theta : Nat → Fin 4) (b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 8≤t) :
    ofBits true 36 (productWord af bf theta b rise clock0 t).val =
      ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords
        (phasePort af) (theta (t-8)).val) * ofBits true 18 (select bf (b (t-8))).val := by
  obtain ⟨word,hw,hd⟩ := canonical_after8 af bf theta b rise clock0 t ht
  simpa only [productWord,hw,Option.getD_some] using hd

def realRun (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Option Nat :=
  ComplexCombine.run CombineCapture.real (productWord .real .real theta b rise clock0)
    (productWord .imaginary .imaginary theta b rise clock0) rise t

def imaginaryRun (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) : Option Nat :=
  ComplexCombine.run CombineCapture.imaginary (productWord .imaginary .real theta b rise clock0)
    (productWord .real .imaginary theta b rise clock0) rise t

def coefficientInteger (q : Bool) (theta : Nat → Fin 4) (t : Nat) : Int :=
  ofBits true 18 (cosinRunSharedResolvedLookup PhaseCapture.p fftBiplexEightResolvedWords q (theta t).val)
def dataInteger (f : Field) (b : Nat → Fin (2^36)) (t : Nat) : Int :=
  ofBits true 18 (select f (b t)).val

/-- Both represented raw complex-product fields before requantization, exactly
nine clocks after their common coefficient/data source sample. No desired
output, no-overflow or actual phase-counter schedule is an input premise. -/
theorem after9 (theta : Nat → Fin 4) (b : Nat → Fin (2^36)) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 9≤t) :
    ∃ re im, realRun theta b rise clock0 t = some re ∧ imaginaryRun theta b rise clock0 t = some im ∧
      ofBits true 37 re = coefficientInteger false theta (t-9) * dataInteger .real b (t-9) -
        coefficientInteger true theta (t-9) * dataInteger .imaginary b (t-9) ∧
      ofBits true 37 im = coefficientInteger true theta (t-9) * dataInteger .real b (t-9) +
        coefficientInteger false theta (t-9) * dataInteger .imaginary b (t-9) := by
  obtain ⟨re,hr,hre⟩ := CombineCapture.real_decoded (productWord .real .real theta b rise clock0)
    (productWord .imaginary .imaginary theta b rise clock0) rise clock0 t (by omega)
  obtain ⟨im,hi,him⟩ := CombineCapture.imaginary_decoded (productWord .imaginary .real theta b rise clock0)
    (productWord .real .imaginary theta b rise clock0) rise clock0 t (by omega)
  refine ⟨re,im,hr,hi,?_,?_⟩
  · simp only [ComplexCombine.operation,ite_true] at hre
    rw [productWord_decoded .real .real theta b rise clock0 (t-1) (by omega),
      productWord_decoded .imaginary .imaginary theta b rise clock0 (t-1) (by omega)] at hre
    simpa only [phasePort,coefficientInteger,dataInteger,show t-1-8=t-9 by omega] using hre
  · simp only [ComplexCombine.operation,Bool.false_eq_true,ite_false] at him
    rw [productWord_decoded .imaginary .real theta b rise clock0 (t-1) (by omega),
      productWord_decoded .real .imaginary theta b rise clock0 (t-1) (by omega)] at him
    simpa only [phasePort,coefficientInteger,dataInteger,show t-1-8=t-9 by omega] using him

#print axioms productWord_decoded
#print axioms after9
end Casper.Migration.M2025a.ComplexProduct
