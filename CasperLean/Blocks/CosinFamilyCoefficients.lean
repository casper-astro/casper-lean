import CasperLean.Blocks.CosinFamilyContract

/-!
The evaluated MATLAB coefficient is construction input, represented exactly as
a signed dyadic with an explicit negative-zero flag. This includes every finite
IEEE binary floating-point value, including the two distinct zero encodings.
The request retains the selected trigonometric expression and operation order;
this module makes no assertion identifying external MATLAB/libm evaluations.
After that explicit boundary, all fixed quantization, packing, native-width memory
rounding, output conversion and inversion are internal Lean definitions.
-/
namespace Casper.Blocks.CosinFamily

structure DyadicCoefficient where
  significand : Int
  exponent : Int
  negativeZero : Bool := false
  deriving DecidableEq, Repr

abbrev Coefficients := CoefficientRequest → DyadicCoefficient

def dyadicRational (x : DyadicCoefficient) : RationalSample :=
  if 0 ≤ x.exponent then
    ⟨x.significand * (wordModulus x.exponent.toNat : Int), 1, by decide⟩
  else ⟨x.significand, wordModulus (-x.exponent).toNat, wordModulus_pos _⟩

/-- Specialization of the floating constructor to Single. -/
def singleCoefficient (x : DyadicCoefficient) : Nat :=
  encodeDyadic 8 24
    (decide (x.significand < 0) || (decide (x.significand = 0) && x.negativeZero))
    x.significand.natAbs x.exponent

theorem singleCoefficient_bound (x : DyadicCoefficient) : singleCoefficient x < 2 ^ 32 := by
  exact encodeDyadic_bound 8 24 _ _ _

theorem dyadicRational_ignores_zero_sign (x : DyadicCoefficient) (negativeZero : Bool) :
    dyadicRational { x with negativeZero := negativeZero } = dyadicRational x := rfl

theorem fixed_quantization_ignores_zero_sign (width : Nat) (binaryPoint : Int)
    (x : DyadicCoefficient) (negativeZero : Bool) :
    quantizeFixed width binaryPoint (dyadicRational { x with negativeZero := negativeZero }) =
      quantizeFixed width binaryPoint (dyadicRational x) := rfl

theorem singleCoefficient_positive_zero (exponent : Int) :
    singleCoefficient { significand := 0, exponent := exponent, negativeZero := false } = 0 := by
  simp [singleCoefficient]

theorem singleCoefficient_negative_zero (exponent : Int) :
    singleCoefficient { significand := 0, exponent := exponent, negativeZero := true } =
      2147483648 := by
  simp [singleCoefficient, encodeDyadic, assembleFloat, floatPayloadWidth,
    floatFractionBits, wordModulus]

theorem singleCoefficient_nonzero_ignores_zero_sign (x : DyadicCoefficient)
    (negativeZero : Bool) (hx : x.significand ≠ 0) :
    singleCoefficient { x with negativeZero := negativeZero } = singleCoefficient x := by
  simp [singleCoefficient, hx]

def floatingCoefficient (c : Config) (x : DyadicCoefficient) : Nat :=
  encodeDyadic (resolvedExpWidth c) (resolvedFracWidth c)
    (decide (x.significand < 0) || (decide (x.significand = 0) && x.negativeZero))
    x.significand.natAbs x.exponent

def constructedImages (c : Config) (coefficients : Coefficients) : Images c := fun lane k =>
  let x := coefficients (coefficientRequest c lane k.val)
  if hf : c.format = .fixed then
    ⟨quantizeFixed c.width c.binaryPoint (dyadicRational x), by
      simpa [memoryWordWidth, hf, wordModulus] using
        quantizeFixed_bound c.width c.binaryPoint (dyadicRational x)⟩
  else
    ⟨floatingCoefficient c x, by
      simp only [memoryWordWidth, hf, ↓reduceIte]
      exact encodeDyadic_bound _ _ _ _ _⟩

theorem constructedImages_packed (c : Config) (coefficients : Coefficients)
    (lane : Bool) (k : Fin (lookupDepth c)) (hf : c.format = .fixed) :
    (constructedImages c coefficients lane k).val =
      quantizeFixed c.width c.binaryPoint
        (dyadicRational (coefficients (coefficientRequest c lane k.val))) := by
  simp [constructedImages, hf]

theorem constructedImages_shared_fixed (c : Config) (coefficients : Coefficients)
    (lane : Bool) (k : Fin (lookupDepth c)) (_hp : (derive c).packed = false)
    (hf : c.format = .fixed) :
    (constructedImages c coefficients lane k).val =
      quantizeFixed c.width c.binaryPoint
        (dyadicRational (coefficients (coefficientRequest c lane k.val))) :=
  constructedImages_packed c coefficients lane k hf

theorem constructedImages_shared_float (c : Config) (coefficients : Coefficients)
    (lane : Bool) (k : Fin (lookupDepth c)) (hf : c.format ≠ .fixed) :
    (constructedImages c coefficients lane k).val =
      floatingCoefficient c (coefficients (coefficientRequest c lane k.val)) := by
  simp [constructedImages, hf]

theorem packed_float_native (c : Config) (coefficients : Coefficients)
    (k : Fin (lookupDepth c)) (hp : (derive c).packed = true) (hf : c.format ≠ .fixed)
    (ho : c.hasSecond = true) :
    (generate c (constructedImages c coefficients)).plan.dataLane1 = true ∧
    paired c = false ∧ imageLane c true = true ∧
    (constructedImages c coefficients true k).val =
      floatingCoefficient c (coefficients (coefficientRequest c true k.val)) := by
  simp [generate_plan, sourcePlan, imageLane, paired, hf, hp, ho, constructedImages_shared_float]

/-- Complete coefficient construction plus circuit execution, for every finite
resolved coefficient stream and arbitrary legal/absent input histories. -/
theorem constructed_run_contract (c : Config) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) :
    run (generate c (constructedImages c coefficients)) ins initial horizon =
      specRun c (constructedImages c coefficients) ins initial horizon :=
  run_eq_specRun c _ ins initial horizon

theorem constructed_delivery (c : Config) (coefficients : Coefficients)
    (ins : Inputs α) (lane : Bool) (t : Nat) (ht : c.tableBits ≠ 0) :
    dataOutput (generate c (constructedImages c coefficients)) ins lane (t + totalLatency c) =
      eventSpec c (constructedImages c coefficients) ins lane t :=
  data_delivery c _ ins lane t ht

theorem coefficient_request_identity (c : Config) (lane : Bool) (k : Nat) :
    (coefficientRequest c lane k).phaseNumerator = c.phaseNumerator ∧
    (coefficientRequest c lane k).phaseDenominator = c.phaseDenominator ∧
    (coefficientRequest c lane k).fullBits = c.tableBits + c.fraction ∧
    (coefficientRequest c lane k).index = k ∧
    (coefficientRequest c lane k).packedEvaluationOrder = (derive c).packed := by
  simp [coefficientRequest, derive]

theorem packed_requests_selected_wave (c : Config) (lane : Bool) (k : Nat)
    (hp : (derive c).packed = true) :
    (coefficientRequest c lane k).wave = selectLookup c (if lane then c.output1 else c.output0) := by
  have hp' : normalizedPacked c = true := hp
  cases lane <;> simp [coefficientRequest, derive, hp']

theorem shared_requests_equal (c : Config) (k : Nat) (hp : (derive c).packed = false) :
    coefficientRequest c false k = coefficientRequest c true k := by
  have hp' : normalizedPacked c = false := hp
  simp [coefficientRequest, derive, hp']

/- Exact source equations for local constructors and their compositions. -/

theorem dyadicRational_equation (x : DyadicCoefficient) :
    dyadicRational x = (show RationalSample from
      if 0 ≤ x.exponent then
        ⟨x.significand * (wordModulus x.exponent.toNat : Int), 1, by decide⟩
      else ⟨x.significand, wordModulus (-x.exponent).toNat, wordModulus_pos _⟩) := rfl

theorem floatingCoefficient_equation (c : Config) (x : DyadicCoefficient) :
    floatingCoefficient c x = (show Nat from
      encodeDyadic (resolvedExpWidth c) (resolvedFracWidth c)
        (decide (x.significand < 0) || (decide (x.significand = 0) && x.negativeZero))
        x.significand.natAbs x.exponent) := rfl

theorem constructedImages_equation (c : Config) (coefficients : Coefficients) :
    constructedImages c coefficients = (show Images c from
      fun lane k =>
      let x := coefficients (coefficientRequest c lane k.val)
      if hf : c.format = .fixed then
        ⟨quantizeFixed c.width c.binaryPoint (dyadicRational x), by
          simpa [memoryWordWidth, hf, wordModulus] using
            quantizeFixed_bound c.width c.binaryPoint (dyadicRational x)⟩
      else
        ⟨floatingCoefficient c x, by
          simp only [memoryWordWidth, hf, ↓reduceIte]
          exact encodeDyadic_bound _ _ _ _ _⟩) := rfl

end Casper.Blocks.CosinFamily
