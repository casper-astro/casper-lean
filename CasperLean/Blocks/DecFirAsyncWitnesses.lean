import CasperLean.Blocks.DecFirAsyncHistory

/-!
# Productive witnesses across the source's structural partitions

These finite witnesses supplement the parameterized positive-shape resolution
and whole-parent delivery theorems. They execute the represented parent on a
nonzero complex stream after explicitly filling every transport register.
They cover one and several lanes, one and several columns, odd and even trees,
folded and unfolded coefficients, both enable modes, and both data interfaces.
The partition table uses zero arithmetic and converter latencies and a
lane-uniform constant stream. The order-distinguishing witnesses at the end use
nonzero latencies and lane- and clock-distinct values, so they pin the reversed
coefficient groups, the folded lane reversal and the forward/backward stage
offsets. Arbitrary latencies are covered by the general delivery theorems and
the singleton History witness.

-/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync CasperLean.FirColAsync

inductive ProductiveCase where
  | single
  | foldedSingle
  | manyLaneSingle
  | unfoldedOdd
  | unfoldedEven
  | foldedEven
  | foldedOdd
  deriving DecidableEq, Repr

def productiveCaseInputs : ProductiveCase → Nat
  | .single | .foldedSingle => 1
  | .manyLaneSingle | .foldedOdd => 3
  | .unfoldedOdd | .unfoldedEven | .foldedEven => 2

def productiveCaseCoefficients : ProductiveCase → List Fixed
  | .single => [⟨1, 0⟩]
  | .foldedSingle => [⟨1, 0⟩, ⟨1, 0⟩]
  | .manyLaneSingle => List.replicate 3 ⟨1, 0⟩
  | .unfoldedOdd => List.replicate 6 ⟨1, 0⟩
  | .unfoldedEven => [⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩]
  | .foldedEven => List.replicate 8 ⟨1, 0⟩
  | .foldedOdd => List.replicate 18 ⟨1, 0⟩

/-- The first field is the folding branch; the second is the number of
implemented columns after the source's folding decision. -/
def productiveCaseShape : ProductiveCase → Bool × Nat
  | .single | .manyLaneSingle => (false, 1)
  | .foldedSingle => (true, 1)
  | .unfoldedOdd => (false, 3)
  | .unfoldedEven => (false, 2)
  | .foldedEven => (true, 2)
  | .foldedOdd => (true, 3)

def productiveCaseExpected : ProductiveCase → Int × Int
  | .single => (3, 5)
  | .foldedSingle => (6, 10)
  | .manyLaneSingle => (9, 15)
  | .unfoldedOdd => (18, 30)
  | .unfoldedEven => (15, 25)
  | .foldedEven => (24, 40)
  | .foldedOdd => (54, 90)

def productiveCaseParams (kind : ProductiveCase) (asynchronous bus : Bool) : Params :=
  { witnessParams (productiveCaseInputs kind) 1 asynchronous bus 0 0 0 with
    coefficients := productiveCaseCoefficients kind }

def productiveCaseResolution (_kind : ProductiveCase) : Resolution :=
  {}

def productiveCaseConfig (kind : ProductiveCase) (asynchronous bus : Bool) : Config :=
  makeConfig (productiveCaseParams kind asynchronous bus)
    (productiveCaseResolution kind) exactColumnPolicies

def productiveCasePair : Pair := ⟨⟨3, 0⟩, ⟨5, 0⟩⟩

def productiveCaseInput (kind : ProductiveCase) (_t : Nat) : Input :=
  ⟨true, true, fun _ => productiveCasePair,
    packedPairs ⟨8, 0, true⟩
      (List.replicate (productiveCaseInputs kind) productiveCasePair)⟩

def productiveCaseInitial : FamilyInitial :=
  { transport := fun _ _ _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    adders := fun _ _ _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    multipliers := fun _ _ _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    columnTrees := fun _ _ _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    outerTree := fun _ _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    syncFirst := fun _ => false
    syncTree := fun _ => false
    filled := fun _ => false
    advance := fun _ => false
    syncConvert := fun _ => false
    validity := fun _ => false
    output := outputZeroInitial }

/-- This bound fills even the longest reflected folded transport path. -/
def productiveCaseTime (kind : ProductiveCase) : Nat :=
  2 * (productiveCaseShape kind).2

def productiveCaseCodes (kind : ProductiveCase) (asynchronous bus : Bool) : Int × Int :=
  let value := executeNamed (productiveCaseConfig kind asynchronous bus)
    usualOutputPolicies productiveCaseInitial (productiveCaseInput kind)
    (productiveCaseTime kind)
  (value.data.real.code, value.data.imag.code)

/-- These are actual successful resolved configurations, including the
asymmetric even-column unfolded case. Their graph routing status is separate.
-/
theorem productive_case_resolves (kind : ProductiveCase) (asynchronous bus : Bool) :
    resolve "dec_fir_async" (productiveCaseParams kind asynchronous bus)
      (productiveCaseResolution kind) exactColumnPolicies =
      .ok (.active (productiveCaseConfig kind asynchronous bus)) := by
  cases kind <;> cases asynchronous <;> cases bus <;> rfl

theorem productive_case_shape (kind : ProductiveCase) (asynchronous bus : Bool) :
    let c := productiveCaseConfig kind asynchronous bus;
    c.nInputs = productiveCaseInputs kind ∧
    c.folded = (productiveCaseShape kind).1 ∧
    c.columnCount = (productiveCaseShape kind).2 ∧
    c.asyncOps = asynchronous ∧ c.busInput = bus ∧
    productiveCaseTime kind = 2 * c.columnCount := by
  cases kind <;> cases asynchronous <;> cases bus <;> decide

theorem productive_single_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .single asynchronous bus = (3, 5) := by
  cases asynchronous <;> cases bus <;> decide

theorem productive_folded_single_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .foldedSingle asynchronous bus = (6, 10) := by
  cases asynchronous <;> cases bus <;> decide

theorem productive_many_lane_single_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .manyLaneSingle asynchronous bus = (9, 15) := by
  cases asynchronous <;> cases bus <;> decide

theorem productive_unfolded_odd_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .unfoldedOdd asynchronous bus = (18, 30) := by
  cases asynchronous <;> cases bus <;> decide

theorem productive_unfolded_even_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .unfoldedEven asynchronous bus = (15, 25) := by
  cases asynchronous <;> cases bus <;> decide

theorem productive_folded_even_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .foldedEven asynchronous bus = (24, 40) := by
  cases asynchronous <;> cases bus <;> decide

theorem productive_folded_odd_delivery (asynchronous bus : Bool) :
    productiveCaseCodes .foldedOdd asynchronous bus = (54, 90) := by
  cases asynchronous <;> cases bus <;> decide

/-- Every structural partition in the finite witness table produces both a
nonzero real component and a nonzero imaginary component after finite fill.
The table contains an asymmetric unfolded even-column configuration;
the folding result is computed from the supplied coefficients.
-/
theorem productive_partition_delivery (kind : ProductiveCase) (asynchronous bus : Bool) :
    productiveCaseCodes kind asynchronous bus = productiveCaseExpected kind := by
  cases kind with
  | single => exact productive_single_delivery asynchronous bus
  | foldedSingle => exact productive_folded_single_delivery asynchronous bus
  | manyLaneSingle => exact productive_many_lane_single_delivery asynchronous bus
  | unfoldedOdd => exact productive_unfolded_odd_delivery asynchronous bus
  | unfoldedEven => exact productive_unfolded_even_delivery asynchronous bus
  | foldedEven => exact productive_folded_even_delivery asynchronous bus
  | foldedOdd => exact productive_folded_odd_delivery asynchronous bus

theorem productive_partition_nonzero (kind : ProductiveCase) (asynchronous bus : Bool) :
    (productiveCaseCodes kind asynchronous bus).1 ≠ 0 ∧
    (productiveCaseCodes kind asynchronous bus).2 ≠ 0 := by
  rw [productive_partition_delivery]
  cases kind <;> decide

/-- Identical packed high bits have different numerical interpretations under
the two source `input_type` settings. The output has signed width16 and point0. -/
def highBitPackedParams (signed asynchronous : Bool) : Params :=
  { witnessParams 1 1 asynchronous true 0 0 0 with
    inputType := if signed then "Signed" else "Unsigned" }

def highBitPackedConfig (signed asynchronous : Bool) : Config :=
  makeConfig (highBitPackedParams signed asynchronous)
    (witnessResolution 1 1) exactColumnPolicies

/-- Word 33023 has high byte 128 and low byte 255. Scalar payloads are zero,
so these witnesses specifically exercise the packed path and its signedness.
-/
def highBitPackedInput (_t : Nat) : Input :=
  ⟨true, true, fun _ => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, 33023⟩

def highBitPackedExpected (signed : Bool) : Int × Int :=
  if signed then (-128, -1) else (128, 255)

def highBitPackedCodes (signed asynchronous : Bool) : Int × Int :=
  let value := executeNamed (highBitPackedConfig signed asynchronous)
    usualOutputPolicies productiveCaseInitial highBitPackedInput 2
  (value.data.real.code, value.data.imag.code)

theorem high_bit_packed_resolves (signed asynchronous : Bool) :
    resolve "dec_fir_async" (highBitPackedParams signed asynchronous)
      (witnessResolution 1 1) exactColumnPolicies =
      .ok (.active (highBitPackedConfig signed asynchronous)) := by
  cases signed <;> cases asynchronous <;> rfl

theorem high_bit_packed_shape (signed asynchronous : Bool) :
    let c := highBitPackedConfig signed asynchronous;
    c.nInputs = 1 ∧ c.columnCount = 1 ∧ c.folded = false ∧
    c.busInput = true ∧ c.inputFormat = ⟨8, 0, signed⟩ ∧
    c.outputFormat = ⟨16, 0, true⟩ := by
  cases signed <;> cases asynchronous <;> decide

/-- Signed decoding gives (-128,-1); unsigned decoding gives (128,255), for
both enable modes after explicit finite fill at the named internal ports.
-/
theorem high_bit_packed_delivery (signed asynchronous : Bool) :
    highBitPackedCodes signed asynchronous = highBitPackedExpected signed := by
  cases signed <;> cases asynchronous <;> decide

theorem high_bit_packed_nonzero (signed asynchronous : Bool) :
    (highBitPackedCodes signed asynchronous).1 ≠ 0 ∧
    (highBitPackedCodes signed asynchronous).2 ≠ 0 := by
  rw [high_bit_packed_delivery]
  cases signed <;> decide

/-! ## Order-distinguishing witnesses

Two lanes, nonzero latencies (add = mult = convert = 1) and an input whose
real lanes differ by lane and by clock: lane 0 carries `t`, lane 1 carries
`10 + 2t`; imaginary lanes carry the constants 1 and 2.

* Unfolded `[1,2,3,4]` gives two columns with source groups
  `coeff(2:-1:1) = [2,1]` and `coeff(4:-1:3) = [4,3]`. At clock 8 the real
  output is `2*4 + 1*18 + 4*3 + 3*16 = 86`. Unreversed groups give 113;
  exchanged column offsets give 92; equal column offsets give 96.
* Folded `[1,2,2,1]` gives one doubled column with group `[2,1]`, forward
  stage 0 and backward stage 1. At clock 6 the real output is
  `2*(2 + 12) + 1*(14 + 1) = 43`. Without folded lane reversal it is 32;
  unreversed groups give 44; a backward offset of 0 or 2 gives 48 or 38.

Both use the total latency 4 established by `nominalLatency`.
-/

def orderCoefficients : Bool → List Fixed
  | true => [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩]
  | false => [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩]

def orderParams (folded asynchronous bus : Bool) : Params :=
  { witnessParams 2 2 asynchronous bus 1 1 1 with
    coefficients := orderCoefficients folded }

def orderResolution (_folded : Bool) : Resolution :=
  {}

def orderConfig (folded asynchronous bus : Bool) : Config :=
  makeConfig (orderParams folded asynchronous bus) (orderResolution folded)
    exactColumnPolicies

def orderLane (t i : Nat) : Pair :=
  if i = 0 then ⟨⟨Int.ofNat t, 0⟩, ⟨1, 0⟩⟩
  else ⟨⟨10 + 2 * Int.ofNat t, 0⟩, ⟨2, 0⟩⟩

def orderInput (t : Nat) : Input :=
  ⟨true, true, orderLane t,
    packedPairs ⟨8, 0, true⟩ ((List.range 2).map (orderLane t))⟩

def orderTime (folded : Bool) : Nat := if folded then 6 else 8

def orderExpected (folded : Bool) : Int × Int := if folded then (43, 9) else (86, 14)

def orderCodes (folded asynchronous bus : Bool) : Int × Int :=
  let value := executeNamed (orderConfig folded asynchronous bus)
    usualOutputPolicies productiveCaseInitial orderInput (orderTime folded)
  (value.data.real.code, value.data.imag.code)

theorem order_case_resolves (folded asynchronous bus : Bool) :
    resolve "dec_fir_async" (orderParams folded asynchronous bus)
      (orderResolution folded) exactColumnPolicies =
      .ok (.active (orderConfig folded asynchronous bus)) := by
  cases folded <;> cases asynchronous <;> cases bus <;> rfl

theorem order_case_shape (folded asynchronous bus : Bool) :
    let c := orderConfig folded asynchronous bus;
    c.nInputs = 2 ∧ c.folded = folded ∧
    c.columnCount = (if folded then 1 else 2) ∧
    coefficientGroup c 0 = ([⟨2, 0⟩, ⟨1, 0⟩] : List Fixed) ∧
    (folded = false → coefficientGroup c 1 = ([⟨4, 0⟩, ⟨3, 0⟩] : List Fixed)) ∧
    c.addLatency = 1 ∧ c.multLatency = 1 ∧ c.convLatency = 1 ∧
    nominalLatency c = 4 ∧
    orderTime folded = nominalLatency c + 2 * c.columnCount := by
  cases folded <;> cases asynchronous <;> cases bus <;> decide

/-- Exact delivery for lane- and time-distinct input at nonzero latencies,
for both enable modes and both data interfaces. -/
theorem order_distinguishing_delivery (folded asynchronous bus : Bool) :
    orderCodes folded asynchronous bus = orderExpected folded := by
  cases folded <;> cases asynchronous <;> cases bus <;> decide

end CasperLean.DecFirAsync
