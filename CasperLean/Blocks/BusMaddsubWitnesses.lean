import CasperLean.Blocks.BusMaddsubContract

/-! Productive arithmetic witnesses and repaired-source regressions computed
by the Lean kernel. Universal contracts live in Config, Semantics and Contract. -/
namespace Casper.BusMaddsub

def dataView (r : Resolved) (input : Inputs) (t : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let packet ← executeData r input t
  match packet.value with
  | .error _ => none
  | .ok word => some (packet.abOrigin, packet.cOrigin, packet.sampledAt, word.bits)

def arithmeticView (lane : Lane) (sub : Bool) (a b c : Nat) : Option Nat :=
  match addNode lane sub (multiplyNode lane a b) c with
  | .ok n => some n
  | .error _ => none

def scalarLane : Lane :=
  ⟨0, 0, 0, 0, ⟨0, 8, 0, 1⟩, ⟨0, 8, 0, 1⟩, ⟨0, 8, 0, 1⟩,
    8, 0, true, .truncate, .wrap⟩

theorem signed_unsigned_distinguishing_witness :
    arithmeticView scalarLane false 255 2 1 = some 255 ∧
    arithmeticView { scalarLane with
      fieldA := ⟨0, 8, 0, 0⟩,
      widthOut := 16, signedOut := false } false 255 2 1 = some 511 := by decide

theorem subtraction_and_overflow_witness :
    arithmeticView { scalarLane with signedOut := false } true 0 2 1 = some 255 ∧
    arithmeticView { scalarLane with signedOut := false, overflow := .saturate }
      true 0 2 1 = some 0 ∧
    arithmeticView { scalarLane with signedOut := false, overflow := .flagError }
      true 0 2 1 = none := by decide

theorem signed_saturation_and_flag_witness :
    arithmeticView { scalarLane with overflow := .saturate } false 100 2 0 = some 127 ∧
    arithmeticView { scalarLane with overflow := .flagError } false 100 2 0 = none ∧
    arithmeticView scalarLane false 100 2 0 = some 200 := by decide

theorem rounding_and_negative_point_witness :
    arithmeticView { scalarLane with pointOut := -1 } false 3 1 0 = some 1 ∧
    arithmeticView { scalarLane with pointOut := -1, quant := .roundAway }
      false 3 1 0 = some 2 ∧
    arithmeticView { scalarLane with pointOut := -1, quant := .roundAway }
      false 253 1 0 = some 254 := by decide

def timingInputs : Inputs :=
  ⟨fun _ => some ⟨8, 2⟩, fun _ => some ⟨8, 3⟩,
   fun t => some ⟨8, t⟩, fun t => t == 0 || t == 3⟩

def asyncParams : Params :=
  { singletonParams with multLatency := 1, addLatency := 2, asyncAdd := true }

def asyncResolved : Resolved :=
  { singletonResolved with
    parameters := asyncParams, multDelay := 1,
    enDelay := 1, addDelay := 2, asyncAdd := true }

theorem asynchronous_configuration_witness :
    resolve asyncParams = .ok (some asyncResolved) := by decide

/-- The first admitted arithmetic result and its token arrive together after
one multiplier clock plus two free-running adder clocks. -/
theorem admission_and_data_coincide_witness :
    executeValid asyncResolved timingInputs 3 = some (some true) ∧
    dataView asyncResolved timingInputs 3 = some (0, 1, 1, 7) := by decide

/-- A bubble repeats the previously admitted operands while dvalid remains
false; the arithmetic pipeline continues to advance on wall-clock time. -/
theorem bubble_repeats_previous_operands_witness :
    executeValid asyncResolved timingInputs 5 = some (some false) ∧
    dataView asyncResolved timingInputs 5 = some (0, 1, 3, 7) := by decide

/-- The next token accompanies the next admitted operand identities instead
of relabeling the prior held result. -/
theorem next_admission_has_new_identity_witness :
    executeValid asyncResolved timingInputs 6 = some (some true) ∧
    dataView asyncResolved timingInputs 6 = some (3, 4, 4, 10) := by decide

def alignedParams : Params := { singletonParams with multLatency := 2, alignC := true }
def alignedResolved : Resolved :=
  { singletonResolved with
    parameters := alignedParams, multDelay := 2, cDelay := 2, enDelay := 2 }

theorem aligned_configuration_witness :
    resolve alignedParams = .ok (some alignedResolved) := by decide

theorem align_c_preserves_clock_witness :
    dataView alignedResolved timingInputs 2 = some (0, 0, 2, 6) := by decide

def zeroLatencyAsyncParams : Params := { singletonParams with asyncAdd := true }
def zeroLatencyAsyncResolved : Resolved :=
  { singletonResolved with parameters := zeroLatencyAsyncParams, asyncAdd := true }

theorem zero_latency_async_configuration_witness :
    resolve zeroLatencyAsyncParams = .ok (some zeroLatencyAsyncResolved) := by decide

theorem zero_latency_async_delivery_witness :
    executeValid zeroLatencyAsyncResolved timingInputs 0 = some (some true) ∧
    dataView zeroLatencyAsyncResolved timingInputs 0 = some (0, 0, 0, 6) := by decide

def resolvedView (params : Params) (input : Inputs) (t : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  match resolve params with
  | .ok (some r) => dataView r input t
  | _ => none

def complexInputs : Inputs :=
  ⟨fun _ => some ⟨32, 0x01020304⟩, fun _ => some ⟨16, 0x0203⟩,
   fun _ => some ⟨32, 0⟩, fun _ => false⟩

theorem complex_lane_order_witness :
    resolvedView complexWitnessParams complexInputs 0 =
      some (0, 0, 0, 0x000200040009000c) := by decide

def offReplicationInputs : Inputs :=
  ⟨fun _ => some ⟨8, 0x04⟩, fun _ => some ⟨32, 0x01010101⟩,
   fun _ => some ⟨32, 0⟩, fun _ => false⟩

theorem off_replication_reuses_input_payload_witness :
    resolvedView offReplicationWitnessParams offReplicationInputs 0 =
      some (0, 0, 0, 0x0004000400040004) := by decide

theorem positive_width_useful_operation (w : Nat) (t : Nat)
    (bounded : w + 1 ≤ Casper.BusMultFamily.flintmax) :
    resolve (positiveWidthParams w) = .ok (some (positiveWidthResolved w)) ∧
    dataView (positiveWidthResolved w) (zeroInputs (w + 1) (w + 1) (w + 1)
      (fun _ => false)) t = some (t, t, t, 0) := by
  constructor
  · exact positive_width_configuration w bounded
  · have fit : ZeroFits (positiveWidthResolved w) (w + 1) (w + 1) (w + 1) := by
      intro l hl
      simp [positiveWidthResolved, singletonResolved] at hl
      subst l
      simp [positiveWidthResolved, singletonResolved]
    have zero := all_formats_zero_productive (positiveWidthResolved w) (w + 1)
      (w + 1) (w + 1) fit
    simp [dataView, executeData_contract, dataSpec, sampleTime, sampleSpec,
      abSampleTime, cSampleTime, positiveWidthResolved, singletonResolved,
      Resolved.multiplierDelay, zeroInputs] at zero ⊢
    simp [zero]

end Casper.BusMaddsub
