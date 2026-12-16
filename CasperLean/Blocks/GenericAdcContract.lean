import CasperLean.Core.Ports
import CasperLean.Blocks.GenericAdcSource
import CasperLean.Blocks.GenericAdcPlan
import CasperLean.Blocks.GenericAdcNumeric
import CasperLean.Blocks.GenericAdcTrace

/-!
Composition of the source-shaped generic_adc planner, exact rational
preprocessing, indexed Downsample/Integer Delay interpreter, conversion,
preconversion over-range comparison, sync, and direct data-valid paths.

The delay fill values below are already-scaled values: the source places the
delay AFTER Gain and Bias.  Width one is included in the algebraic model; the
source requests a zero-width lower Slice in that case, whose vendor legality is
external.  Zero demux factors have empty data interfaces.  The signed raw
planner remains an algebraic component. checkedDraw rejects illegal interleaving
and nonpositive widths before it can become an initialized source drawing.
No theorem identifies this interpreter with Netlist.run or a Simulink scheduler.
-/

namespace Casper.Blocks.GenericAdc

structure Config where
  inputs : Nat
  factor : Nat
  lowBits : Nat
  interleaved : Bool
  overRange : Bool
  sync : Bool
  dataValid : Bool
  rounding : Numeric.Rounding
  overflow : Numeric.Overflow

def width (c : Config) : Nat := c.lowBits + 1

def rawConfig (c : Config) : RawConfig :=
  ⟨c.inputs, c.factor, width c, c.interleaved, c.overRange, c.sync, c.dataValid⟩

def resolve (c : RawConfig) (rounding : Numeric.Rounding)
    (overflow : Numeric.Overflow) : Config :=
  ⟨c.inputs.toNat, c.outputs.toNat, (c.bits - 1).toNat,
    c.interleaved, c.overRange, c.sync, c.dataValid, rounding, overflow⟩

theorem resolve_roundtrip (c : RawConfig) (rounding : Numeric.Rounding)
    (overflow : Numeric.Overflow) (hi : 0 ≤ c.inputs) (ho : 0 ≤ c.outputs)
    (hb : 0 < c.bits) : rawConfig (resolve c rounding overflow) = c := by
  cases c
  dsimp at hi ho hb
  simp only [resolve, rawConfig, width]
  congr 1 <;> omega

theorem runtime_domain_partition (c : RawConfig) (rounding : Numeric.Rounding)
    (overflow : Numeric.Overflow) :
    c.inputs < 0 ∨ c.outputs < 0 ∨ c.bits ≤ 0 ∨
      rawConfig (resolve c rounding overflow) = c := by
  by_cases hi : c.inputs < 0
  · exact Or.inl hi
  · by_cases ho : c.outputs < 0
    · exact Or.inr (Or.inl ho)
    · by_cases hb : c.bits ≤ 0
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr
          (resolve_roundtrip c rounding overflow (by omega) (by omega) (by omega))))

theorem positive_width (c : Config) : 0 < (rawConfig c).bits := by
  simp [rawConfig, width]

def syncPorts (c : Config) : Nat :=
  if c.sync then Trace.syncCount c.interleaved c.factor else 0

structure Inputs (c : Config) where
  data : Fin c.inputs → Nat → Numeric.Fraction
  sync : Nat → Bool
  valid : Nat → Bool

/-- Both data fill values inhabit the scaled domain after Gain and Bias. -/
structure Fill (c : Config) where
  dataFirst : Fin c.inputs → Nat → Numeric.Fraction
  dataSecond : Fin c.inputs → Nat → Numeric.Fraction
  syncFirst : Nat → Bool
  syncSecond : Nat → Bool

structure DataWord where
  code : Option Int
  sourceClock : Option Nat
  channel : Nat
  lane : Nat
  width : Int
  binaryPoint : Int
  requestedPort : Int
  gatewayIndexTwice : Int
  signed : Bool

/-- Source-shaped preprocessing precedes sampling and the delay state. -/
def dataCell (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane tick : Nat) : Trace.Cell Numeric.Fraction :=
  Trace.output c.factor lane lane (fill.dataFirst channel lane) (fill.dataSecond channel lane)
    (fun t => Numeric.affine c.lowBits (input.data channel t)) tick

def dataWord (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) : DataWord :=
  let cell := dataCell c fill input channel lane.val tick
  let shape := Plan.drawDataLane (rawConfig c) channel.val lane.val
  ⟨Numeric.scaledOutput c.lowBits c.rounding c.overflow cell.value,
    cell.sourceClock, shape.channel, shape.lane, shape.width, shape.binaryPoint,
    shape.outputPort, shape.gatewayIndexTwice, true⟩

def overRangeOutput (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) : Option Bool :=
  if c.overRange ∧ 0 < c.factor then
    some ((List.range c.factor).any fun lane =>
      Numeric.scaledOutOfRange c.lowBits (dataCell c fill input channel lane tick).value)
  else none

def syncCell (c : Config) (fill : Fill c) (input : Inputs c)
    (lane : Fin (syncPorts c)) (tick : Nat) : Trace.Cell Bool :=
  Trace.output c.factor (Trace.syncPhase c.interleaved lane.val) lane.val
    (fill.syncFirst lane.val) (fill.syncSecond lane.val) input.sync tick

structure Outputs (c : Config) where
  data : Fin c.inputs → Fin c.factor → DataWord
  overRange : Fin c.inputs → Option Bool
  sync : Fin (syncPorts c) → Trace.Cell Bool
  valid : Option Bool

def execute (c : Config) (fill : Fill c) (input : Inputs c) (tick : Nat) : Outputs c :=
  ⟨fun channel lane => dataWord c fill input channel lane tick,
    fun channel => overRangeOutput c fill input channel tick,
    fun lane => syncCell c fill input lane tick,
    Trace.validGateway c.dataValid input.valid tick⟩

/- Independent public arithmetic and history formulas.  None of the definitions
   in this section calls dataCell, dataWord, execute, Numeric.affine,
   Numeric.scaledOutput, or the stateful Trace.output interpreter. -/

def affineSpec (c : Config) (x : Numeric.Fraction) : Numeric.Fraction :=
  ⟨(2 * (Numeric.halfRange c.lowBits : Int) - 1) *
      (x.numerator + (x.denominator : Int)),
    2 * x.denominator, by have h := x.positive; omega⟩

def dataCellSpec (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane tick : Nat) : Trace.Cell Numeric.Fraction :=
  Trace.specification c.factor lane lane (fill.dataFirst channel lane) (fill.dataSecond channel lane)
    (fun t => affineSpec c (input.data channel t)) tick

def gatewayIndexSpec (c : Config) (channel lane : Nat) : Int :=
  if c.interleaved then
    2 * ((channel : Int) * (c.factor : Int) + (lane / 2 : Nat)) +
      (c.factor : Int) * (lane % 2 : Nat)
  else 2 * ((channel : Int) * (c.factor : Int) + (lane : Int))

def dataWordSpec (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) : DataWord :=
  let cell := dataCellSpec c fill input channel lane.val tick
  ⟨Numeric.scaledOutputSpec c.lowBits c.rounding c.overflow cell.value,
    cell.sourceClock, channel.val, lane.val, (c.lowBits : Int) + 1, c.lowBits,
    (channel.val : Int) * ((c.factor : Int) + (if c.overRange then 1 else 0)) + lane.val + 1,
    gatewayIndexSpec c channel.val lane.val, true⟩

def overRangePredicateSpec (c : Config) (x : Numeric.Fraction) : Bool :=
  decide (x.numerator < 0 ∨
    (2 * (Numeric.halfRange c.lowBits : Int) - 1) * (x.denominator : Int) < x.numerator)

def overRangeSpec (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) : Option Bool :=
  if c.overRange ∧ 0 < c.factor then
    some ((List.range c.factor).any fun lane =>
      overRangePredicateSpec c (dataCellSpec c fill input channel lane tick).value)
  else none

def syncCellSpec (c : Config) (fill : Fill c) (input : Inputs c)
    (lane : Fin (syncPorts c)) (tick : Nat) : Trace.Cell Bool :=
  Trace.specification c.factor (if c.interleaved then 2 * lane.val else lane.val) lane.val
    (fill.syncFirst lane.val) (fill.syncSecond lane.val) input.sync tick

def specification (c : Config) (fill : Fill c) (input : Inputs c) (tick : Nat) : Outputs c :=
  ⟨fun channel lane => dataWordSpec c fill input channel lane tick,
    fun channel => overRangeSpec c fill input channel tick,
    fun lane => syncCellSpec c fill input lane tick,
    if c.dataValid then some (input.valid tick) else none⟩

theorem affine_input_contract (c : Config) (x : Numeric.Fraction) :
    Numeric.affine c.lowBits x = affineSpec c x := by
  unfold Numeric.affine affineSpec
  simp only [Numeric.gain_bias_contract, Numeric.affineNumerator, Numeric.maximumCode]

theorem data_cell_contract (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane tick : Nat) :
    dataCell c fill input channel lane tick = dataCellSpec c fill input channel lane tick := by
  simp only [dataCell, dataCellSpec, Trace.trace_contract, affine_input_contract]

theorem data_word_contract (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) :
    dataWord c fill input channel lane tick = dataWordSpec c fill input channel lane tick := by
  simp [dataWord, dataWordSpec, data_cell_contract, Numeric.scaled_numerical_contract,
    Plan.drawDataLane, rawConfig, width, Plan.flag, Plan.gatewayIndexTwice, gatewayIndexSpec]
  exact ⟨rfl, rfl⟩

theorem over_range_contract (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) :
    overRangeOutput c fill input channel tick = overRangeSpec c fill input channel tick := by
  simp only [overRangeOutput, overRangeSpec, data_cell_contract]
  rfl

theorem overrange_lane_iff (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) :
    overRangeOutput c fill input channel tick = some true ↔
      c.overRange = true ∧ 0 < c.factor ∧ ∃ lane, lane < c.factor ∧
        Numeric.scaledOutOfRange c.lowBits (dataCell c fill input channel lane tick).value = true := by
  by_cases h : c.overRange = true ∧ 0 < c.factor
  · simp only [overRangeOutput, if_pos h, Option.some.injEq, List.any_eq_true, List.mem_range]
    constructor
    · intro hex
      obtain ⟨lane, hl, hp⟩ := hex
      exact ⟨h.1, h.2, lane, hl, hp⟩
    · intro hex
      obtain ⟨_, _, lane, hl, hp⟩ := hex
      exact ⟨lane, hl, hp⟩
  · constructor
    · intro hex
      simp [overRangeOutput, h] at hex
    · intro hex
      exact (h ⟨hex.1, hex.2.1⟩).elim

/-- The OR output is exactly the existence of an out-of-range delayed lane. -/
theorem overrange_detected_iff (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) :
    overRangeOutput c fill input channel tick = some true ↔
      c.overRange = true ∧ 0 < c.factor ∧ ∃ lane, lane < c.factor ∧
        (let x := (dataCellSpec c fill input channel lane tick).value
         x.numerator < 0 ∨ Numeric.maximumCode c.lowBits * (x.denominator : Int) < x.numerator) := by
  rw [overrange_lane_iff]
  simp [data_cell_contract, Numeric.scaledOutOfRange]

theorem sync_cell_contract (c : Config) (fill : Fill c) (input : Inputs c)
    (lane : Fin (syncPorts c)) (tick : Nat) :
    syncCell c fill input lane tick = syncCellSpec c fill input lane tick := by
  simp only [syncCell, syncCellSpec, Trace.trace_contract, Trace.syncPhase]

/-- All public values, identities, metadata, and sidebands, for every tick. -/
theorem family_contract (c : Config) (fill : Fill c) (input : Inputs c) (tick : Nat) :
    execute c fill input tick = specification c fill input tick := by
  simp only [execute, specification, data_word_contract, over_range_contract,
    sync_cell_contract, Trace.validGateway]

def finiteRun (c : Config) (fill : Fill c) (input : Inputs c)
    (horizon : Nat) : Fin horizon → Outputs c :=
  fun tick => execute c fill input tick.val

theorem finite_family_contract (c : Config) (fill : Fill c) (input : Inputs c)
    (horizon : Nat) (tick : Fin horizon) :
    finiteRun c fill input horizon tick = specification c fill input tick.val := by
  exact family_contract c fill input tick.val

theorem family_prefix_consistency (c : Config) (fill : Fill c) (input : Inputs c)
    (small large : Nat) (h : small ≤ large) (tick : Fin small) :
    finiteRun c fill input small tick =
      finiteRun c fill input large ⟨tick.val, Nat.lt_of_lt_of_le tick.isLt h⟩ := by
  rfl

theorem source_delay_correspondence (lane : Nat) : Source.laneDelay lane = Trace.delay lane := by
  rfl

theorem source_sync_correspondence (c : Config) (lane : Nat) :
    (Plan.drawSyncLane (rawConfig c) lane).phase = Trace.syncPhase c.interleaved lane ∧
    (Plan.drawSyncLane (rawConfig c) lane).delay = Trace.delay lane := by
  cases hi : c.interleaved <;>
    simp [Plan.drawSyncLane, rawConfig, Trace.syncPhase, Source.laneDelay, Trace.delay,
      hi, Nat.mul_comm]

theorem sync_data_delay_alignment (c : Config) (lane : Nat) :
    Trace.delay (Trace.syncPhase c.interleaved lane) = Trace.delay lane := by
  by_cases h : lane = 0
  · simp [Trace.delay, Trace.syncPhase, h]
  · have htwo : 2 * lane ≠ 0 := by omega
    cases hi : c.interleaved <;> simp [Trace.delay, Trace.syncPhase, hi, h, htwo]

theorem data_slot_count (c : Config) :
    (Plan.dataLanes (rawConfig c)).length = c.inputs * c.factor := by
  simpa [rawConfig] using Plan.data_lane_count (rawConfig c)

theorem data_input_count (c : Config) :
    (Plan.dataInputs (rawConfig c)).length = c.inputs := by
  simpa [rawConfig] using Plan.data_input_count (rawConfig c)

theorem sync_slot_count (c : Config) :
    (Plan.syncLanes (rawConfig c)).length = syncPorts c := by
  rw [Plan.sync_lane_count]
  cases hi : c.interleaved <;> cases hs : c.sync <;>
    simp [rawConfig, syncPorts, Trace.syncCount, hi, hs] <;> omega

theorem sync_iterations_match (c : Config) :
    Plan.syncIterations (rawConfig c) = Trace.syncCount c.interleaved c.factor := by
  cases hi : c.interleaved <;>
    simp [Plan.syncIterations, Plan.syncDivisor, rawConfig, Trace.syncCount, hi] <;> omega

theorem runtime_sync_enabled (c : Config) (lane : Fin (syncPorts c)) : c.sync = true := by
  by_cases hs : c.sync = true
  · exact hs
  · have hl := lane.isLt
    simp [syncPorts, hs] at hl

theorem runtime_sync_lane_is_generated (c : Config) (lane : Fin (syncPorts c)) :
    ∃ p ∈ Plan.syncLanes (rawConfig c), Plan.SyncLaneSpec (rawConfig c) lane.val p := by
  have hs := runtime_sync_enabled c lane
  apply Plan.every_sync_lane_generated (rawConfig c) lane.val hs
  rw [sync_iterations_match]
  simpa [syncPorts, hs] using lane.isLt

theorem every_generated_sync_has_runtime_slot (c : Config) (p : Plan.SyncLane)
    (h : p ∈ Plan.syncLanes (rawConfig c)) :
    ∃ lane : Fin (syncPorts c), Plan.SyncLaneSpec (rawConfig c) lane.val p := by
  obtain ⟨hs, lane, hl, hp⟩ := Plan.generated_sync_lane (rawConfig c) p h
  have hs' : c.sync = true := hs
  refine ⟨⟨lane, ?_⟩, hp⟩
  simpa [syncPorts, hs', sync_iterations_match] using hl

theorem overrange_slot_count (c : Config) :
    (Plan.overRangeGroups (rawConfig c)).length =
      (if c.overRange ∧ 0 < c.factor then c.inputs else 0) := by
  rw [Plan.over_range_count]
  simp [rawConfig]

theorem overrange_group_metadata (c : Config) (channel : Fin c.inputs)
    (hr : c.overRange = true) (hf : 0 < c.factor) :
    ∃ p ∈ Plan.overRangeGroups (rawConfig c),
      Plan.OverRangeSpec (rawConfig c) channel.val p := by
  apply Plan.every_over_range_group_generated (rawConfig c) channel.val hr
  · simpa [rawConfig] using hf
  · simpa [rawConfig] using channel.isLt

/-- The doubled requested valid port retains half-integers for odd interleave. -/
theorem direct_valid_port_metadata (c : Config) :
    Plan.directValid (rawConfig c) =
      (if c.dataValid then
        some ⟨(c.inputs : Int) + (if c.sync then 1 else 0) + 1,
          2 * ((c.factor : Int) * (c.inputs : Int) +
            (if c.overRange then 1 else 0) * (c.inputs : Int) + 1) +
            (if c.interleaved then (c.factor : Int) else 2 * (c.factor : Int)) *
              (if c.sync then 1 else 0)⟩
      else none) := by
  rfl

theorem runtime_lane_is_generated (c : Config) (channel : Fin c.inputs) (lane : Fin c.factor) :
    ∃ p ∈ Plan.dataLanes (rawConfig c),
      Plan.DataLaneSpec (rawConfig c) channel.val lane.val p := by
  exact Plan.every_data_lane_generated (rawConfig c) channel.val lane.val
    (by simpa [rawConfig] using channel.isLt) (by simpa [rawConfig] using lane.isLt)

theorem every_generated_lane_has_runtime_slot (c : Config) (p : Plan.DataLane)
    (h : p ∈ Plan.dataLanes (rawConfig c)) :
    ∃ channel : Fin c.inputs, ∃ lane : Fin c.factor,
      Plan.DataLaneSpec (rawConfig c) channel.val lane.val p := by
  obtain ⟨channel, hc, lane, hl, hp⟩ := Plan.generated_data_lane (rawConfig c) p h
  exact ⟨⟨channel, by simpa [rawConfig] using hc⟩,
    ⟨lane, by simpa [rawConfig] using hl⟩, hp⟩

/-- The finite runtime interfaces have exactly the source planner's slot counts. -/
theorem interface_contract (c : Config) :
    (Plan.dataInputs (rawConfig c)).length = c.inputs ∧
    (Plan.dataLanes (rawConfig c)).length = c.inputs * c.factor ∧
    (Plan.syncLanes (rawConfig c)).length = syncPorts c ∧
    (Plan.overRangeGroups (rawConfig c)).length =
      (if c.overRange ∧ 0 < c.factor then c.inputs else 0) ∧
    (∀ channel : Fin c.inputs, ∀ lane : Fin c.factor,
      ∃ p ∈ Plan.dataLanes (rawConfig c),
        Plan.DataLaneSpec (rawConfig c) channel.val lane.val p) ∧
    (∀ p ∈ Plan.dataLanes (rawConfig c),
      ∃ channel : Fin c.inputs, ∃ lane : Fin c.factor,
        Plan.DataLaneSpec (rawConfig c) channel.val lane.val p) := by
  exact ⟨data_input_count c, data_slot_count c, sync_slot_count c, overrange_slot_count c,
    runtime_lane_is_generated c, every_generated_lane_has_runtime_slot c⟩

theorem data_metadata (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) :
    (dataWord c fill input channel lane tick).channel = channel.val ∧
    (dataWord c fill input channel lane tick).lane = lane.val ∧
    (dataWord c fill input channel lane tick).width = (c.lowBits : Int) + 1 ∧
    (dataWord c fill input channel lane tick).binaryPoint = c.lowBits ∧
    (dataWord c fill input channel lane tick).signed = true := by
  simp [dataWord, Plan.drawDataLane, rawConfig, width]

theorem data_initialization (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) :
    (dataWord c fill input channel lane 0).code =
      Numeric.scaledOutput c.lowBits c.rounding c.overflow (fill.dataFirst channel lane.val) ∧
    (dataWord c fill input channel lane 0).sourceClock = none := by
  simp [dataWord, dataCell, Trace.initialized_output]

theorem data_delivery (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (event : Nat) :
    (dataWord c fill input channel lane (event + Trace.delay lane.val)).code =
      Numeric.output c.lowBits c.rounding c.overflow
        (input.data channel (c.factor * event + lane.val)) ∧
    (dataWord c fill input channel lane (event + Trace.delay lane.val)).sourceClock =
      some (c.factor * event + lane.val) := by
  simp [dataWord, dataCell, Trace.delivery_at, Numeric.gain_delay_conversion]

/-- Every input event has an identified output observation in its unique lane. -/
theorem every_analog_event_identified (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (hf : 0 < c.factor) (clock : Nat) :
    let lane : Fin c.factor := ⟨clock % c.factor, Nat.mod_lt clock hf⟩
    (dataWord c fill input channel lane (clock / c.factor + Trace.delay lane.val)).code =
      Numeric.output c.lowBits c.rounding c.overflow (input.data channel clock) ∧
    (dataWord c fill input channel lane (clock / c.factor + Trace.delay lane.val)).sourceClock =
      some clock := by
  intro lane
  have hd := data_delivery c fill input channel lane (clock / c.factor)
  have he := Nat.mod_add_div clock c.factor
  have hi : c.factor * (clock / c.factor) + lane.val = clock := by
    dsimp [lane]
    omega
  simpa [hi] using hd

theorem data_identity (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat)
    (h : Trace.delay lane.val ≤ tick) :
    (dataWord c fill input channel lane tick).sourceClock =
      some (c.factor * (tick - Trace.delay lane.val) + lane.val) := by
  exact congrArg Trace.Cell.sourceClock
    (Trace.delivered c.factor lane.val lane.val
      (fill.dataFirst channel lane.val) (fill.dataSecond channel lane.val)
      (fun t => Numeric.affine c.lowBits (input.data channel t)) tick h)

theorem data_no_duplicate_identity (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (left right : Nat)
    (hf : 0 < c.factor) (hl : Trace.delay lane.val ≤ left) (hr : Trace.delay lane.val ≤ right)
    (he : (dataWord c fill input channel lane left).sourceClock =
      (dataWord c fill input channel lane right).sourceClock) : left = right := by
  exact Trace.no_duplicate_identity c.factor lane.val lane.val hf
    (fill.dataFirst channel lane.val) (fill.dataSecond channel lane.val)
    (fun t => Numeric.affine c.lowBits (input.data channel t)) left right hl hr he

theorem data_event_unique (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (leftLane rightLane : Fin c.factor) (left right : Nat)
    (hl : Trace.delay leftLane.val ≤ left) (hr : Trace.delay rightLane.val ≤ right)
    (he : (dataWord c fill input channel leftLane left).sourceClock =
      (dataWord c fill input channel rightLane right).sourceClock) :
    leftLane.val = rightLane.val ∧ left = right := by
  rw [data_identity c fill input channel leftLane left hl,
    data_identity c fill input channel rightLane right hr] at he
  have hi : c.factor * (left - Trace.delay leftLane.val) + leftLane.val =
      c.factor * (right - Trace.delay rightLane.val) + rightLane.val := by
    simpa using he
  have hu := Trace.event_phase_unique c.factor (left - Trace.delay leftLane.val)
    (right - Trace.delay rightLane.val) leftLane.val rightLane.val leftLane.isLt rightLane.isLt hi
  have hd : Trace.delay leftLane.val = Trace.delay rightLane.val := congrArg Trace.delay hu.2
  exact ⟨hu.2, by omega⟩

theorem data_signed_range (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) (code : Int)
    (h : (dataWord c fill input channel lane tick).code = some code) :
    -(Numeric.halfRange c.lowBits : Int) ≤ code ∧ code < Numeric.halfRange c.lowBits := by
  exact Numeric.scaled_output_range c.lowBits c.rounding c.overflow
    (dataCell c fill input channel lane.val tick).value code h

theorem data_total (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat)
    (h : c.overflow ≠ .flag) :
    ∃ code, (dataWord c fill input channel lane tick).code = some code := by
  exact Numeric.scaled_output_total c.lowBits c.rounding c.overflow
    (dataCell c fill input channel lane.val tick).value h

/-- Every feature combination and every positive input/demux size is productive. -/
theorem positive_size_productive (c : Config) (fill : Fill c) (input : Inputs c)
    (hi : 0 < c.inputs) (hf : 0 < c.factor) (hm : c.overflow ≠ .flag) :
    ∃ channel : Fin c.inputs, ∃ lane : Fin c.factor, ∀ event,
      ∃ code, (dataWord c fill input channel lane (event + Trace.delay lane.val)).code = some code ∧
        (dataWord c fill input channel lane (event + Trace.delay lane.val)).sourceClock =
          some (c.factor * event) := by
  refine ⟨⟨0, hi⟩, ⟨0, hf⟩, ?_⟩
  intro event
  obtain ⟨code, hc⟩ := data_total c fill input ⟨0, hi⟩ ⟨0, hf⟩
    (event + Trace.delay 0) hm
  refine ⟨code, hc, ?_⟩
  simpa using (data_delivery c fill input ⟨0, hi⟩ ⟨0, hf⟩ event).2

theorem sync_phase_legal (c : Config) (lane : Fin (syncPorts c)) :
    Trace.syncPhase c.interleaved lane.val < c.factor := by
  have hl := lane.isLt
  by_cases hs : c.sync = true
  · apply Trace.sync_phase_in_range
    simpa [syncPorts, hs] using hl
  · simp [syncPorts, hs] at hl

theorem sync_delivery (c : Config) (fill : Fill c) (input : Inputs c)
    (lane : Fin (syncPorts c)) (event : Nat) :
    syncCell c fill input lane (event + Trace.delay lane.val) =
      ⟨input.sync (c.factor * event + Trace.syncPhase c.interleaved lane.val),
        some (c.factor * event + Trace.syncPhase c.interleaved lane.val)⟩ := by
  exact Trace.delivery_at c.factor (Trace.syncPhase c.interleaved lane.val) lane.val
    (fill.syncFirst lane.val) (fill.syncSecond lane.val) input.sync event

/-- Alignment is sample-identity alignment, not equality of data and sync values. -/
theorem sync_data_identity_alignment (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin (syncPorts c)) (tick : Nat)
    (h : Trace.delay lane.val ≤ tick) :
    (syncCell c fill input lane tick).sourceClock =
      (dataWord c fill input channel
        ⟨Trace.syncPhase c.interleaved lane.val, sync_phase_legal c lane⟩ tick).sourceClock := by
  have hd : Trace.delay (Trace.syncPhase c.interleaved lane.val) ≤ tick := by
    simpa [sync_data_delay_alignment] using h
  rw [data_identity c fill input channel
    ⟨Trace.syncPhase c.interleaved lane.val, sync_phase_legal c lane⟩ tick hd]
  have hs := congrArg Trace.Cell.sourceClock
    (Trace.delivered c.factor (Trace.syncPhase c.interleaved lane.val) lane.val
      (fill.syncFirst lane.val) (fill.syncSecond lane.val) input.sync tick h)
  simpa [syncCell, sync_data_delay_alignment] using hs

theorem valid_immediate (c : Config) (fill : Fill c) (input : Inputs c) (tick : Nat) :
    (execute c fill input tick).valid =
      (if c.dataValid then some (input.valid tick) else none) := by
  rfl

theorem valid_independent (c : Config) (fill : Fill c) (input : Inputs c)
    (other : Nat → Bool) (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) :
    dataWord c fill {input with valid := other} channel lane tick =
      dataWord c fill input channel lane tick := by
  rfl

def withModes (c : Config) (rounding : Numeric.Rounding) (overflow : Numeric.Overflow) : Config :=
  {c with rounding := rounding, overflow := overflow}

def inputsWithModes (c : Config) (input : Inputs c) (rounding : Numeric.Rounding)
    (overflow : Numeric.Overflow) : Inputs (withModes c rounding overflow) :=
  ⟨input.data, input.sync, input.valid⟩

def fillWithModes (c : Config) (fill : Fill c) (rounding : Numeric.Rounding)
    (overflow : Numeric.Overflow) : Fill (withModes c rounding overflow) :=
  ⟨fill.dataFirst, fill.dataSecond, fill.syncFirst, fill.syncSecond⟩

theorem overrange_quantization_independent (c : Config) (fill : Fill c) (input : Inputs c)
    (rounding : Numeric.Rounding) (overflow : Numeric.Overflow)
    (channel : Fin c.inputs) (tick : Nat) :
    overRangeOutput (withModes c rounding overflow) (fillWithModes c fill rounding overflow)
      (inputsWithModes c input rounding overflow) channel tick =
      overRangeOutput c fill input channel tick := by
  rfl

theorem empty_factor_has_no_overrange (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) (h : c.factor = 0) :
    overRangeOutput c fill input channel tick = none := by
  simp [overRangeOutput, h]

theorem disabled_overrange (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) (h : c.overRange = false) :
    overRangeOutput c fill input channel tick = none := by
  simp [overRangeOutput, h]

def constantInputs (c : Config) (value : Numeric.Fraction) : Inputs c :=
  ⟨fun _ _ => value, fun _ => false, fun _ => false⟩

def zeroFill (c : Config) : Fill c :=
  ⟨fun _ _ => Numeric.fraction 0, fun _ _ => Numeric.fraction 0,
    fun _ => false, fun _ => false⟩

theorem negative_endpoint_stream (c : Config) (fill : Fill c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (event : Nat) :
    (dataWord c fill (constantInputs c (Numeric.fraction (-1))) channel lane
      (event + Trace.delay lane.val)).code = some (-(Numeric.halfRange c.lowBits : Int)) ∧
    (dataWord c fill (constantInputs c (Numeric.fraction (-1))) channel lane
      (event + Trace.delay lane.val)).sourceClock = some (c.factor * event + lane.val) := by
  simpa [constantInputs, Numeric.negative_endpoint] using
    data_delivery c fill (constantInputs c (Numeric.fraction (-1))) channel lane event

/-- A productive stream exists for every policy, including conversion-error mode. -/
theorem all_policy_productive_witness (c : Config) (hi : 0 < c.inputs) (hf : 0 < c.factor) :
    ∃ channel : Fin c.inputs, ∃ lane : Fin c.factor, ∀ event,
      (dataWord c (zeroFill c) (constantInputs c (Numeric.fraction (-1))) channel lane
        (event + Trace.delay lane.val)).code = some (-(Numeric.halfRange c.lowBits : Int)) ∧
      (dataWord c (zeroFill c) (constantInputs c (Numeric.fraction (-1))) channel lane
        (event + Trace.delay lane.val)).sourceClock = some (c.factor * event) := by
  refine ⟨⟨0, hi⟩, ⟨0, hf⟩, ?_⟩
  intro event
  simpa using negative_endpoint_stream c (zeroFill c) ⟨0, hi⟩ ⟨0, hf⟩ event

/-- An input-side arithmetic safety condition for conversion-error mode. -/
def safeInput (c : Config) (x : Numeric.Fraction) : Prop :=
  let code := Numeric.roundedSpec c.rounding
    ((2 * (Numeric.halfRange c.lowBits : Int) - 1) * (x.numerator + (x.denominator : Int)))
    (2 * (x.denominator : Int))
  0 ≤ code ∧ code ≤ 2 * (Numeric.halfRange c.lowBits : Int) - 1

theorem flag_safe_delivery (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (event : Nat)
    (hm : c.overflow = .flag)
    (hs : safeInput c (input.data channel (c.factor * event + lane.val))) :
    ∃ code, (dataWord c fill input channel lane (event + Trace.delay lane.val)).code = some code ∧
      (dataWord c fill input channel lane (event + Trace.delay lane.val)).sourceClock =
        some (c.factor * event + lane.val) := by
  let x := input.data channel (c.factor * event + lane.val)
  let q := Numeric.roundedSpec c.rounding
    ((2 * (Numeric.halfRange c.lowBits : Int) - 1) * (x.numerator + (x.denominator : Int)))
    (2 * (x.denominator : Int))
  have hq : 0 ≤ q ∧ q ≤ 2 * (Numeric.halfRange c.lowBits : Int) - 1 := hs
  have hd := data_delivery c fill input channel lane event
  refine ⟨q - (Numeric.halfRange c.lowBits : Int), ?_, hd.2⟩
  rw [hd.1, Numeric.numerical_contract]
  simp [Numeric.outputSpec, Numeric.gatewaySpec, Numeric.boundedSpec, hm, hq, q, x]

def witnessConfig (inputs factor lowBits : Nat) (il overRange sync valid : Bool) : Config :=
  ⟨inputs, factor, lowBits, il, overRange, sync, valid, .nearestAway, .saturate⟩

theorem all_features_productive_witness (inputs factor lowBits : Nat)
    (hi : 0 < inputs) (hf : 0 < factor) (il overRange sync valid : Bool) :
    let c := witnessConfig inputs factor lowBits il overRange sync valid
    ∃ channel : Fin c.inputs, ∃ lane : Fin c.factor, ∀ event,
      ∃ code, (dataWord c (zeroFill c) (constantInputs c (Numeric.fraction 0))
        channel lane (event + Trace.delay lane.val)).code = some code ∧
        (dataWord c (zeroFill c) (constantInputs c (Numeric.fraction 0))
          channel lane (event + Trace.delay lane.val)).sourceClock = some (c.factor * event) := by
  intro c
  apply positive_size_productive c (zeroFill c) (constantInputs c (Numeric.fraction 0)) hi hf
  change Numeric.Overflow.saturate ≠ Numeric.Overflow.flag
  decide

/-- Direct validity may be false while a converted, identified data event is delivered. -/
theorem valid_false_productive_witness (il overRange sync : Bool) :
    let c := witnessConfig 1 2 7 il overRange sync true
    let input := constantInputs c (Numeric.fraction 0)
    let fill := zeroFill c
    (execute c fill input 2).valid = some false ∧
      (dataWord c fill input ⟨0, by change 0 < 1; decide⟩
        ⟨0, by change 0 < 2; decide⟩ 2).code = some 0 ∧
      (dataWord c fill input ⟨0, by change 0 < 1; decide⟩
        ⟨0, by change 0 < 2; decide⟩ 2).sourceClock = some 0 := by
  intro c input fill
  constructor
  · rfl
  · have hd := data_delivery c fill input ⟨0, by change 0 < 1; decide⟩
      ⟨0, by change 0 < 2; decide⟩ 0
    simpa [c, input, witnessConfig, constantInputs, Trace.delay,
      Numeric.eight_bit_zero_rounding_distinction.2] using hd

/-- Public fixed-source contract: legal initialization guards select the raw
    drawing, every valid/gateway index is integral, the whole generated graph
    matches the independent source inventory, and the complete runtime result
    agrees with the independent arithmetic/history specification at every tick. -/
theorem validated_family_contract (c : Config) (fill : Fill c) (input : Inputs c)
    (tick : Nat) (legal : Source.Legal (rawConfig c)) :
    Plan.checkedDraw (rawConfig c) = some (Plan.draw (rawConfig c)) ∧
    execute c fill input tick = specification c fill input tick ∧
    (∃ port : Int, 2 * port = Plan.validOutputPortTwice (rawConfig c)) ∧
    (∀ channel lane : Nat, ∃ index : Int,
      2 * index = Plan.gatewayIndexTwice (rawConfig c) channel lane) ∧
    Plan.generatedNodes (rawConfig c) = Plan.graphNodesSpec (rawConfig c) ∧
    Plan.generatedWires (rawConfig c) = Plan.graphWiresSpec (rawConfig c) := by
  exact ⟨(Plan.checked_draw_iff _ _).mpr ⟨legal, rfl⟩,
    family_contract c fill input tick,
    Plan.legal_valid_port_integral (rawConfig c) legal,
    fun channel lane => Plan.legal_gateway_index_integral (rawConfig c) channel lane legal,
    (Plan.full_graph_contract (rawConfig c)).1, (Plan.full_graph_contract (rawConfig c)).2⟩

/-- Nonempty legal witnesses exist for every switch and every numeric policy. -/
theorem all_switches_legal (il overRange sync valid : Bool) (rounding : Numeric.Rounding)
    (overflow : Numeric.Overflow) :
    Source.Legal (rawConfig ⟨1, 2, 7, il, overRange, sync, valid, rounding, overflow⟩) := by
  cases il <;> simp [Source.Legal, Source.interleaveAllowed, rawConfig, width]

end Casper.Blocks.GenericAdc

namespace Casper.Blocks.GenericAdc
namespace Simulink
open Casper.Simulink

inductive InPin (c : Config) where
  | data (i : Fin c.inputs)
  | valid (enabled : c.dataValid = true)

inductive OutPin (c : Config) where
  | data (i : Fin c.inputs) (j : Fin c.factor)
  | overRange (i : Fin c.inputs) (enabled : c.overRange = true) (active : 0 < c.factor)
  | syncLane (i : Fin (syncPorts c))
  | valid (enabled : c.dataValid = true)

def inputs (c : Config) (w bp : Nat) : Ports :=
  ⟨InPin c, fun | .data _ => signedTy w bp | .valid _ => flagTy, c.sync⟩

/-- Each generated sync lane samples its own phase. The shared pulse
observes lane zero when the drawing includes it. -/
def outputs (c : Config) : Ports :=
  ⟨OutPin c, fun | .data .. => signedTy (width c) c.lowBits | _ => flagTy,
    decide (0 < syncPorts c)⟩

def readPins {c : Config} {w bp : Nat} (x : Stream (inputs c w bp)) : Inputs c where
  data i t := ⟨((x t).data (.data i)).toInt, 2 ^ bp, Nat.two_pow_pos bp⟩
  sync := pulses x
  valid t := if h : c.dataValid then ((x t).data (.valid h)).getLsbD 0 else false

def frame (c : Config) (o : Outputs c) : PortFrame (outputs c) where
  data
    | .data i j => BitVec.ofInt _ ((o.data i j).code.getD 0)
    | .overRange i _ _ => BitVec.ofBool ((o.overRange i).getD false)
    | .syncLane i => BitVec.ofBool (o.sync i).value
    | .valid _ => BitVec.ofBool (o.valid.getD false)
  pulse := if h : 0 < syncPorts c then (o.sync ⟨0, h⟩).value else false

def block (c : Config) (fill : Fill c) (w bp : Nat) :
    SimulinkBlock (inputs c w bp) (outputs c) :=
  ⟨fun x t => frame c (execute c fill (readPins x) t)⟩

theorem spec (c : Config) (fill : Fill c) (w bp : Nat) :
    Spec (block c fill w bp) (fun x t => frame c (specification c fill (readPins x) t)) := by
  intro x
  funext t
  exact congrArg (frame c) (family_contract c fill (readPins x) t)

/-- Only the single-rate, silent-fill configuration is a uniform shift. -/
theorem sync (c : Config) (fill : Fill c) (w bp : Nat) (enabled : 0 < syncPorts c)
    (rate : c.factor = 1) (first : fill.syncFirst 0 = false) (second : fill.syncSecond 0 = false) :
    SyncContract (block c fill w bp) 2 := by
  refine ⟨runtime_sync_enabled c ⟨0, enabled⟩, decide_eq_true enabled, fun x => ?_⟩
  funext t
  change (decide (0 < syncPorts c) && (frame c (execute c fill (readPins x) t)).pulse) = _
  simp only [frame, dite_eq_left enabled, decide_eq_true enabled, Bool.true_and, execute,
    sync_cell_contract, syncCellSpec, Trace.specification, first, second]
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ k => simp [rate, readPins, shift, pulses]

end Simulink
end Casper.Blocks.GenericAdc
