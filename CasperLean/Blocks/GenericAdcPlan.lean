import CasperLean.Blocks.GenericAdcSource

/-!
Executable resolved-integer command planning for generic_adc.  A command list
records the source's requested ports and widths, including requests that a
vendor may reject.  It is not a substitute for MATLAB's stateful add_block,
set_param, automatic port renumbering, or cleanup implementation.
-/

namespace Casper.Blocks.GenericAdc.Plan

def flag (b : Bool) : Int := if b then 1 else 0

/-- MATLAB's `0 : n - 1` loop, restricted to integer n. -/
def integerRange (n : Int) : List Nat := List.range n.toNat

def syncDivisor (c : RawConfig) : Int := if c.interleaved then 2 else 1

def syncIterations (c : RawConfig) : Nat :=
  (c.outputs / syncDivisor c).toNat

/-- Twice the source naming index; half-integers are deliberately retained. -/
def gatewayIndexTwice (c : RawConfig) (channel lane : Nat) : Int :=
  if c.interleaved then
    2 * ((channel : Int) * c.outputs + (lane / 2 : Nat)) +
      c.outputs * (lane % 2 : Nat)
  else 2 * ((channel : Int) * c.outputs + (lane : Int))

structure DataLane where
  channel : Nat
  lane : Nat
  downsampleFactor : Int
  phase : Nat
  delay : Nat
  gatewayIndexTwice : Int
  width : Int
  lowerSliceWidth : Int
  binaryPoint : Int
  outputPort : Int
  deriving DecidableEq

def drawDataLane (c : RawConfig) (channel lane : Nat) : DataLane :=
  { channel := channel
    lane := lane
    downsampleFactor := c.outputs
    phase := lane
    delay := Source.laneDelay lane
    gatewayIndexTwice := gatewayIndexTwice c channel lane
    width := c.bits
    lowerSliceWidth := c.bits - 1
    binaryPoint := c.bits - 1
    outputPort := (channel : Int) * (c.outputs + flag c.overRange) + lane + 1 }

def dataLanes (c : RawConfig) : List DataLane :=
  (integerRange c.inputs).flatMap fun channel =>
    (integerRange c.outputs).map (drawDataLane c channel)

/-- The input, Gain and Bias nodes are requested even with no data lanes. -/
structure DataInput where
  channel : Nat
  inputPort : Int
  affineExponent : Int
  deriving DecidableEq

def dataInputs (c : RawConfig) : List DataInput :=
  (integerRange c.inputs).map fun channel =>
    ⟨channel, (channel : Int) + 1, c.bits⟩

structure OverRangeGroup where
  channel : Nat
  comparedLanes : List Nat
  logicalInputs : Int
  upperThresholdExponent : Int
  outputPort : Int
  deriving DecidableEq

def drawOverRangeGroup (c : RawConfig) (channel : Nat) : OverRangeGroup :=
  { channel := channel
    comparedLanes := integerRange c.outputs
    logicalInputs := 2 * c.outputs
    upperThresholdExponent := c.bits
    outputPort := (channel : Int) * (c.outputs + 1) + c.outputs + 1 }

/-- The group is drawn only on the last iteration of a nonempty data loop. -/
def overRangeGroups (c : RawConfig) : List OverRangeGroup :=
  if c.overRange ∧ 0 < c.outputs then
    (integerRange c.inputs).map (drawOverRangeGroup c)
  else []

structure SyncLane where
  lane : Nat
  downsampleFactor : Int
  phase : Nat
  delay : Nat
  outputPort : Int
  deriving DecidableEq

def drawSyncLane (c : RawConfig) (lane : Nat) : SyncLane :=
  { lane := lane
    downsampleFactor := c.outputs
    phase := lane * (if c.interleaved then 2 else 1)
    delay := Source.laneDelay lane
    outputPort := c.inputs * c.outputs + flag c.overRange * c.inputs + lane + 1 }

def syncLanes (c : RawConfig) : List SyncLane :=
  if c.sync then (List.range (syncIterations c)).map (drawSyncLane c) else []

def requestedSyncInput (c : RawConfig) : Option Int :=
  if c.sync then some (c.inputs + 1) else none

/-- Cleanup removes the isolated sync input when its loop has no lanes. -/
def retainedSyncInput (c : RawConfig) : Option Int :=
  if c.sync ∧ 0 < syncIterations c then some (c.inputs + 1) else none

structure DirectValid where
  inputPort : Int
  outputPortTwice : Int
  deriving DecidableEq

/-- Source port expression, multiplied by two without truncating O/2. -/
def validOutputPortTwice (c : RawConfig) : Int :=
  2 * (c.outputs * c.inputs + flag c.overRange * c.inputs + 1) +
    (if c.interleaved then c.outputs else 2 * c.outputs) * flag c.sync

def directValid (c : RawConfig) : Option DirectValid :=
  if c.dataValid then
    some ⟨c.inputs + flag c.sync + 1, validOutputPortTwice c⟩
  else none

structure CircuitPlan where
  dataInputs : List DataInput
  dataLanes : List DataLane
  overRangeGroups : List OverRangeGroup
  requestedSyncInput : Option Int
  retainedSyncInput : Option Int
  syncLanes : List SyncLane
  directValid : Option DirectValid
  deriving DecidableEq

def draw (c : RawConfig) : CircuitPlan :=
  ⟨dataInputs c, dataLanes c, overRangeGroups c, requestedSyncInput c,
    retainedSyncInput c, syncLanes c, directValid c⟩

/-- Independent source interface clauses; this predicate does not call draw. -/
def DataLaneSpec (c : RawConfig) (channel lane : Nat) (p : DataLane) : Prop :=
  p.channel = channel ∧ p.lane = lane ∧
  p.downsampleFactor = c.outputs ∧ p.phase = lane ∧
  p.delay = (if lane = 0 then 2 else 1) ∧
  p.gatewayIndexTwice =
    (if c.interleaved then
      2 * ((channel : Int) * c.outputs + (lane / 2 : Nat)) +
        c.outputs * (lane % 2 : Nat)
     else 2 * ((channel : Int) * c.outputs + lane)) ∧
  p.width = c.bits ∧ p.lowerSliceWidth = c.bits - 1 ∧
  p.binaryPoint = c.bits - 1 ∧
  p.outputPort = (channel : Int) * (c.outputs + (if c.overRange then 1 else 0)) + lane + 1

theorem draw_data_lane_spec (c : RawConfig) (channel lane : Nat) :
    DataLaneSpec c channel lane (drawDataLane c channel lane) := by
  simp [DataLaneSpec, drawDataLane, gatewayIndexTwice, Source.laneDelay, flag]

theorem integer_range_empty_iff (n : Int) : integerRange n = [] ↔ n ≤ 0 := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp [integerRange] at hlen
    omega
  · intro h
    have hz : n.toNat = 0 := by omega
    simp [integerRange, hz]

theorem integer_range_length (n : Int) : (integerRange n).length = n.toNat := by
  simp [integerRange]

theorem flatMap_length_constant {α β : Type} (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) (xs : List α) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h, ih, Nat.succ_mul, Nat.add_comm]

theorem data_lane_count (c : RawConfig) :
    (dataLanes c).length = c.inputs.toNat * c.outputs.toNat := by
  apply (flatMap_length_constant
    (fun channel => (integerRange c.outputs).map (drawDataLane c channel))
    c.outputs.toNat (by intro channel; simp [integerRange])
    (integerRange c.inputs)).trans
  simp [integerRange]

theorem generated_data_lane (c : RawConfig) (p : DataLane)
    (hp : p ∈ dataLanes c) :
    ∃ channel < c.inputs.toNat, ∃ lane < c.outputs.toNat,
      DataLaneSpec c channel lane p := by
  simp only [dataLanes, integerRange, List.mem_flatMap, List.mem_map,
    List.mem_range] at hp
  obtain ⟨channel, hc, lane, hl, heq⟩ := hp
  subst p
  exact ⟨channel, hc, lane, hl, draw_data_lane_spec c channel lane⟩

theorem every_data_lane_generated (c : RawConfig) (channel lane : Nat)
    (hc : channel < c.inputs.toNat) (hl : lane < c.outputs.toNat) :
    ∃ p ∈ dataLanes c, DataLaneSpec c channel lane p := by
  refine ⟨drawDataLane c channel lane, ?_, draw_data_lane_spec c channel lane⟩
  simp only [dataLanes, integerRange, List.mem_flatMap, List.mem_map,
    List.mem_range]
  exact ⟨channel, hc, lane, hl, rfl⟩

theorem generated_data_identity_unique (c : RawConfig)
    (d₁ s₁ d₂ s₂ : Nat)
    (h : drawDataLane c d₁ s₁ = drawDataLane c d₂ s₂) :
    d₁ = d₂ ∧ s₁ = s₂ := by
  exact ⟨congrArg DataLane.channel h, congrArg DataLane.lane h⟩

theorem data_input_count (c : RawConfig) :
    (dataInputs c).length = c.inputs.toNat := by
  simp [dataInputs, integerRange]

theorem over_range_count (c : RawConfig) :
    (overRangeGroups c).length =
      (if c.overRange ∧ 0 < c.outputs then c.inputs.toNat else 0) := by
  by_cases h : c.overRange = true ∧ 0 < c.outputs <;>
    simp [overRangeGroups, integerRange, h]

theorem sync_lane_count (c : RawConfig) :
    (syncLanes c).length =
      (if c.sync then (c.outputs / (if c.interleaved then 2 else 1)).toNat else 0) := by
  by_cases h : c.sync = true <;>
    simp [syncLanes, syncIterations, syncDivisor, h]

/-- Full integer-domain interface inventory; no positive-count premise. -/
theorem draw_interface_contract (c : RawConfig) :
    (draw c).dataInputs.length = c.inputs.toNat ∧
    (draw c).dataLanes.length = c.inputs.toNat * c.outputs.toNat ∧
    (draw c).overRangeGroups.length =
      (if c.overRange ∧ 0 < c.outputs then c.inputs.toNat else 0) ∧
    (draw c).syncLanes.length =
      (if c.sync then (c.outputs / (if c.interleaved then 2 else 1)).toNat else 0) ∧
    (draw c).requestedSyncInput = (if c.sync then some (c.inputs + 1) else none) ∧
    (draw c).directValid =
      (if c.dataValid then
        some ⟨c.inputs + (if c.sync then 1 else 0) + 1,
          2 * (c.outputs * c.inputs + (if c.overRange then 1 else 0) * c.inputs + 1) +
          (if c.interleaved then c.outputs else 2 * c.outputs) *
            (if c.sync then 1 else 0)⟩
       else none) ∧
    (∀ p ∈ (draw c).dataLanes,
      ∃ d < c.inputs.toNat, ∃ s < c.outputs.toNat, DataLaneSpec c d s p) ∧
    (∀ d < c.inputs.toNat, ∀ s < c.outputs.toNat,
      ∃ p ∈ (draw c).dataLanes, DataLaneSpec c d s p) := by
  refine ⟨data_input_count c, data_lane_count c, over_range_count c,
    sync_lane_count c, rfl, ?_, ?_, ?_⟩
  · rfl
  · exact generated_data_lane c
  · intro d hd s hs
    exact every_data_lane_generated c d s hd hs

def SyncLaneSpec (c : RawConfig) (lane : Nat) (p : SyncLane) : Prop :=
  p.lane = lane ∧ p.downsampleFactor = c.outputs ∧
  p.phase = lane * (if c.interleaved then 2 else 1) ∧
  p.delay = (if lane = 0 then 2 else 1) ∧
  p.outputPort = c.inputs * c.outputs +
    (if c.overRange then 1 else 0) * c.inputs + lane + 1

theorem draw_sync_lane_spec (c : RawConfig) (lane : Nat) :
    SyncLaneSpec c lane (drawSyncLane c lane) := by
  simp [SyncLaneSpec, drawSyncLane, Source.laneDelay, flag]

theorem generated_sync_lane (c : RawConfig) (p : SyncLane)
    (hp : p ∈ syncLanes c) :
    c.sync = true ∧ ∃ lane < syncIterations c, SyncLaneSpec c lane p := by
  by_cases hs : c.sync = true
  · have hp' : p ∈ (List.range (syncIterations c)).map (drawSyncLane c) := by
      simpa [syncLanes, hs] using hp
    obtain ⟨lane, hl, heq⟩ := List.mem_map.mp hp'
    subst p
    exact ⟨hs, lane, List.mem_range.mp hl, draw_sync_lane_spec c lane⟩
  · simp [syncLanes, hs] at hp

theorem every_sync_lane_generated (c : RawConfig) (lane : Nat)
    (hs : c.sync = true) (hl : lane < syncIterations c) :
    ∃ p ∈ syncLanes c, SyncLaneSpec c lane p := by
  refine ⟨drawSyncLane c lane, ?_, draw_sync_lane_spec c lane⟩
  have hm : drawSyncLane c lane ∈
      (List.range (syncIterations c)).map (drawSyncLane c) :=
    List.mem_map.mpr ⟨lane, List.mem_range.mpr hl, rfl⟩
  simpa [syncLanes, hs] using hm

def OverRangeSpec (c : RawConfig) (channel : Nat) (p : OverRangeGroup) : Prop :=
  p.channel = channel ∧ p.comparedLanes = List.range c.outputs.toNat ∧
  p.logicalInputs = 2 * c.outputs ∧ p.upperThresholdExponent = c.bits ∧
  p.outputPort = (channel : Int) * (c.outputs + 1) + c.outputs + 1

theorem draw_over_range_spec (c : RawConfig) (channel : Nat) :
    OverRangeSpec c channel (drawOverRangeGroup c channel) := by
  simp [OverRangeSpec, drawOverRangeGroup, integerRange]

theorem generated_over_range_group (c : RawConfig) (p : OverRangeGroup)
    (hp : p ∈ overRangeGroups c) :
    (c.overRange = true ∧ 0 < c.outputs) ∧
    ∃ channel < c.inputs.toNat, OverRangeSpec c channel p := by
  by_cases h : c.overRange ∧ 0 < c.outputs
  · have hp' : p ∈ (integerRange c.inputs).map (drawOverRangeGroup c) := by
      rw [overRangeGroups, if_pos h] at hp
      exact hp
    obtain ⟨channel, hc, heq⟩ := List.mem_map.mp hp'
    subst p
    exact ⟨h, channel, List.mem_range.mp hc, draw_over_range_spec c channel⟩
  · simp [overRangeGroups, h] at hp

theorem every_over_range_group_generated (c : RawConfig) (channel : Nat)
    (hr : c.overRange = true) (ho : 0 < c.outputs)
    (hc : channel < c.inputs.toNat) :
    ∃ p ∈ overRangeGroups c, OverRangeSpec c channel p := by
  refine ⟨drawOverRangeGroup c channel, ?_, draw_over_range_spec c channel⟩
  have hm : drawOverRangeGroup c channel ∈
      (List.range c.inputs.toNat).map (drawOverRangeGroup c) :=
    List.mem_map.mpr ⟨channel, List.mem_range.mpr hc, rfl⟩
  simpa [overRangeGroups, integerRange, hr, ho] using hm

theorem generated_input_port (c : RawConfig) (p : DataInput)
    (hp : p ∈ dataInputs c) :
    p.channel < c.inputs.toNat ∧ p.inputPort = (p.channel : Int) + 1 ∧
    p.affineExponent = c.bits := by
  simp only [dataInputs, integerRange, List.mem_map, List.mem_range] at hp
  obtain ⟨channel, hc, heq⟩ := hp
  subst p
  exact ⟨hc, rfl, rfl⟩

theorem isolated_sync_removed (c : RawConfig) (h : syncIterations c = 0) :
    retainedSyncInput c = none := by
  simp [retainedSyncInput, h]

theorem sync_matches_data_phase (c : RawConfig) (lane : Nat) :
    (drawSyncLane c lane).phase = lane * (if c.interleaved then 2 else 1) ∧
    (drawSyncLane c lane).delay =
      (drawDataLane c 0 (lane * (if c.interleaved then 2 else 1))).delay := by
  constructor
  · rfl
  · by_cases hz : lane = 0
    · subst lane
      simp [drawSyncLane, drawDataLane, Source.laneDelay]
    · have hm : lane * 2 ≠ 0 := by omega
      cases hi : c.interleaved <;>
        simp [drawSyncLane, drawDataLane, Source.laneDelay, hi, hz, hm]

theorem no_data_lanes_nonpositive_outputs (c : RawConfig) (h : c.outputs ≤ 0) :
    (draw c).dataLanes = [] ∧ (draw c).overRangeGroups = [] ∧
    (draw c).dataInputs.length = c.inputs.toNat := by
  have hz : c.outputs.toNat = 0 := by omega
  simp [draw, dataLanes, integerRange, hz, overRangeGroups,
    show ¬ 0 < c.outputs from by omega, dataInputs]

theorem no_data_lanes_nonpositive_inputs (c : RawConfig) (h : c.inputs ≤ 0) :
    (draw c).dataInputs = [] ∧ (draw c).dataLanes = [] ∧
    (draw c).overRangeGroups = [] := by
  have hz : c.inputs.toNat = 0 := by omega
  simp [draw, dataInputs, dataLanes, integerRange, hz, overRangeGroups]

theorem bit_width_partition (c : RawConfig) :
    c.bits ≤ 0 ∨ c.bits = 1 ∨ 2 ≤ c.bits := by
  omega

theorem one_bit_zero_lower_slice (c : RawConfig) (d s : Nat) (h : c.bits = 1) :
    (drawDataLane c d s).lowerSliceWidth = 0 := by
  simp [drawDataLane, h]

theorem default_plan_witness :
    (draw Source.maskDefaults).dataInputs.length = 1 ∧
    (draw Source.maskDefaults).dataLanes.length = 4 ∧
    (draw Source.maskDefaults).syncLanes.length = 4 ∧
    (draw Source.maskDefaults).overRangeGroups = [] ∧
    (draw Source.maskDefaults).directValid = none := by
  decide

def emptyConfiguration : RawConfig := ⟨0, 0, 8, false, false, false, false⟩

theorem successful_empty_plan_witness :
    (draw emptyConfiguration).dataInputs = [] ∧
    (draw emptyConfiguration).dataLanes = [] ∧
    (draw emptyConfiguration).syncLanes = [] ∧
    (draw emptyConfiguration).directValid = none := by
  decide

def oddInterleavedConfiguration : RawConfig := ⟨1, 3, 8, true, false, true, true⟩

/-- Invalid odd interleaving is rejected before any cached drawing can be retained. -/
theorem odd_interleave_rejected (ctx : Source.CacheContext) (maskTypeMatches : Bool) :
    Source.initializationDecision oddInterleavedConfiguration ctx maskTypeMatches =
      .invalidInterleaving := by
  apply Source.invalid_interleave_precedes_cache
  decide

/-- The actual initializer reaches adc_common only after these two guards. -/
def checkedDraw (c : RawConfig) : Option CircuitPlan :=
  if Source.interleaveAllowed c then
    if 0 < c.bits then some (draw c) else none
  else none

theorem checked_draw_iff (c : RawConfig) (p : CircuitPlan) :
    checkedDraw c = some p ↔ Source.Legal c ∧ p = draw c := by
  cases hi : Source.interleaveAllowed c <;> by_cases hb : 0 < c.bits <;>
    simp [checkedDraw, Source.Legal, hi, hb, eq_comm]

theorem legal_valid_port_integral (c : RawConfig) (legal : Source.Legal c) :
    ∃ port : Int, 2 * port = validOutputPortTwice c := by
  have hi := (Source.interleave_allowed_iff c).mp legal.1
  refine ⟨c.outputs * c.inputs + flag c.overRange * c.inputs + 1 +
    (c.outputs / syncDivisor c) * flag c.sync, ?_⟩
  cases hil : c.interleaved <;> cases hs : c.sync
  · simp [validOutputPortTwice, flag, syncDivisor, hil, hs]
  · simp [validOutputPortTwice, flag, syncDivisor, hil, hs]
    omega
  · simp [validOutputPortTwice, flag, syncDivisor, hil, hs]
  · have heven : c.outputs % 2 = 0 := by
      have h' := hi
      simp [hil] at h'
      exact h'.2
    have hdiv : 2 * (c.outputs / 2) = c.outputs := by omega
    simp [validOutputPortTwice, flag, syncDivisor, hil, hs]
    omega

theorem accepted_valid_port_integral (c : RawConfig) (p : CircuitPlan)
    (accepted : checkedDraw c = some p) :
    ∃ port : Int, 2 * port = validOutputPortTwice c :=
  legal_valid_port_integral c ((checked_draw_iff c p).mp accepted).1

theorem legal_gateway_index_integral (c : RawConfig) (channel lane : Nat)
    (legal : Source.Legal c) :
    ∃ index : Int, 2 * index = gatewayIndexTwice c channel lane := by
  have hi := (Source.interleave_allowed_iff c).mp legal.1
  cases hil : c.interleaved
  · exact ⟨(channel : Int) * c.outputs + lane, by simp [gatewayIndexTwice, hil]⟩
  · have heven : c.outputs % 2 = 0 := by
      have h' := hi
      simp [hil] at h'
      exact h'.2
    have hdiv : 2 * (c.outputs / 2) = c.outputs := by omega
    refine ⟨(channel : Int) * c.outputs + (lane / 2 : Nat) +
      (c.outputs / 2) * (lane % 2 : Nat), ?_⟩
    by_cases hp : lane % 2 = 0
    · simp [gatewayIndexTwice, hil, hp]
    · have hp' : lane % 2 = 1 := by omega
      simp [gatewayIndexTwice, hil, hp']
      omega

/- Mathematical indexing functions for accepted even interleave factors. -/
def evenInterleaveSlot (half lane : Nat) : Nat :=
  lane / 2 + half * (lane % 2)

def evenInterleaveInverse (half slot : Nat) : Nat :=
  if slot < half then 2 * slot else 2 * (slot - half) + 1

theorem even_interleave_slot_in_range (half lane : Nat) (hl : lane < 2 * half) :
    evenInterleaveSlot half lane < 2 * half := by
  by_cases hp : lane % 2 = 0
  · simp only [evenInterleaveSlot, hp, Nat.mul_zero, Nat.add_zero]
    omega
  · have hp' : lane % 2 = 1 := by omega
    simp only [evenInterleaveSlot, hp', Nat.mul_one]
    omega

theorem even_interleave_inverse_left (half lane : Nat) (hl : lane < 2 * half) :
    evenInterleaveInverse half (evenInterleaveSlot half lane) = lane := by
  by_cases hp : lane % 2 = 0
  · have hs : evenInterleaveSlot half lane = lane / 2 := by
      simp [evenInterleaveSlot, hp]
    have hq : lane / 2 < half := by omega
    rw [hs]
    unfold evenInterleaveInverse
    rw [if_pos hq]
    omega
  · have hp' : lane % 2 = 1 := by omega
    have hs : evenInterleaveSlot half lane = lane / 2 + half := by
      simp [evenInterleaveSlot, hp']
    have hq : ¬ lane / 2 + half < half := by omega
    rw [hs]
    unfold evenInterleaveInverse
    rw [if_neg hq]
    omega

theorem even_interleave_inverse_right (half slot : Nat) (hs : slot < 2 * half) :
    evenInterleaveInverse half slot < 2 * half ∧
    evenInterleaveSlot half (evenInterleaveInverse half slot) = slot := by
  by_cases h : slot < half
  · have hd : (2 * slot) / 2 = slot := by omega
    have hm : (2 * slot) % 2 = 0 := by omega
    simp only [evenInterleaveInverse, if_pos h]
    constructor
    · omega
    · simp [evenInterleaveSlot, hd, hm]
  · have hd : (2 * (slot - half) + 1) / 2 = slot - half := by omega
    have hm : (2 * (slot - half) + 1) % 2 = 1 := by omega
    simp only [evenInterleaveInverse, if_neg h]
    constructor
    · omega
    · simp only [evenInterleaveSlot, hd, hm, Nat.mul_one]
      omega

theorem even_interleave_no_duplicate (half left right : Nat)
    (hl : left < 2 * half) (hr : right < 2 * half)
    (he : evenInterleaveSlot half left = evenInterleaveSlot half right) :
    left = right := by
  have h := congrArg (evenInterleaveInverse half) he
  rw [even_interleave_inverse_left half left hl,
    even_interleave_inverse_left half right hr] at h
  exact h

theorem even_interleave_no_missing (half slot : Nat) (hs : slot < 2 * half) :
    ∃ lane < 2 * half, evenInterleaveSlot half lane = slot := by
  exact ⟨evenInterleaveInverse half slot, even_interleave_inverse_right half slot hs⟩

/-- The proved permutation is the actual initializer's data Gateway metadata. -/
theorem even_interleave_gateway_index (c : RawConfig) (half channel lane : Nat)
    (hi : c.interleaved = true) (ho : c.outputs = 2 * (half : Int)) :
    gatewayIndexTwice c channel lane =
      2 * ((channel : Int) * c.outputs + (evenInterleaveSlot half lane : Int)) := by
  by_cases hp : lane % 2 = 0
  · simp [gatewayIndexTwice, hi, ho, evenInterleaveSlot, hp]
  · have hp' : lane % 2 = 1 := by omega
    simp [gatewayIndexTwice, hi, ho, evenInterleaveSlot, hp']
    omega

/-- Equality of payloads or interleaved metadata never changes data port order. -/
theorem interleaving_preserves_data_port (c : RawConfig) (channel lane : Nat) :
    (drawDataLane { c with interleaved := true } channel lane).outputPort =
      (drawDataLane { c with interleaved := false } channel lane).outputPort := rfl

theorem all_switches_productive_witness (il r s v : Bool) :
    let c : RawConfig := ⟨1, 2, 8, il, r, s, v⟩
    (draw c).dataLanes.length = 2 ∧
    (draw c).dataInputs.length = 1 := by
  simp [draw, data_lane_count, data_input_count]

/-- Stage identity prevents equal payloads from concealing a disconnected wire. -/
inductive DataStage where
  | downsample | delay | gateway | signSlice | inverter | valueSlice | concat | reinterpret | output
  deriving DecidableEq

inductive SyncStage where
  | downsample | delay | gateway | output
  deriving DecidableEq

/-- All requested nodes of adc_common, including shared preprocessing and sidebands. -/
inductive GraphNode where
  | dataInput (channel : Nat) | gain (channel : Nat) | bias (channel : Nat)
  | dataLane (channel lane : Nat) (stage : DataStage)
  | lowerCompare (channel lane : Nat) | upperCompare (channel lane : Nat)
  | orReduce (channel : Nat) | orGateway (channel : Nat) | orOutput (channel : Nat)
  | syncInput | syncLane (lane : Nat) (stage : SyncStage)
  | validInput | validGateway | validOutput
  deriving DecidableEq

structure GraphWire where
  source : GraphNode
  destination : GraphNode
  destinationPort : Nat
  deriving DecidableEq

def dataInputNodes (d : Nat) : List GraphNode := [.dataInput d, .gain d, .bias d]
def dataInputWires (d : Nat) : List GraphWire :=
  [⟨.dataInput d, .gain d, 1⟩, ⟨.gain d, .bias d, 1⟩]

def dataLaneNodes (d s : Nat) : List GraphNode :=
  [.dataLane d s .downsample, .dataLane d s .delay, .dataLane d s .gateway,
   .dataLane d s .signSlice, .dataLane d s .inverter, .dataLane d s .valueSlice,
   .dataLane d s .concat, .dataLane d s .reinterpret, .dataLane d s .output]

def dataLaneWires (d s : Nat) : List GraphWire :=
  [⟨.bias d, .dataLane d s .downsample, 1⟩,
   ⟨.dataLane d s .downsample, .dataLane d s .delay, 1⟩,
   ⟨.dataLane d s .delay, .dataLane d s .gateway, 1⟩,
   ⟨.dataLane d s .gateway, .dataLane d s .signSlice, 1⟩,
   ⟨.dataLane d s .signSlice, .dataLane d s .inverter, 1⟩,
   ⟨.dataLane d s .gateway, .dataLane d s .valueSlice, 1⟩,
   ⟨.dataLane d s .inverter, .dataLane d s .concat, 1⟩,
   ⟨.dataLane d s .valueSlice, .dataLane d s .concat, 2⟩,
   ⟨.dataLane d s .concat, .dataLane d s .reinterpret, 1⟩,
   ⟨.dataLane d s .reinterpret, .dataLane d s .output, 1⟩]

def compareNodes (d s : Nat) : List GraphNode := [.lowerCompare d s, .upperCompare d s]
def compareWires (d s : Nat) : List GraphWire :=
  [⟨.dataLane d s .delay, .lowerCompare d s, 1⟩,
   ⟨.dataLane d s .delay, .upperCompare d s, 1⟩,
   ⟨.lowerCompare d s, .orReduce d, 2 * s + 1⟩,
   ⟨.upperCompare d s, .orReduce d, 2 * s + 2⟩]

def overRangeNodes (d : Nat) : List GraphNode := [.orReduce d, .orGateway d, .orOutput d]
def overRangeWires (d : Nat) : List GraphWire :=
  [⟨.orReduce d, .orGateway d, 1⟩, ⟨.orGateway d, .orOutput d, 1⟩]

def syncLaneNodes (s : Nat) : List GraphNode :=
  [.syncLane s .downsample, .syncLane s .delay, .syncLane s .gateway, .syncLane s .output]
def syncLaneWires (s : Nat) : List GraphWire :=
  [⟨.syncInput, .syncLane s .downsample, 1⟩,
   ⟨.syncLane s .downsample, .syncLane s .delay, 1⟩,
   ⟨.syncLane s .delay, .syncLane s .gateway, 1⟩,
   ⟨.syncLane s .gateway, .syncLane s .output, 1⟩]

/-- The source-shaped generator uses the existing command-plan inventories.
    The isolated requested syncInput is represented before clean_blocks. -/
def generatedNodes (c : RawConfig) : List GraphNode :=
  (dataInputs c).flatMap (fun p => dataInputNodes p.channel) ++
  (dataLanes c).flatMap (fun p => dataLaneNodes p.channel p.lane ++
    if c.overRange then compareNodes p.channel p.lane else []) ++
  (overRangeGroups c).flatMap (fun p => overRangeNodes p.channel) ++
  (if c.sync then [.syncInput] else []) ++
  (syncLanes c).flatMap (fun p => syncLaneNodes p.lane) ++
  (if c.dataValid then [.validInput, .validGateway, .validOutput] else [])

def generatedWires (c : RawConfig) : List GraphWire :=
  (dataInputs c).flatMap (fun p => dataInputWires p.channel) ++
  (dataLanes c).flatMap (fun p => dataLaneWires p.channel p.lane ++
    if c.overRange then compareWires p.channel p.lane else []) ++
  (overRangeGroups c).flatMap (fun p => overRangeWires p.channel) ++
  (syncLanes c).flatMap (fun p => syncLaneWires p.lane) ++
  (if c.dataValid then
    [⟨.validInput, .validGateway, 1⟩, ⟨.validGateway, .validOutput, 1⟩] else [])

/-- Independent node inventory: explicit source-loop bounds and node constructors.
    It does not call the generator, lane templates or the command planner. -/
def graphNodesSpec (c : RawConfig) : List GraphNode :=
  (List.range c.inputs.toNat).flatMap (fun d => [.dataInput d, .gain d, .bias d]) ++
  (List.range c.inputs.toNat).flatMap (fun d =>
    (List.range c.outputs.toNat).flatMap (fun s =>
      [.dataLane d s .downsample, .dataLane d s .delay, .dataLane d s .gateway,
       .dataLane d s .signSlice, .dataLane d s .inverter, .dataLane d s .valueSlice,
       .dataLane d s .concat, .dataLane d s .reinterpret, .dataLane d s .output] ++
      if c.overRange then [.lowerCompare d s, .upperCompare d s] else [])) ++
  (if c.overRange ∧ 0 < c.outputs then
    (List.range c.inputs.toNat).flatMap (fun d => [.orReduce d, .orGateway d, .orOutput d]) else []) ++
  (if c.sync then [.syncInput] else []) ++
  (if c.sync then
    (List.range (c.outputs / (if c.interleaved then 2 else 1)).toNat).flatMap (fun s =>
      [.syncLane s .downsample, .syncLane s .delay, .syncLane s .gateway, .syncLane s .output]) else []) ++
  (if c.dataValid then [.validInput, .validGateway, .validOutput] else [])

/-- Independent edge list includes every internal edge, concat input ordering,
    comparator-to-OR port, and public data/overrange/sync/valid output edge. -/
def graphWiresSpec (c : RawConfig) : List GraphWire :=
  (List.range c.inputs.toNat).flatMap (fun d =>
    [⟨.dataInput d, .gain d, 1⟩, ⟨.gain d, .bias d, 1⟩]) ++
  (List.range c.inputs.toNat).flatMap (fun d =>
    (List.range c.outputs.toNat).flatMap (fun s =>
      [⟨.bias d, .dataLane d s .downsample, 1⟩,
       ⟨.dataLane d s .downsample, .dataLane d s .delay, 1⟩,
       ⟨.dataLane d s .delay, .dataLane d s .gateway, 1⟩,
       ⟨.dataLane d s .gateway, .dataLane d s .signSlice, 1⟩,
       ⟨.dataLane d s .signSlice, .dataLane d s .inverter, 1⟩,
       ⟨.dataLane d s .gateway, .dataLane d s .valueSlice, 1⟩,
       ⟨.dataLane d s .inverter, .dataLane d s .concat, 1⟩,
       ⟨.dataLane d s .valueSlice, .dataLane d s .concat, 2⟩,
       ⟨.dataLane d s .concat, .dataLane d s .reinterpret, 1⟩,
       ⟨.dataLane d s .reinterpret, .dataLane d s .output, 1⟩] ++
      if c.overRange then
        [⟨.dataLane d s .delay, .lowerCompare d s, 1⟩,
         ⟨.dataLane d s .delay, .upperCompare d s, 1⟩,
         ⟨.lowerCompare d s, .orReduce d, 2 * s + 1⟩,
         ⟨.upperCompare d s, .orReduce d, 2 * s + 2⟩] else [])) ++
  (if c.overRange ∧ 0 < c.outputs then
    (List.range c.inputs.toNat).flatMap (fun d =>
      [⟨.orReduce d, .orGateway d, 1⟩, ⟨.orGateway d, .orOutput d, 1⟩]) else []) ++
  (if c.sync then
    (List.range (c.outputs / (if c.interleaved then 2 else 1)).toNat).flatMap (fun s =>
      [⟨.syncInput, .syncLane s .downsample, 1⟩,
       ⟨.syncLane s .downsample, .syncLane s .delay, 1⟩,
       ⟨.syncLane s .delay, .syncLane s .gateway, 1⟩,
       ⟨.syncLane s .gateway, .syncLane s .output, 1⟩]) else []) ++
  (if c.dataValid then
    [⟨.validInput, .validGateway, 1⟩, ⟨.validGateway, .validOutput, 1⟩] else [])

/-- Exact full graph equality, stronger than a vacuous per-edge property.
    Emptying either generated list or disconnecting any template edge breaks it. -/
theorem full_graph_contract (c : RawConfig) :
    generatedNodes c = graphNodesSpec c ∧ generatedWires c = graphWiresSpec c := by
  cases hr : c.overRange <;> cases hs : c.sync <;> by_cases ho : 0 < c.outputs <;>
    simp [generatedNodes, generatedWires, graphNodesSpec, graphWiresSpec,
      dataInputs, dataLanes, overRangeGroups, syncLanes, integerRange,
      drawDataLane, drawOverRangeGroup, drawSyncLane, syncIterations, syncDivisor,
      dataInputNodes, dataInputWires, dataLaneNodes, dataLaneWires, compareNodes,
      compareWires, overRangeNodes, overRangeWires, syncLaneNodes, syncLaneWires,
      List.flatMap_map, List.flatMap_assoc, hr, hs, ho]

/-- Explicit nonempty all-sideband control protects against disconnected generators. -/
theorem full_graph_nonempty_witness :
    let c : RawConfig := ⟨1, 2, 8, true, true, true, true⟩
    (generatedNodes c).length = 36 ∧ (generatedWires c).length = 38 := by
  decide

end Casper.Blocks.GenericAdc.Plan
