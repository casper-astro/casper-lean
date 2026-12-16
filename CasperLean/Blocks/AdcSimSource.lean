import CasperLean.Blocks.OfDetectBusSource

/-!
Fixed source projection for xps_library/ADCs/adc_sim at 399af2db. Parameter
validation precedes cache reuse. Each raw downsample output feeds the overflow
child and its own quantizer; only quantizer outputs reach the public data ports.
-/
namespace Casper.Blocks.AdcSim

structure RawConfig where
  nStreams : Int
  bitWidth : Int
  deriving DecidableEq

namespace Source

def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def sourceCatalog : String := "xps_library/ADCs/adc_sim"
def sourceRef : String := "refs/heads/m2025a"
def sourceRefKind : String := "branch"
def sourceSid : String := "258:267"
def maskStreams : Nat := 8
def maskWidth : Int := 8
def detectorWidth (raw : RawConfig) : Int := raw.bitWidth
def detectorBit (index : Nat) : Nat := index
def drawingVersion : Nat := 3
def downsampleMode : String := "Force single rate"
def maskDefaults : RawConfig := ⟨maskStreams, maskWidth⟩
def initializerDefaults : List (String × Int) := []

def lanePhase (n lane : Nat) : Nat := (lane + 1) % n
def laneCount (raw : RawConfig) : Nat := raw.nStreams.toNat
def childParameters (raw : RawConfig) : CasperLean.OfDetectBus.Parameters :=
  ⟨raw.nStreams, raw.bitWidth⟩

structure Lane where
  index : Nat
  factor : Int
  phase : Nat
  sampleMode : String
  requestedOutputPort : Option Int
  deriving DecidableEq

def lane (raw : RawConfig) (index : Nat) : Lane :=
  ⟨index, raw.nStreams, lanePhase (laneCount raw) index, downsampleMode, none⟩

structure Plan where
  gainExponent : Int
  biasExponent : Int
  biasSaturateOnIntegerOverflow : Bool
  lanes : List Lane
  child : CasperLean.OfDetectBus.Plan
  requestedOverflowPort : Int
  quantizerWidth : Int
  deriving DecidableEq

def draw (raw : RawConfig) : Plan :=
  ⟨raw.bitWidth - 1, raw.bitWidth - 1, true,
   (List.range (laneCount raw)).map (lane raw),
   CasperLean.OfDetectBus.plan (childParameters raw), raw.nStreams + 1, raw.bitWidth⟩

inductive Node where
  | input | gain | bias | downsample (index : Nat)
  | quantizer (index : Nat) | data (index : Nat) | detector | overflow
  deriving DecidableEq

structure Edge where
  source : Node
  destination : Node
  destinationPort : Nat
  deriving DecidableEq

def laneWiring (index : Nat) : List Edge :=
  [⟨.bias, .downsample index, 1⟩,
   ⟨.downsample index, .detector, index + 1⟩,
   ⟨.downsample index, .quantizer index, 1⟩,
   ⟨.quantizer index, .data index, 1⟩]

def wiring (n : Nat) : List Edge :=
  [⟨.input, .gain, 1⟩, ⟨.gain, .bias, 1⟩] ++
    (List.range n).flatMap laneWiring ++ [⟨.detector, .overflow, 1⟩]

def nodeName : Node → String
  | .input => "sim_adc_data_in"
  | .gain => "adc_gain"
  | .bias => "adc_bias"
  | .downsample index => "sample" ++ toString index ++ "_ds"
  | .quantizer index => "sample" ++ toString index ++ "_quantize"
  | .data index => "s" ++ toString index
  | .detector => "overflow_detector"
  | .overflow => "of"

def namedWiring (n : Nat) : List (String × Nat × String × Nat) :=
  (wiring n).map (fun edge =>
    (nodeName edge.source, 1, nodeName edge.destination, edge.destinationPort))

/-- Complete generated node inventory, separate from the wire graph. -/
def nodes (n : Nat) : List Node :=
  [.input, .gain, .bias, .detector, .overflow] ++
    (List.range n).flatMap (fun i => [.downsample i, .quantizer i, .data i])

def validStreams (raw : RawConfig) : Prop := 2 ≤ raw.nStreams ∧ raw.nStreams % 2 = 0
instance validStreamsDecidable (raw : RawConfig) : Decidable (validStreams raw) := inferInstanceAs
  (Decidable (2 ≤ raw.nStreams ∧ raw.nStreams % 2 = 0))

inductive InitResult where
  | streamError | widthError | helperError | cached | maskError | rebuild (plan : Plan)
  deriving DecidableEq

/-- Raw integers are already resolved by get_var. Stream and width validation
precede the same_state helper result; a cache hit never bypasses validation. -/
def initializationDecision (raw : RawConfig) (helperFailed cacheHit maskMatches : Bool) : InitResult :=
  if ¬ validStreams raw then .streamError
  else if raw.bitWidth ≤ 0 then .widthError
  else if helperFailed then .helperError
  else if cacheHit then .cached
  else if maskMatches then .rebuild (draw raw)
  else .maskError

theorem initializer_priority (raw : RawConfig) (e c m : Bool) :
    initializationDecision raw e c m =
      if ¬ validStreams raw then .streamError
      else if raw.bitWidth ≤ 0 then .widthError
      else match e, c, m with
      | true, _, _ => .helperError
      | false, true, _ => .cached
      | false, false, false => .maskError
      | false, false, true => .rebuild (draw raw) := by
  cases e <;> cases c <;> cases m <;> simp [initializationDecision]

theorem default_configuration :
    maskDefaults = ⟨8, 8⟩ ∧ initializerDefaults = [] ∧
    detectorWidth maskDefaults = 8 ∧ detectorBit 3 = 3 ∧ drawingVersion = 3 ∧
    downsampleMode = "Force single rate" := by decide

theorem draw_interface (raw : RawConfig) :
    (draw raw).lanes.length = raw.nStreams.toNat ∧
    (draw raw).requestedOverflowPort = raw.nStreams + 1 ∧
    (draw raw).gainExponent = raw.bitWidth - 1 ∧
    (draw raw).biasExponent = raw.bitWidth - 1 ∧
    (draw raw).biasSaturateOnIntegerOverflow = true ∧
    (draw raw).child = CasperLean.OfDetectBus.plan (childParameters raw) := by
  simp [draw, laneCount]

theorem generated_lane (raw : RawConfig) (index : Nat) (bound : index < laneCount raw) :
    lane raw index ∈ (draw raw).lanes ∧
    (lane raw index).factor = raw.nStreams ∧
    (lane raw index).phase = (index + 1) % raw.nStreams.toNat ∧
    (lane raw index).sampleMode = "Force single rate" ∧
    (lane raw index).requestedOutputPort = none := by
  refine ⟨List.mem_map.mpr ⟨index, List.mem_range.mpr bound, rfl⟩, ?_⟩
  simp [lane, laneCount, lanePhase, downsampleMode]

/-- The parent forwards both mask parameters to the repaired child. -/
theorem detector_parameters_preserved (raw : RawConfig) :
    (childParameters raw).nStreams = raw.nStreams ∧
    (childParameters raw).bit_width = detectorWidth raw ∧
    (draw raw).quantizerWidth = raw.bitWidth := ⟨rfl, rfl, rfl⟩

/-- Exhaustive signed-integer validation partition. Noninteger/nonfinite and
nonscalar MATLAB values are rejected by the pinned source checks before this
resolved-integer model is entered. -/
theorem configuration_coverage (raw : RawConfig) (e c m : Bool) :
    (¬ validStreams raw ∧ initializationDecision raw e c m = .streamError) ∨
    (validStreams raw ∧ raw.bitWidth ≤ 0 ∧
      initializationDecision raw e c m = .widthError) ∨
    (validStreams raw ∧ 0 < raw.bitWidth) := by
  by_cases hs : validStreams raw
  · by_cases hw : raw.bitWidth ≤ 0
    · exact Or.inr (Or.inl ⟨hs, hw, by simp [initializationDecision, hs, hw]⟩)
    · exact Or.inr (Or.inr ⟨hs, by omega⟩)
  · exact Or.inl ⟨hs, by simp [initializationDecision, hs]⟩

theorem nonpositive_lanes (raw : RawConfig) (h : raw.nStreams ≤ 0) :
    (draw raw).lanes = [] := by
  have hz : laneCount raw = 0 := by unfold laneCount; omega
  simp [draw, hz]

theorem invalid_streams_rejected (raw : RawConfig) (invalid : ¬ validStreams raw)
    (e c m : Bool) : initializationDecision raw e c m = .streamError := by
  simp [initializationDecision, invalid]

theorem odd_streams_rejected (raw : RawConfig)
    (odd : raw.nStreams % 2 = 1) (e c m : Bool) :
    initializationDecision raw e c m = .streamError := by
  have invalid : ¬ validStreams raw := by unfold validStreams; omega
  simp [initializationDecision, invalid]

theorem invalid_width_rejected (raw : RawConfig) (valid : validStreams raw)
    (width : raw.bitWidth ≤ 0) (e c m : Bool) :
    initializationDecision raw e c m = .widthError := by
  simp [initializationDecision, valid, width]

theorem resolved_shape (pairs : Nat) (positive : 0 < pairs) (width : Int)
    (widthPositive : 0 < width) :
    laneCount ⟨2 * (pairs : Int), width⟩ = 2 * pairs ∧
    CasperLean.OfDetectBus.configurationClass
      (childParameters ⟨2 * (pairs : Int), width⟩) = .ready pairs := by
  constructor
  · change (2 * (pairs : Int)).toNat = 2 * pairs
    omega
  · exact CasperLean.OfDetectBus.ready_configuration pairs positive width widthPositive

theorem phase_bound (n index : Nat) (positive : 0 < n) : lanePhase n index < n :=
  Nat.mod_lt _ positive

theorem phase_formula (n index : Nat) (bound : index < n) :
    lanePhase n index = if index + 1 = n then 0 else index + 1 := by
  by_cases h : index + 1 = n
  · simp [lanePhase, h]
  · have hl : index + 1 < n := by omega
    simp [lanePhase, h, Nat.mod_eq_of_lt hl]

theorem phase_injective (n a b : Nat) (ha : a < n) (hb : b < n)
    (same : lanePhase n a = lanePhase n b) : a = b := by
  rw [phase_formula n a ha, phase_formula n b hb] at same
  split at same <;> split at same <;> omega

def laneForPhase (n phase : Nat) : Nat := if phase = 0 then n - 1 else phase - 1

theorem phase_surjective (n phase : Nat) (positive : 0 < n) (bound : phase < n) :
    laneForPhase n phase < n ∧ lanePhase n (laneForPhase n phase) = phase := by
  by_cases hz : phase = 0
  · subst phase
    have h : n - 1 + 1 = n := by omega
    simp [laneForPhase, lanePhase, h]
    omega
  · have h : phase - 1 + 1 = phase := by omega
    simp [laneForPhase, hz, lanePhase, h, Nat.mod_eq_of_lt bound]
    omega

theorem phase_partition (n phase : Nat) (positive : 0 < n) (bound : phase < n) :
    ∃ lane, lane < n ∧ lanePhase n lane = phase ∧
      ∀ other, other < n → lanePhase n other = phase → other = lane := by
  obtain ⟨hl, hp⟩ := phase_surjective n phase positive bound
  exact ⟨laneForPhase n phase, hl, hp, fun other ho he =>
    phase_injective n other _ ho hl (he.trans hp.symm)⟩

theorem default_phases :
    (List.range 8).map (lanePhase 8) = [1, 2, 3, 4, 5, 6, 7, 0] := by decide

theorem branch_wiring (n index : Nat) (bound : index < n) :
    (⟨.bias, .downsample index, 1⟩ : Edge) ∈ wiring n ∧
    (⟨.quantizer index, .data index, 1⟩ : Edge) ∈ wiring n ∧
    (⟨.downsample index, .detector, index + 1⟩ : Edge) ∈ wiring n := by
  have member : laneWiring index ⊆ (List.range n).flatMap laneWiring := by
    intro e he
    exact List.mem_flatMap.mpr ⟨index, List.mem_range.mpr bound, he⟩
  constructor
  · simp only [wiring, List.mem_append]
    exact Or.inl (Or.inr (member (by simp [laneWiring])))
  constructor
  · simp only [wiring, List.mem_append]
    exact Or.inl (Or.inr (member (by simp [laneWiring])))
  · simp only [wiring, List.mem_append]
    exact Or.inl (Or.inr (member (by simp [laneWiring])))

/-- The raw detector branch precedes clipping; each public data branch must
pass through its own quantizer. These are membership theorems about generated
wires, so disconnecting either branch invalidates the Lean proof. -/
theorem quantizer_wiring (n index : Nat) (bound : index < n) :
    (⟨.downsample index, .quantizer index, 1⟩ : Edge) ∈ wiring n ∧
    (⟨.quantizer index, .data index, 1⟩ : Edge) ∈ wiring n ∧
    (⟨.downsample index, .detector, index + 1⟩ : Edge) ∈ wiring n := by
  have member : laneWiring index ⊆ (List.range n).flatMap laneWiring := by
    intro e he
    exact List.mem_flatMap.mpr ⟨index, List.mem_range.mpr bound, he⟩
  constructor
  · simp only [wiring, List.mem_append]
    exact Or.inl (Or.inr (member (by simp [laneWiring])))
  exact (branch_wiring n index bound).2

theorem fixed_wiring (n : Nat) :
    (⟨.input, .gain, 1⟩ : Edge) ∈ wiring n ∧
    (⟨.gain, .bias, 1⟩ : Edge) ∈ wiring n ∧
    (⟨.detector, .overflow, 1⟩ : Edge) ∈ wiring n := by
  simp [wiring]

theorem generated_nodes (n index : Nat) (bound : index < n) :
    Node.input ∈ nodes n ∧ Node.gain ∈ nodes n ∧ Node.bias ∈ nodes n ∧
    Node.detector ∈ nodes n ∧ Node.overflow ∈ nodes n ∧
    Node.downsample index ∈ nodes n ∧ Node.quantizer index ∈ nodes n ∧
    Node.data index ∈ nodes n := by
  have hi : index ∈ List.range n := List.mem_range.mpr bound
  simp [nodes, List.mem_flatMap, bound]

theorem generated_node_count (n : Nat) : (nodes n).length = 5 + 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [nodes, List.range_succ, List.flatMap_append] at ih ⊢
      omega

theorem generated_wire_count (n : Nat) : (wiring n).length = 3 + 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [wiring, laneWiring, List.range_succ, List.flatMap_append] at ih ⊢
      omega

/-- A parent cache hit returns before any child invocation. On a redraw the
private child's cache observation is independent of the parent's observation;
its initializer has its own drawing version and validation. -/
def coupledDecisions (raw : RawConfig) (parentCache childCache : Bool) :
    InitResult × Option CasperLean.OfDetectBus.InitializerResult :=
  let parent := initializationDecision raw false parentCache true
  (parent, match parent with
   | .rebuild _ => some (CasperLean.OfDetectBus.initializePlan (childParameters raw) false childCache true)
   | _ => none)

theorem parent_cache_skips_child (raw : RawConfig) (valid : validStreams raw)
    (width : 0 < raw.bitWidth) (childCache : Bool) :
    coupledDecisions raw true childCache = (.cached, none) := by
  simp [coupledDecisions, initializationDecision, valid, show ¬ raw.bitWidth ≤ 0 by omega]

theorem independent_child_cache (raw : RawConfig) (valid : validStreams raw)
    (width : 0 < raw.bitWidth) (childCache : Bool) :
    (coupledDecisions raw false childCache).2 =
      some (CasperLean.OfDetectBus.initializePlan (childParameters raw) false childCache true) := by
  simp [coupledDecisions, initializationDecision, valid, show ¬ raw.bitWidth ≤ 0 by omega]

end Source
end Casper.Blocks.AdcSim
