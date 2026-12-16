import CasperLean.Blocks.XauiGraph

/-! Independent public formula, exact source graph refinement, and histories.
The contract deliberately makes no physical XAUI delivery claim: the stored
rx_valid signal is permanently false. -/
namespace CasperLean.Blocks.Xaui

/-- Public formula independently lists all input cases and the two literal
width pairs. It calls neither the graph nor its primitive implementation. -/
def expectedExport (c : Config) (input : Inputs) (port : InputPort) : Option Int :=
  (input port).map fun sample =>
    match port with
    | .txData =>
        (sample.numerator / (sample.denominatorMinusOne + 1 : Nat)) %
          ((2 : Int) ^ (if c.demux = .one then 64 else 32))
    | .txOutOfBand =>
        (sample.numerator / (sample.denominatorMinusOne + 1 : Nat)) %
          ((2 : Int) ^ (if c.demux = .one then 8 else 4))
    | .rxGet => (sample.numerator / (sample.denominatorMinusOne + 1 : Nat)) % 2
    | .rxReset => (sample.numerator / (sample.denominatorMinusOne + 1 : Nat)) % 2
    | .txValid => (sample.numerator / (sample.denominatorMinusOne + 1 : Nat)) % 2

/-- Every public output and exported input is specified, with the observation
event explicit. No state, correctness hypothesis, or implementation equality
is assumed. All six mask parameters remain universally quantified in Config. -/
def EventContract (c : Config) (tick : Nat) (input : Inputs) (result : Observation) : Prop :=
  result.tick = tick ∧
  (∀ port, result.publicOutput port = some 0) ∧
  (∀ port, result.exportedInput port = expectedExport c input port)

theorem public_outputs_zero (c : Config) (tick : Nat) (input : Inputs) (port : OutputPort) :
    (runEvent c tick input).publicOutput port = some 0 := by
  simp only [runEvent]
  rw [(all_nodes_evaluate c input).2.2.2.2.2.2 port]
  rfl

theorem exported_input_formula (c : Config) (tick : Nat) (input : Inputs) (port : InputPort) :
    (runEvent c tick input).exportedInput port =
      (input port).map (convertSample (inputFormat c port)) := by
  simp only [runEvent]
  rw [(all_nodes_evaluate c input).2.2.1 port]
  cases input port <;> rfl

theorem conversion_refines_formula (c : Config) (input : Inputs) (port : InputPort) :
    (input port).map (convertSample (inputFormat c port)) = expectedExport c input port := by
  cases port <;> cases hd : c.demux <;>
    simp only [expectedExport, inputFormat, dataBits, outOfBandBits, demuxValue, hd] <;>
    congr 1

/-- Principal model contract for every legal popup configuration, every
observation tick, and all present or missing finite rational input samples. -/
theorem runEvent_contract (c : Config) (tick : Nat) (input : Inputs) :
    EventContract c tick input (runEvent c tick input) := by
  refine ⟨rfl, public_outputs_zero c tick input, ?_⟩
  intro port
  rw [exported_input_formula, conversion_refines_formula]

theorem all_public_ports (c : Config) (tick : Nat) (input : Inputs) :
    (runEvent c tick input).publicOutput .rxData = some 0 ∧
    (runEvent c tick input).publicOutput .rxOutOfBand = some 0 ∧
    (runEvent c tick input).publicOutput .rxEmpty = some 0 ∧
    (runEvent c tick input).publicOutput .rxValid = some 0 ∧
    (runEvent c tick input).publicOutput .rxLinkdown = some 0 ∧
    (runEvent c tick input).publicOutput .txFull = some 0 ∧
    (runEvent c tick input).publicOutput .rxAlmostFull = some 0 := by
  simp [public_outputs_zero]

theorem stateless_step (c : Config) (state : State) (tick : Nat) (input : Inputs) :
    (step c state tick input).1 = state ∧
    EventContract c tick input (step c state tick input).2 := by
  exact ⟨rfl, runEvent_contract c tick input⟩

theorem initial_state_unique (state : State) : state = initialState := by
  cases state; rfl

/-- The receive/control side never gates or modifies a different transmit
gateway. This quantifies arbitrary simultaneous controls through `Inputs`. -/
theorem input_path_locality (c : Config) (tick : Nat) (left right : Inputs) (port : InputPort)
    (same : left port = right port) :
    (runEvent c tick left).exportedInput port = (runEvent c tick right).exportedInput port := by
  simp only [exported_input_formula, same]

theorem public_input_independence (c : Config) (tick : Nat) (left right : Inputs) :
    (runEvent c tick left).publicOutput = (runEvent c tick right).publicOutput := by
  funext port
  simp [public_outputs_zero]

theorem metadata_independence (left right : Config) (same : left.demux = right.demux)
    (tick : Nat) (input : Inputs) :
    (runEvent left tick input).publicOutput = (runEvent right tick input).publicOutput ∧
    (runEvent left tick input).exportedInput = (runEvent right tick input).exportedInput := by
  constructor
  · funext port; simp [public_outputs_zero]
  · funext port
    rw [exported_input_formula, exported_input_formula]
    cases port <;> simp [inputFormat, dataBits, outOfBandBits, same]

theorem current_event_locality (c : Config) (left right : Nat → Inputs) (tick : Nat)
    (same : left tick = right tick) : runStream c left tick = runStream c right tick := by
  simp [runStream, step, same]

/-- Arbitrary histories and unbounded operation: every natural time has an
observation, immediately, including time zero and all stalled/control traces. -/
theorem runStream_contract (c : Config) (input : Nat → Inputs) (tick : Nat) :
    EventContract c tick (input tick) (runStream c input tick) :=
  runEvent_contract c tick (input tick)

theorem observation_origin (c : Config) (input : Nat → Inputs) (tick : Nat) :
    (runStream c input tick).tick = tick := rfl

theorem no_observation_duplication (c : Config) (input : Nat → Inputs) (left right : Nat)
    (same : runStream c input left = runStream c input right) : left = right := by
  exact congrArg Observation.tick same

theorem observation_order (c : Config) (input : Nat → Inputs) (left right : Nat) :
    (runStream c input left).tick < (runStream c input right).tick ↔ left < right := Iff.rfl

theorem prefix_length (c : Config) (input : Nat → Inputs) (count : Nat) :
    (runPrefix c input count).length = count := by simp [runPrefix]

theorem prefix_event_identity (c : Config) (input : Nat → Inputs) (count : Nat) :
    (runPrefix c input count).map Observation.tick = List.range count := by
  have h : Observation.tick ∘ runStream c input = id := funext (observation_origin c input)
  simp [runPrefix, List.map_map, h]

theorem prefix_consistency (c : Config) (input : Nat → Inputs) (small large : Nat)
    (h : small ≤ large) :
    (runPrefix c input large).take small = runPrefix c input small := by
  simp only [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem prefix_contract (c : Config) (input : Nat → Inputs) (count : Nat) :
    ∀ result ∈ runPrefix c input count,
      result.tick < count ∧ EventContract c result.tick (input result.tick) result := by
  intro result member
  obtain ⟨tick, tickMem, rfl⟩ := List.mem_map.mp member
  exact ⟨List.mem_range.mp tickMem, runStream_contract c input tick⟩

/-- A present input is always exported at the same event, for every parameter
class. No fairness premise is required for the stateless simulation wrapper. -/
theorem immediate_export (c : Config) (input : Nat → Inputs) (tick : Nat) (port : InputPort)
    (sample : Sample) (present : input tick port = some sample) :
    (runStream c input tick).exportedInput port =
      some (convertSample (inputFormat c port) sample) := by
  change (runEvent c tick (input tick)).exportedInput port = _
  rw [exported_input_formula, present]
  rfl

theorem missing_input_exact (c : Config) (tick : Nat) (input : Inputs) (port : InputPort) :
    (runEvent c tick input).exportedInput port = none ↔ input port = none := by
  rw [exported_input_formula]
  cases input port <;> simp

theorem unsigned_range (width : Nat) (sample : Sample) (positive : 0 < (2 : Int) ^ width) :
    0 ≤ convertSample (.unsigned width) sample ∧
    convertSample (.unsigned width) sample < (2 : Int) ^ width := by
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ positive⟩

theorem exported_word_range (c : Config) (tick : Nat) (input : Inputs) (port : InputPort)
    (word : Int) (present : (runEvent c tick input).exportedInput port = some word) :
    0 ≤ word ∧ word < (2 : Int) ^ effectiveBits (inputFormat c port) := by
  rw [exported_input_formula] at present
  cases h : input port with
  | none => simp [h] at present
  | some sample =>
    simp only [h, Option.map_some, Option.some.injEq] at present
    subst word
    cases port <;> cases hd : c.demux <;>
      simp only [inputFormat, effectiveBits, dataBits, outOfBandBits, hd, demuxValue]
    all_goals first
      | exact unsigned_range _ sample (by decide)
      | exact boolean_range sample
      | (simp only [convertSample]; constructor <;> omega)

/-- The source has no producing receive trace, even under unlimited service.
This preserves a source limitation rather than inventing a FIFO environment. -/
theorem no_receive_delivery (c : Config) (input : Nat → Inputs) (tick : Nat) :
    (runStream c input tick).publicOutput .rxValid ≠ some 1 := by
  change (runEvent c tick (input tick)).publicOutput .rxValid ≠ some 1
  simp [public_outputs_zero]

end CasperLean.Blocks.Xaui
