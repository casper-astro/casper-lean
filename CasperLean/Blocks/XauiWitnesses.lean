import CasperLean.Blocks.XauiContract

/-! Productive graph observations and discriminating source-boundary examples.
The word "productive" concerns evaluation and exported gateway observations;
the archived receive-valid constant does not deliver physical packets. -/
namespace CasperLean.Blocks.Xaui

def absentInputs : Inputs := fun _ => none

def constantInputs (sample : Sample) : Inputs := fun _ => some sample

def simultaneousControls (payload outOfBand : Sample) : Inputs
  | .rxGet => some (integerSample 1)
  | .rxReset => some (integerSample 1)
  | .txData => some payload
  | .txOutOfBand => some outOfBand
  | .txValid => some (integerSample 1)

def alternatingInputs (tick : Nat) : Inputs :=
  constantInputs (integerSample (if tick % 2 = 0 then 0 else 1))

def alternatingPresence (tick : Nat) : Inputs :=
  if tick % 2 = 0 then zeroInputs else absentInputs

/-- All seven public constants remain present when every input is absent.
Only the five unrelated exported input observations are absent. -/
theorem absent_input_witness (c : Config) (tick : Nat) :
    (∀ port, (runEvent c tick absentInputs).publicOutput port = some 0) ∧
    (∀ port, (runEvent c tick absentInputs).exportedInput port = none) := by
  refine ⟨public_outputs_zero c tick absentInputs, ?_⟩
  intro port
  rw [exported_input_formula]
  rfl

theorem zero_input_witness (c : Config) (tick : Nat) :
    EventContract c tick zeroInputs (runEvent c tick zeroInputs) ∧
    (∀ port, (runEvent c tick zeroInputs).exportedInput port = some 0) := by
  refine ⟨runEvent_contract c tick zeroInputs, ?_⟩
  intro port
  rw [exported_input_formula]
  simp [zeroInputs, zero_converts]

/-- This witness covers both demux choices, every port and electrical setting,
and both checkboxes. There is no assumed execution or child-correctness fact. -/
theorem every_configuration_has_witness (demux : Demux) (port : Fin 4)
    (openPhy showParam : Bool) (preEmph : Fin 4) (swing : Fin 5) :
    ∃ input : Inputs,
      (∀ p, ∃ sample, input p = some sample) ∧
      ∀ tick,
        EventContract ⟨demux, port, openPhy, showParam, preEmph, swing⟩ tick input
          (runEvent ⟨demux, port, openPhy, showParam, preEmph, swing⟩ tick input) ∧
        (∀ p, (runEvent ⟨demux, port, openPhy, showParam, preEmph, swing⟩
          tick input).exportedInput p = some 0) := by
  refine ⟨zeroInputs, ?_, ?_⟩
  · intro p
    exact ⟨integerSample 0, rfl⟩
  · intro tick
    exact zero_input_witness _ tick

/-- Asserting get, reset, and valid together preserves both transmit values.
This would fail for an invented reset priority or receive/valid gating rule. -/
theorem simultaneous_control_witness (c : Config) (tick : Nat)
    (payload outOfBand : Sample) :
    (∀ p, (runEvent c tick (simultaneousControls payload outOfBand)).publicOutput p =
      some 0) ∧
    (runEvent c tick (simultaneousControls payload outOfBand)).exportedInput .rxGet =
      some 1 ∧
    (runEvent c tick (simultaneousControls payload outOfBand)).exportedInput .rxReset =
      some 1 ∧
    (runEvent c tick (simultaneousControls payload outOfBand)).exportedInput .txValid =
      some 1 ∧
    (runEvent c tick (simultaneousControls payload outOfBand)).exportedInput .txData =
      some (convertSample (.unsigned (dataBits c)) payload) ∧
    (runEvent c tick (simultaneousControls payload outOfBand)).exportedInput .txOutOfBand =
      some (convertSample (.unsigned (outOfBandBits c)) outOfBand) := by
  refine ⟨public_outputs_zero c tick (simultaneousControls payload outOfBand),
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [exported_input_formula]; rfl

theorem fractional_floor_witness :
    truncateSample ⟨1, 1⟩ = 0 ∧ truncateSample ⟨-1, 1⟩ = -1 := by
  decide

/-- Boolean conversion follows the stored Truncate/Wrap at one bit, not a
nonzero test: positive one-half and integer two both give zero, while negative
one-half floors to -1 and wraps to one. -/
theorem boolean_truncate_wrap_witness :
    convertSample .boolean ⟨1, 1⟩ = 0 ∧
    convertSample .boolean (integerSample 2) = 0 ∧
    convertSample .boolean ⟨-1, 1⟩ = 1 := by
  decide

/-- Negative one-half floors to -1 and wraps to the maximum word, in both
legal width pairs and for every other mask parameter. -/
theorem negative_fraction_wrap_witness (c : Config) :
    convertSample (inputFormat c .txData) ⟨-1, 1⟩ = (2 : Int) ^ dataBits c - 1 ∧
    convertSample (inputFormat c .txOutOfBand) ⟨-1, 1⟩ =
      (2 : Int) ^ outOfBandBits c - 1 := by
  cases h : c.demux <;>
    simp only [inputFormat, dataBits, outOfBandBits, demuxValue, h] <;> decide

/-- The first unrepresentable positive integer wraps to zero, not saturation.
This is valid even for the arithmetic primitive's degenerate zero-bit width. -/
theorem full_modulus_wrap_witness (width : Nat) :
    convertSample (.unsigned width) (integerSample ((2 : Int) ^ width)) = 0 := by
  simp [convertSample, truncateSample, integerSample]

theorem fractional_export_witness (c : Config) (tick : Nat) :
    (runEvent c tick (constantInputs ⟨-1, 1⟩)).exportedInput .txData =
      some ((2 : Int) ^ dataBits c - 1) ∧
    (runEvent c tick (constantInputs ⟨-1, 1⟩)).exportedInput .txOutOfBand =
      some ((2 : Int) ^ outOfBandBits c - 1) ∧
    (runEvent c tick (constantInputs ⟨-1, 1⟩)).exportedInput .txValid = some 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exported_input_formula]
    exact congrArg some (negative_fraction_wrap_witness c).1
  · rw [exported_input_formula]
    exact congrArg some (negative_fraction_wrap_witness c).2
  · rw [exported_input_formula]
    rfl

theorem one_converts_at_every_input (c : Config) (port : InputPort) :
    convertSample (inputFormat c port) (integerSample 1) = 1 := by
  cases port <;> cases h : c.demux <;>
    simp only [inputFormat, dataBits, outOfBandBits, demuxValue, h] <;> decide

/-- A changing input reaches every exported gateway at that exact event.
The theorem is over every natural tick, not just an initial sample trace. -/
theorem alternating_current_event (c : Config) (tick : Nat) (port : InputPort) :
    (runStream c alternatingInputs tick).exportedInput port =
      some (if tick % 2 = 0 then 0 else 1) := by
  change (runEvent c tick (alternatingInputs tick)).exportedInput port = _
  rw [exported_input_formula]
  by_cases h : tick % 2 = 0
  · simp [alternatingInputs, constantInputs, h, zero_converts]
  · simp [alternatingInputs, constantInputs, h, one_converts_at_every_input]

theorem zero_latency_distinguishing_witness (c : Config) (port : InputPort) :
    (runStream c alternatingInputs 0).exportedInput port = some 0 ∧
    (runStream c alternatingInputs 1).exportedInput port = some 1 ∧
    (runStream c alternatingInputs 2).exportedInput port = some 0 := by
  simp [alternating_current_event]

theorem consecutive_events_distinguished (c : Config) (port : InputPort) :
    (runStream c alternatingInputs 1).exportedInput port ≠
      (runStream c alternatingInputs 0).exportedInput port := by
  simp [alternating_current_event]

/-- Missing inputs do not fill from a preceding value or stall another path. -/
theorem alternating_presence_witness (c : Config) (tick : Nat) (port : InputPort) :
    (runStream c alternatingPresence tick).exportedInput port =
      if tick % 2 = 0 then some 0 else none := by
  change (runEvent c tick (alternatingPresence tick)).exportedInput port = _
  rw [exported_input_formula]
  by_cases h : tick % 2 = 0
  · simp [alternatingPresence, zeroInputs, h, zero_converts]
  · simp [alternatingPresence, absentInputs, h]

end CasperLean.Blocks.Xaui
