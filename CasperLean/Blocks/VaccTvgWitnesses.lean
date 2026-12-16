import CasperLean.Blocks.VaccTvgProofs

/-! Productive histories for every resolved length/format, plus traces that
distinguish the pinned vector-comparison phase and reset-created pulse edges.
The examples use the independent public specification through `full_contract`.
No desired output is an environmental hypothesis.
-/
namespace Casper.VaccTvg
open Specification

def witnessRegisters : Registers :=
  ⟨1, 2, 1, 3, 0, 1⟩

def modeInput (control : Nat) (_t : Nat) : Input :=
  ⟨control, false, 0, true, witnessRegisters⟩

def bypassInput : Nat → Input := modeInput 0
def processorInput : Nat → Input := modeInput 2
def counterInput : Nat → Input := modeInput 16
def vectorInput : Nat → Input := modeInput 8
def generatorInput : Nat → Input := modeInput 5

@[simp] theorem control_two_bit1 : (2 : Nat).testBit 1 = true := by decide
@[simp] theorem control_two_bit2 : (2 : Nat).testBit 2 = false := by decide
@[simp] theorem control_two_bit3 : (2 : Nat).testBit 3 = false := by decide
@[simp] theorem control_two_bit4 : (2 : Nat).testBit 4 = false := by decide
@[simp] theorem control_eight_bit2 : (8 : Nat).testBit 2 = false := by decide
@[simp] theorem control_eight_bit3 : (8 : Nat).testBit 3 = true := by decide
@[simp] theorem control_sixteen_bit2 : (16 : Nat).testBit 2 = false := by decide
@[simp] theorem control_sixteen_bit3 : (16 : Nat).testBit 3 = false := by decide
@[simp] theorem control_sixteen_bit4 : (16 : Nat).testBit 4 = true := by decide

@[simp] theorem counter_input_bit3 (t : Nat) : bit (counterInput t) 3 = false := by
  simp [bit, counterInput, modeInput]
@[simp] theorem counter_input_bit4 (t : Nat) : bit (counterInput t) 4 = true := by
  simp [bit, counterInput, modeInput]
@[simp] theorem vector_input_bit3 (t : Nat) : bit (vectorInput t) 3 = true := by
  simp [bit, vectorInput, modeInput]

theorem mode_selectedSync (control : Nat) (h : control.testBit 2 = false) :
    selectedSync (modeInput control) = (fun _ => false) := by
  funext t
  simp [selectedSync, modeInput, bit, h]

theorem mode_selectedValid (control : Nat) (h : control.testBit 2 = false) :
    selectedValid (modeInput control) = (fun _ => true) := by
  funext t
  simp [selectedValid, modeInput, bit, h]

@[simp] theorem counter_selected_valid (t : Nat) : selectedValid counterInput t = true := by
  simp [selectedValid, counterInput, modeInput, bit]

@[simp] theorem vector_selected_valid (t : Nat) : selectedValid vectorInput t = true := by
  simp [selectedValid, vectorInput, modeInput, bit]

theorem witness_input_legal (f : DataFormat) (control t : Nat) :
    codeFits f (modeInput control t).dataCode := zero_codeFits f

theorem witness_delivery (cfg : Config) (input : Nat → Input) (t : Nat)
    (h : selectedValid input t = true) :
    (output cfg input (t + 6)).valid = true ∧
    (output cfg input (t + 6)).event = some t := by
  simp only [full_contract]
  simpa [Specification.result, lag6, lag4, lag2] using
    (show selectedValid input t = true ∧ (some t : Option Nat) = some t from ⟨h, rfl⟩)

/-- Every legal length and fixed-point format admits an unbounded valid
    bypass stream with exact payload and distinct event identity. -/
theorem productive_witness (cfg : Config) :
    (∀ t, codeFits cfg.format (bypassInput t).dataCode) ∧
    (∀ t, (output cfg bypassInput (t + 6)).valid = true ∧
      (output cfg bypassInput (t + 6)).event = some t ∧
      (output cfg bypassInput (t + 6)).data = ⟨0, .external t⟩) := by
  constructor
  · intro t
    exact zero_codeFits cfg.format
  · intro t
    simp [full_contract, Specification.result, bypassInput, modeInput, bit,
      selectedValid, selectedData, counterData, lag6, lag4, lag2,
      embedInput, Int.zero_mul]

theorem processor_witness (cfg : Config) (t : Nat) :
    (output cfg processorInput (t + 6)).valid = true ∧
    (output cfg processorInput (t + 6)).event = some t ∧
    (output cfg processorInput (t + 6)).data =
      ⟨embedWord cfg.format (1 : Word), .processor t⟩ := by
  simp [full_contract, Specification.result, processorInput, modeInput,
    witnessRegisters, bit, selectedValid, selectedData, counterData,
    lag6, lag4, lag2]

theorem always_valid_events_lag2 (t : Nat) :
    eventsSinceSync (lag2 false (fun _ => false))
      (lag2 false (fun _ => true)) (t + 2) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change eventsSinceSync (lag2 false (fun _ => false))
      (lag2 false (fun _ => true)) ((t + 2) + 1) = t + 1
    rw [eventsSinceSync]
    change eventsSinceSync (lag2 false (fun _ => false))
      (lag2 false (fun _ => true)) (t + 2) + 1 = t + 1
    rw [ih]

theorem always_valid_events_lag4 (t : Nat) :
    eventsSinceSync (lag4 false (fun _ => false))
      (lag4 false (fun _ => true)) (t + 4) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change eventsSinceSync (lag4 false (fun _ => false))
      (lag4 false (fun _ => true)) ((t + 4) + 1) = t + 1
    rw [eventsSinceSync]
    change eventsSinceSync (lag4 false (fun _ => false))
      (lag4 false (fun _ => true)) (t + 4) + 1 = t + 1
    rw [ih]

theorem counter_witness_position (cfg : Config) (t : Nat) :
    counterPosition cfg counterInput (t + 2) = t % cfg.length := by
  unfold counterPosition counterInput
  rw [mode_selectedSync 16 (by decide), mode_selectedValid 16 (by decide),
    always_valid_events_lag2]

/-- Counter replacement remains productive for all lengths, including one;
    ordering is carried by the event clock even when the counter repeats. -/
theorem counter_witness (cfg : Config) (t : Nat) :
    (output cfg counterInput (t + 6)).valid = true ∧
    (output cfg counterInput (t + 6)).event = some t ∧
    (output cfg counterInput (t + 6)).data =
      ⟨((t % cfg.length : Nat) : Int) * pow2 (wordShift cfg.format),
        .counter (t + 2) (t % cfg.length)⟩ := by
  simp [full_contract, Specification.result, counterData, lag6, lag4, lag2,
    counter_witness_position]

theorem vector_witness_position (cfg : Config) (t : Nat) :
    vectorPosition cfg vectorInput (t + 4) = t % cfg.length := by
  unfold vectorPosition vectorInput
  rw [mode_selectedSync 8 (by decide), mode_selectedValid 8 (by decide),
    always_valid_events_lag4]

theorem vector_witness_comparison (cfg : Config) :
    compared cfg vectorInput (cfg.length + 5) = true := by
  change (vectorPosition cfg vectorInput (cfg.length + 4) == 0) = true
  rw [vector_witness_position]
  simp

theorem vector_witness_data (cfg : Config) :
    (output cfg vectorInput (cfg.length + 5)).data =
      ⟨embedWord cfg.format (1 : Word), .vector (cfg.length + 3)⟩ := by
  rw [full_contract]
  simp only [Specification.result, vector_input_bit3, Bool.true_and,
    vector_witness_comparison, Bool.true_eq, ite_true]
  rfl

/-- A genuine inserted value is delivered for every positive length. -/
theorem vector_witness (cfg : Config) :
    (output cfg vectorInput (cfg.length + 5)).valid = true ∧
    (output cfg vectorInput (cfg.length + 5)).event = some (cfg.length - 1) ∧
    (output cfg vectorInput (cfg.length + 5)).data =
      ⟨embedWord cfg.format (1 : Word), .vector (cfg.length + 3)⟩ := by
  have hd := witness_delivery cfg vectorInput (cfg.length - 1) (by simp)
  have ht : cfg.length - 1 + 6 = cfg.length + 5 := by have := cfg.positive; omega
  rw [ht] at hd
  exact ⟨hd.1, hd.2, vector_witness_data cfg⟩

/-- This pulse comes from returning an odd pulse counter to zero at a group
    boundary. It is not another normal increment within the group. -/
theorem source_reset_parity_pulse :
    (counts generatorInput 4).group = 3 ∧
    (counts generatorInput 4).pulse = 1 ∧
    (counts generatorInput 5).pulse = 0 ∧
    (counts generatorInput 5).previousParity = true ∧
    selectedValid generatorInput 3 = true ∧
    selectedValid generatorInput 5 = true := by decide

theorem generated_witness (cfg : Config) :
    (output cfg generatorInput 9).valid = true ∧
    (output cfg generatorInput 9).event = some 3 ∧
    (output cfg generatorInput 11).valid = true ∧
    (output cfg generatorInput 11).event = some 5 := by
  have h3 := witness_delivery cfg generatorInput 3 (by decide)
  have h5 := witness_delivery cfg generatorInput 5 (by decide)
  exact ⟨h3.1, h3.2, h5.1, h5.2⟩

theorem mode_runSignal (control : Nat) (h : control.testBit 0 = true) :
    runSignal (modeInput control) = runSignal generatorInput := by
  funext t
  cases t <;> simp [runSignal, lag1, modeInput, generatorInput, bit, h]

theorem mode_counts (control : Nat) (h : control.testBit 0 = true) (t : Nat) :
    counts (modeInput control) t = counts generatorInput t := by
  have hr := mode_runSignal control h
  have hq : quota (modeInput control) = quota generatorInput := rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [counts, ih, restarted, available, hr, hq]
    rfl

/-- Every combination of the remaining five control bits can produce a
    delivered event once run is asserted. No control bit is ignored by scope. -/
theorem all_running_modes_productive (cfg : Config) (control : Nat)
    (h : control.testBit 0 = true) :
    (output cfg (modeInput control) 9).valid = true ∧
    (output cfg (modeInput control) 9).event = some 3 := by
  apply witness_delivery cfg (modeInput control) 3
  have hc := mode_counts control h 3
  have hg : generatedValid generatorInput 3 = true := by decide
  have hq : quota (modeInput control) = quota generatorInput := rfl
  unfold selectedValid
  split
  · simpa only [generatedValid, hc, available, hq] using hg
  · rfl

theorem all_bypass_modes_productive (cfg : Config) (control t : Nat)
    (h : control.testBit 2 = false) :
    (output cfg (modeInput control) (t + 6)).valid = true ∧
    (output cfg (modeInput control) (t + 6)).event = some t := by
  apply witness_delivery
  simp [selectedValid, bit, modeInput, h]

def misalignmentConfig (f : DataFormat) : Config := ⟨4, by decide, by decide, f⟩

def misalignmentInput (_t : Nat) : Input :=
  ⟨8, false, 0, true, { witnessRegisters with location := 2 }⟩

/-- Location two replaces event one at clock seven, while event two passes
    normally at clock eight. The source comparator has latency one and the
    payload delay has latency two; this theorem preserves that discrepancy. -/
theorem source_vector_misalignment (f : DataFormat) :
    (output (misalignmentConfig f) misalignmentInput 7).valid = true ∧
    (output (misalignmentConfig f) misalignmentInput 7).event = some 1 ∧
    (output (misalignmentConfig f) misalignmentInput 7).data.origin = .vector 5 ∧
    (output (misalignmentConfig f) misalignmentInput 7).data.code = embedWord f (1 : Word) ∧
    (output (misalignmentConfig f) misalignmentInput 8).event = some 2 ∧
    (output (misalignmentConfig f) misalignmentInput 8).data.origin = .external 2 := by
  simp only [full_contract]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Casper.VaccTvg
