import CasperLean.Blocks.VaccAsyncModel

namespace Casper.VaccAsync

def controlImage (c : Config) (input : Nat → Input) (t : Nat)
    (h : List Snapshot) : ControlPipeline := {
  logic := controlSpec c (fun k => (input k).control) t
  validDelay := (inputAt input (historyAt h 0).time).valid
  validStage0 := (historyAt h 0).clear && (inputAt input (historyAt h 1).time).valid
  validStage1 := (historyAt h 1).clear && (inputAt input (historyAt h 2).time).valid
  validStage2 := (historyAt h 2).clear && (inputAt input (historyAt h 3).time).valid
  syncStage0 := start (inputAt input (historyAt h 0).time).control
  syncStage1 := start (inputAt input (historyAt h 1).time).control
  syncStage2 := start (inputAt input (historyAt h 2).time).control
  syncStage3 := start (inputAt input (historyAt h 3).time).control }

def readImage (c : Config) (input : Nat → Input) (h : List Snapshot) : Pipe3 (BitVec c.width) :=
  ⟨eventsWord c input (historyAt h 0).events,
   eventsWord c input (historyAt h 1).events,
   eventsWord c input (historyAt h 2).events⟩

def dataImage (input : Nat → Input) (h : List Snapshot) : Pipe4 Sample :=
  ⟨(inputAt input (historyAt h 0).time).sample,
   (inputAt input (historyAt h 1).time).sample,
   (inputAt input (historyAt h 2).time).sample,
   (inputAt input (historyAt h 3).time).sample⟩

def addressImage (h : List Snapshot) : Pipe4 Nat :=
  ⟨(historyAt h 0).address, (historyAt h 1).address,
   (historyAt h 2).address, (historyAt h 3).address⟩

def writeEnableImage (input : Nat → Input) (h : List Snapshot) : Pipe5 Bool :=
  ⟨(inputAt input (historyAt h 0).time).valid,
   (inputAt input (historyAt h 1).time).valid,
   (inputAt input (historyAt h 2).time).valid,
   (inputAt input (historyAt h 3).time).valid,
   (inputAt input (historyAt h 4).time).valid⟩

def clearImage (h : List Snapshot) : Pipe3 Bool :=
  ⟨(historyAt h 0).clear, (historyAt h 1).clear, (historyAt h 2).clear⟩

/-- The refinement relation decodes the identity ledger into bounded physical
registers. It is not used by the public specification or ledger interpreter. -/
def materialize (c : Config) (input : Nat → Input) (t : Nat) (l : Ledger) : State c := {
  control := controlImage c input t l.history
  memory := fun a => eventsWord c input (lookupEvents l.writes a)
  ramRead := readImage c input l.history
  dataDelay := dataImage input l.history
  addressDelay := addressImage l.history
  writeEnable := writeEnableImage input l.history
  clearDelay := clearImage l.history
  adder := eventsWord c input (pendingEvents l.history) }

theorem events_prepend_origin (c : Config) (input : Nat → Input)
    (origin : Option Nat) (prior : EventHistory) :
    eventsWord c input (prependOrigin origin prior) =
      BitVec.ofInt c.width (scaledInput c (inputAt input origin).sample) +
        eventsWord c input prior := by
  cases origin with
  | none => simp [prependOrigin, inputAt, zeroInput, scaledInput_zero]
  | some e => rfl

theorem control_spec_succ (c : Config) (input : Nat → ControlInput) (t : Nat) :
    controlStep c (controlSpec c input t) (input t) = controlSpec c input (t + 1) := by
  rw [← control_refinement c input t, ← control_refinement c input (t + 1)]
  rfl

theorem image_memory_step (c : Config) (input : Nat → Input) (l : Ledger) :
    memoryWrite c (fun a => eventsWord c input (lookupEvents l.writes a))
      (inputAt input (historyAt l.history 4).time).valid
      (historyAt l.history 3).address (eventsWord c input (pendingEvents l.history)) =
    fun a => eventsWord c input (lookupEvents (ledgerWrites input l) a) := by
  funext a
  cases hv : (inputAt input (historyAt l.history 4).time).valid <;>
    simp [memoryWrite, ledgerWrites, hv, lookupEvents]
  split <;> rfl

theorem image_adder_step (c : Config) (input : Nat → Input)
    (h : List Snapshot) (new : Snapshot) :
    addWord c (inputAt input (historyAt h 3).time).sample
      (if (historyAt h 2).clear then 0 else eventsWord c input (historyAt h 2).events) =
      eventsWord c input (pendingEvents (new :: h)) := by
  change addWord c (inputAt input (historyAt h 3).time).sample
      (if (historyAt h 2).clear then 0 else eventsWord c input (historyAt h 2).events) =
    eventsWord c input (prependOrigin (historyAt h 3).time
      (if (historyAt h 2).clear then [] else (historyAt h 2).events))
  rw [events_prepend_origin, addWord_bits]
  cases hc : (historyAt h 2).clear <;> simp [eventsWord]

theorem image_control_step (c : Config) (input : Nat → Input) (t : Nat) (l : Ledger) :
    controlPipelineStep c (controlImage c input t l.history) (input t).control =
      controlImage c input (t + 1) (ledgerStep c input t l).history := by
  simp only [controlPipelineStep, controlImage, ledgerStep, historyAt,
    List.getD_cons_zero, List.getD_cons_succ, ledgerSnapshot, inputAt]
  rw [control_spec_succ]
  rfl

/-- The substantive one-clock commuting square. RAM, adder, every pipeline
register and each public control are discharged without a child-correctness
or output-equality premise. It also covers simultaneous same-address reads
and writes under the stated pre-write read semantics. -/
theorem physical_state_ext {c : Config} (s r : State c)
    (hc : s.control = r.control) (hm : s.memory = r.memory)
    (hr : s.ramRead = r.ramRead) (hd : s.dataDelay = r.dataDelay)
    (ha : s.addressDelay = r.addressDelay) (hw : s.writeEnable = r.writeEnable)
    (hf : s.clearDelay = r.clearDelay) (hs : s.adder = r.adder) : s = r := by
  cases s
  cases r
  simp_all

theorem represented_step_refinement (c : Config) (input : Nat → Input)
    (t : Nat) (l : Ledger) :
    step c (materialize c input t l) (input t) =
      materialize c input (t + 1) (ledgerStep c input t l) := by
  apply physical_state_ext
  · exact image_control_step c input t l
  · exact image_memory_step c input l
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact image_adder_step c input l.history (ledgerSnapshot c input t l.writes)

theorem initial_state_refinement (c : Config) (input : Nat → Input) :
    initialState c = materialize c input 0 ledgerInit := by
  simp [initialState, materialize, ledgerInit, controlImage, readImage, dataImage,
    addressImage, writeEnableImage, clearImage, historyAt, emptySnapshot,
    inputAt, zeroInput, eventsWord, pendingEvents, prependOrigin, lookupEvents,
    controlPipelineInit, controlInit, controlSpec, epochCount, acceptedEvents,
    flushSpec, start, Input.control, Pipe3.fill, Pipe4.fill, Pipe5.fill]

/-- All finite prefixes, hence unbounded operation: exact physical state is
the interpretation of the independent payload-free history ledger. -/
theorem arbitrary_history_refinement (c : Config) (input : Nat → Input) (t : Nat) :
    run c input t = materialize c input t (ledgerRun c input t) := by
  induction t with
  | zero => exact initial_state_refinement c input
  | succ t ih =>
    rw [run, ih, represented_step_refinement]
    rfl

theorem complete_output_contract (c : Config) (input : Nat → Input) (t : Nat) :
    execute c input t = specification c input t := by
  rw [execute, arbitrary_history_refinement]
  rfl

theorem complete_memory_contract (c : Config) (input : Nat → Input) (t a : Nat) :
    (run c input t).memory a = memorySpecification c input t a := by
  rw [arbitrary_history_refinement]
  rfl

theorem snapshot_latency (c : Config) (input : Nat → Input) (t lag : Nat) :
    historyAt (ledgerRun c input (t + lag + 1)).history lag =
      ledgerSnapshot c input t (ledgerRun c input t).writes := by
  induction lag with
  | zero => rfl
  | succ lag ih =>
    change historyAt (ledgerRun c input (t + lag + 1)).history lag = _
    exact ih

/-- The old RAM value associated with input clock t appears at t+4 and was
read at t+1 from the post-input address. Pipeline clocks do not stop on invalid
input clocks. -/
theorem exact_read_latency (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input (t + 4)).word =
      memorySpecification c input (t + 1)
        (controlSpec c (fun k => (input k).control) (t + 1)).counter := by
  have h := snapshot_latency c input (t + 1) 2
  change historyAt (ledgerRun c input (t + 4)).history 2 = _ at h
  rw [complete_output_contract]
  simp only [specification, h, ledgerSnapshot, memorySpecification]

def eventSum (c : Config) (input : Nat → Input) : EventHistory → Int
  | [] => 0
  | e :: es => scaledInput c (input e).sample + eventSum c input es

theorem events_word_exact_sum (c : Config) (input : Nat → Input) (es : EventHistory) :
    eventsWord c input es = BitVec.ofInt c.width (eventSum c input es) := by
  induction es with
  | nil => simp [eventsWord, eventSum]
  | cons e es ih => simp [eventsWord, eventSum, wordOfEvent, ih, BitVec.ofInt_add]

theorem output_exact_modular_sum (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input t).word = BitVec.ofInt c.width
      (eventSum c input (historyAt (ledgerRun c input t).history 2).events) := by
  rw [complete_output_contract]
  exact events_word_exact_sum c input _

theorem output_word_width (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input t).word.toNat < 2 ^ c.width :=
  (execute c input t).word.isLt

theorem execution_prefix_consistency (c : Config) (left right : Nat → Input)
    (t : Nat) (h : ∀ k, k < t → left k = right k) :
    run c left t = run c right t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have earlier : ∀ k, k < t → left k = right k := by
      intro k hk
      exact h k (by omega)
    simp only [run, ih earlier, h t (by omega)]

end Casper.VaccAsync
