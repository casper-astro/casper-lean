import CasperLean.Blocks.VaccAsyncIdentity
import CasperLean.Blocks.VaccAsyncSource
import CasperLean.Core.Ports

namespace Casper.VaccAsync

theorem executed_control (c : Config) (input : Nat → Input) (t : Nat) :
    (run c input t).control = controlPipelineRun c (fun k => (input k).control) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, controlPipelineRun, ih]

theorem executed_valid (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input t).valid =
      (controlOutput c (fun k => (input k).control) t).valid := by
  simp only [execute, output, controlOutput, controlPipelineOutput, executed_control]

theorem executed_sync (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input t).sync =
      (controlOutput c (fun k => (input k).control) t).sync := by
  simp only [execute, output, controlOutput, controlPipelineOutput, executed_control]

theorem exact_public_validity (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input (t + 4)).valid =
      ((controlRun c (fun k => (input k).control) (t + 1)).flush && (input t).valid) := by
  rw [executed_valid, valid_latency]
  rfl

theorem exact_public_sync (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input (t + 4)).sync = ((input t).valid && (input t).newAcc) := by
  rw [executed_sync, sync_latency]
  rfl

theorem full_progress (c : Config) (input : Nat → Input)
    (service : ∀ n, ∃ t, n ≤ t ∧ (input t).valid = true ∧ (input t).newAcc = true) :
    ∀ n, ∃ t, n ≤ t ∧ (execute c input t).valid = true ∧
      (execute c input t).sync = true := by
  have hs : ∀ n, ∃ t, n ≤ t ∧ start (input t).control = true := by
    intro n
    obtain ⟨t, ht, hv, hn⟩ := service n
    exact ⟨t, ht, by simp [start, Input.control, hv, hn]⟩
  intro n
  obtain ⟨t, ht, hv, hn⟩ := recurring_restart_progress c (fun k => (input k).control) hs n
  exact ⟨t, ht, by simpa [executed_valid] using hv,
    by simpa [executed_sync] using hn⟩

def frameInput (sample : Nat → Sample) (t : Nat) : Input :=
  ⟨sample t, true, t == 0⟩

theorem productive_full_frame (c : Config) (sample : Nat → Sample) (t : Nat)
    (ht : t < depth c) :
    (execute c (frameInput sample) (t + 4)).valid = true ∧
      (execute c (frameInput sample) (t + 4)).sync = (t == 0) := by
  have h := productive_frame_witness c t ht
  constructor
  · rw [executed_valid]
    change (controlOutput c continuousFrame (t + 4)).valid = true
    exact h.1
  · rw [executed_sync, sync_latency]
    simp [frameInput, Input.control, start]

/-- Every represented configuration and every history satisfy all public
value, RAM-state, arithmetic, ancestry, timing and control clauses. No child
correctness premise, implementation equality, or output-service premise occurs. -/
structure FullContract (c : Config) (input : Nat → Input) : Prop where
  publicOutputs : ∀ t, execute c input t = specification c input t
  memoryState : ∀ t a, (run c input t).memory a = memorySpecification c input t a
  arithmetic : ∀ t, (execute c input t).word =
    BitVec.ofInt c.width (eventSum c input (outputEvents c input t))
  noDuplication : ∀ t, (outputEvents c input t).Nodup
  eventOrder : ∀ t, Descending (outputEvents c input t)
  acceptedContributors : ∀ t e, e ∈ outputEvents c input t → (input e).valid = true
  causalContributors : ∀ t e, e ∈ outputEvents c input t → e + 9 ≤ t
  validTiming : ∀ t, (execute c input (t + 4)).valid =
    ((controlRun c (fun k => (input k).control) (t + 1)).flush && (input t).valid)
  syncTiming : ∀ t, (execute c input (t + 4)).sync =
    ((input t).valid && (input t).newAcc)

theorem complete_contract (c : Config) (input : Nat → Input) : FullContract c input := {
  publicOutputs := complete_output_contract c input
  memoryState := complete_memory_contract c input
  arithmetic := output_exact_modular_sum c input
  noDuplication := no_duplicate_contributions c input
  eventOrder := contributions_in_source_order c input
  acceptedContributors := every_contribution_valid c input
  causalContributors := contribution_causality c input
  validTiming := exact_public_validity c input
  syncTiming := exact_public_sync c input }

/-! Source composition bridge. The saved graph supplies each child's input
driver and register count. The values below interpret the manually transcribed
primitive boundary: zero-filled registers, the stated arithmetic semantics,
and pre-write mixed-port reads. They do not claim vendor execution equivalence.
The terminated RAM-A output is deliberately absent from the observable view. -/

inductive SourceSignal (c : Config) where
  | sample (value : Sample)
  | word (value : BitVec c.width)
  | flag (value : Bool)
  | address (value : Nat)

def sourceSetting (sid : Nat) (key : String) : Option String :=
  ((sourceNodeSettings.find? (fun p => p.1 == sid && p.2.1 == key)).map
    (fun p => p.2.2))

def sourceResolvedNat (c : Config) (sid : Nat) (key : String) : Option Nat :=
  match sourceSetting sid key with
  | some "n_bits" => some c.width
  | some "vec_len" => some c.exponent
  | some "2^vec_len" => some (depth c)
  | some "0" => some 0
  | some "1" => some 1
  | _ => none

def sourceDriver (sid port : Nat) : Option (Nat × Nat) :=
  (sourceWires.find? (fun w => w.2.2.1 == sid && w.2.2.2 == port)).map
    (fun w => (w.1, w.2.1))

def sourceNodeOutput (c : Config) (s : State c) (i : Input)
    (sid port : Nat) : Option (SourceSignal c) :=
  match sid, port with
  | 1213, 1 => some (.sample i.sample)
  | 1214, 1 => some (.flag i.valid)
  | 1215, 1 => some (.flag i.newAcc)
  | 1216, 1 => some (.word s.adder)
  | 1217, 1 => some (.word 0)
  | 1218, 1 => some (.address (depth c - 1))
  | 1219, 1 => some (.word 0)
  | 1220, 1 => some (.flag false)
  | 1221, 1 => some (.sample s.dataDelay.d)
  | 1222, 1 => some (.address s.addressDelay.d)
  | 1223, 1 => some (.flag s.writeEnable.e)
  | 1224, 1 => some (.flag s.clearDelay.c)
  | 1225, 1 => some (.flag s.control.logic.flush)
  | 1226, 1 => some (.flag s.control.validDelay)
  | 1227, 1 => some (.flag s.control.syncStage3)
  | 1228, 2 => some (.word s.ramRead.c)
  | 1229, 1 => some (.flag (i.valid && i.newAcc))
  | 1230, 1 => some (.flag ((i.valid && i.newAcc) ||
      ((s.control.logic.counter != depth c - 1) && s.control.logic.flush)))
  | 1231, 1 => some (.flag
      ((s.control.logic.counter != depth c - 1) && s.control.logic.flush))
  | 1232, 1 => some (.flag s.control.validStage2)
  | 1233, 1 => some (.word (if s.clearDelay.c then 0 else s.ramRead.c))
  | 1234, 1 => some (.flag (s.control.logic.counter != depth c - 1))
  | 1236, 1 => some (.address s.control.logic.counter)
  | _, _ => none

def sourceInput (c : Config) (s : State c) (i : Input)
    (sid port : Nat) : Option (SourceSignal c) := do
  let driver ← sourceDriver sid port
  sourceNodeOutput c s i driver.1 driver.2

def sourceFlagInput (c : Config) (s : State c) (i : Input)
    (sid port : Nat) : Option Bool :=
  match sourceInput c s i sid port with
  | some (.flag b) => some b
  | _ => none

def sourceAddressInput (c : Config) (s : State c) (i : Input)
    (sid port : Nat) : Option Nat :=
  match sourceInput c s i sid port with
  | some (.address a) => some a
  | _ => none

def sourceWordInput (c : Config) (s : State c) (i : Input)
    (sid port : Nat) : Option (BitVec c.width) :=
  match sourceInput c s i sid port with
  | some (.word w) => some w
  | _ => none

def sourceSampleInput (c : Config) (s : State c) (i : Input)
    (sid port : Nat) : Option Sample :=
  match sourceInput c s i sid port with
  | some (.sample x) => some x
  | _ => none

def sourceBinaryFlag (c : Config) (s : State c) (i : Input)
    (sid : Nat) : Option (SourceSignal c) := do
  let a ← sourceFlagInput c s i sid 1
  let b ← sourceFlagInput c s i sid 2
  match sourceSetting sid "logical_function" with
  | some "AND" => pure (.flag (a && b))
  | some "OR" => pure (.flag (a || b))
  | _ => none

def sourceMuxValue (c : Config) (s : State c) (i : Input) : Option (SourceSignal c) := do
  let select ← sourceFlagInput c s i 1233 1
  let d0 ← sourceWordInput c s i 1233 2
  let d1 ← sourceWordInput c s i 1233 3
  if sourceSetting 1233 "inputs" = some "2" ∧
      sourceSetting 1233 "precision" = some "Full" then
    pure (.word (if select then d1 else d0))
  else none

def sourceRelationalValue (c : Config) (s : State c) (i : Input) : Option (SourceSignal c) := do
  let a ← sourceAddressInput c s i 1234 1
  let b ← sourceAddressInput c s i 1234 2
  if sourceSetting 1234 "mode" = some "a!=b" then pure (.flag (a != b)) else none

def sourceChildInput (c : Config) (s : State c) (i : Input)
    (sid : Nat) : Option (SourceSignal c) :=
  match sid with
  | 1216 => do
    let a ← sourceSampleInput c s i 1216 1
    let b ← sourceWordInput c s i 1216 2
    if sourceSetting 1216 "mode" = some "Addition" ∧
        sourceSetting 1216 "quantization" = some "Truncate" ∧
        sourceSetting 1216 "overflow" = some "Wrap" then
      pure (.word (addWord c a b))
    else none
  | 1228 => do
    let address ← sourceAddressInput c s i 1228 4
    if sourceSetting 1228 "write_mode_A" = some "Read Before Write" ∧
        sourceSetting 1228 "write_mode_B" = some "Read Before Write" then
      pure (.word (s.memory address))
    else none
  | 1232 => sourceBinaryFlag c s i 1232
  | _ => sourceInput c s i sid 1

def sourceRegisters (c : Config) (s : State c) (sid : Nat) : List (SourceSignal c) :=
  match sid with
  | 1216 => [.word s.adder]
  | 1221 => [.sample s.dataDelay.a, .sample s.dataDelay.b,
      .sample s.dataDelay.c, .sample s.dataDelay.d]
  | 1222 => [.address s.addressDelay.a, .address s.addressDelay.b,
      .address s.addressDelay.c, .address s.addressDelay.d]
  | 1223 => [.flag s.writeEnable.a, .flag s.writeEnable.b, .flag s.writeEnable.c,
      .flag s.writeEnable.d, .flag s.writeEnable.e]
  | 1224 => [.flag s.clearDelay.a, .flag s.clearDelay.b, .flag s.clearDelay.c]
  | 1225 => [.flag s.control.logic.flush]
  | 1226 => [.flag s.control.validDelay]
  | 1227 => [.flag s.control.syncStage0, .flag s.control.syncStage1,
      .flag s.control.syncStage2, .flag s.control.syncStage3]
  | 1228 => [.word s.ramRead.a, .word s.ramRead.b, .word s.ramRead.c]
  | 1232 => [.flag s.control.validStage0, .flag s.control.validStage1,
      .flag s.control.validStage2]
  | _ => []

/-- The graph-selected input enters a register list whose size is read from
the saved primitive latency. A missing connection or wrong size yields none. -/
def sourceRegisterTransition (c : Config) (s : State c) (i : Input)
    (sid : Nat) : Option (List (SourceSignal c)) := do
  let latency ← (sourceLatencies.find? (fun p => p.1 == sid)).map (fun p => p.2)
  let next ← sourceChildInput c s i sid
  let old := sourceRegisters c s sid
  if old.length = latency then pure ((next :: old).take latency) else none

def sourceCounterTransition (c : Config) (s : State c) (i : Input) : Option Nat := do
  let width ← sourceResolvedNat c 1236 "n_bits"
  let reset ← sourceFlagInput c s i 1236 1
  let enable ← sourceFlagInput c s i 1236 2
  if sourceSetting 1236 "operation" = some "Up" ∧
      sourceSetting 1236 "cnt_type" = some "Free Running" ∧
      sourceSetting 1236 "cnt_by_val" = some "1" ∧
      sourceSetting 1236 "en" = some "on" ∧
      sourceSetting 1236 "rst" = some "on" ∧
      sourceSetting 1236 "load_pin" = some "off" then
    pure (if reset then 0 else if enable then
      (s.control.logic.counter + 1) % 2 ^ width else s.control.logic.counter)
  else none

def sourceMemoryTransition (c : Config) (s : State c) (i : Input) :
    Option (Nat → BitVec c.width) := do
  let address ← sourceAddressInput c s i 1228 1
  let word ← sourceWordInput c s i 1228 2
  let enable ← sourceFlagInput c s i 1228 3
  let otherWrite ← sourceFlagInput c s i 1228 6
  let size ← sourceResolvedNat c 1228 "depth"
  if otherWrite = false ∧ size = depth c then
    pure (memoryWrite c s.memory enable address word)
  else none

def sourcePublicOutputs (c : Config) (s : State c) (i : Input) :
    List (String × Option (SourceSignal c)) :=
  sourceOutputs.zip [sourceInput c s i 1237 1,
    sourceInput c s i 1238 1, sourceInput c s i 1239 1]

theorem source_configuration_composition (c : Config) :
    sourceResolvedNat c 1216 "n_bits" = some c.width ∧
    sourceSetting 1216 "bin_pt" = some "bin_pt" ∧
    sourceSetting 1216 "quantization" = some "Truncate" ∧
    sourceSetting 1216 "overflow" = some "Wrap" ∧
    sourceResolvedNat c 1236 "n_bits" = some c.exponent ∧
    sourceResolvedNat c 1236 "start_count" = some controlInit.counter ∧
    sourceResolvedNat c 1228 "depth" = some (depth c) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only explicitly saved initialization fields are linked here: the counter
start value, every zero-initialized RAM cell, and the initial observable B-port
value. The saved A-port initializer is recorded as zero; its terminated output
has no modeled register. Unset Delay, AddSub, and Logical startup defaults remain the
separate declared zero-register primitive convention, not a source fact. -/
theorem source_initialization_composition (c : Config) :
    sourceResolvedNat c 1236 "start_count" =
      some (initialState c).control.logic.counter ∧
    sourceResolvedNat c 1228 "init_a" = some 0 ∧
    (∀ address, sourceResolvedNat c 1228 "initVector" =
      some ((initialState c).memory address).toNat) ∧
    sourceResolvedNat c 1228 "init_b" = some (initialState c).ramRead.c.toNat := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro address
    change (some 0 : Option Nat) = some ((0 : BitVec c.width).toNat)
    simp
  · change (some 0 : Option Nat) = some ((0 : BitVec c.width).toNat)
    simp

theorem source_combinational_composition (c : Config) (s : State c) (i : Input) :
    sourceNodeOutput c s i 1229 1 = sourceBinaryFlag c s i 1229 ∧
    sourceNodeOutput c s i 1230 1 = sourceBinaryFlag c s i 1230 ∧
    sourceNodeOutput c s i 1231 1 = sourceBinaryFlag c s i 1231 ∧
    sourceNodeOutput c s i 1233 1 = sourceMuxValue c s i ∧
    sourceNodeOutput c s i 1234 1 = sourceRelationalValue c s i := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_register_composition (c : Config) (s : State c) (i : Input)
    (sid : Nat) (registered : sid ∈
      [1216, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1232]) :
    sourceRegisterTransition c s i sid = some (sourceRegisters c (step c s i) sid) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at registered
  rcases registered with h | h | h | h | h | h | h | h | h | h <;> subst sid <;> rfl

theorem source_counter_composition (c : Config) (s : State c) (i : Input) :
    sourceCounterTransition c s i = some (step c s i).control.logic.counter := by
  rfl

theorem source_memory_write_composition (c : Config) (s : State c) (i : Input) :
    sourceMemoryTransition c s i = some (step c s i).memory := by
  change (if false = false ∧ depth c = depth c then
    some (memoryWrite c s.memory s.writeEnable.e s.addressDelay.d s.adder) else none) = _
  rw [ite_eq_left ⟨rfl, rfl⟩]
  rfl

theorem source_public_output_composition (c : Config) (s : State c) (i : Input) :
    sourcePublicOutputs c s i =
      [("dout", some (.word (output c s).word)),
       ("valid_out", some (.flag (output c s).valid)),
       ("sync_out", some (.flag (output c s).sync))] := by
  rfl

/-- Complete saved graph, including inactive and terminated paths. -/
theorem complete_graph :
    sourceNodes = [(1213, "din", "Inport"),
    (1214, "valid_in", "Inport"),
    (1215, "new_acc", "Inport"),
    (1216, "Adder", "xbsIndex_r4/AddSub"),
    (1217, "Constant", "xbsIndex_r4/Constant"),
    (1218, "Constant1", "xbsIndex_r4/Constant"),
    (1219, "Constant7", "xbsIndex_r4/Constant"),
    (1220, "Constant8", "xbsIndex_r4/Constant"),
    (1221, "Delay", "xbsIndex_r4/Delay"),
    (1222, "Delay1", "xbsIndex_r4/Delay"),
    (1223, "Delay2", "xbsIndex_r4/Delay"),
    (1224, "Delay3", "xbsIndex_r4/Delay"),
    (1225, "Delay4", "xbsIndex_r4/Delay"),
    (1226, "Delay5", "xbsIndex_r4/Delay"),
    (1227, "Delay6", "xbsIndex_r4/Delay"),
    (1228, "Dual Port RAM", "xbsIndex_r4/Dual Port RAM"),
    (1229, "Logical", "xbsIndex_r4/Logical"),
    (1230, "Logical1", "xbsIndex_r4/Logical"),
    (1231, "Logical2", "xbsIndex_r4/Logical"),
    (1232, "Logical3", "xbsIndex_r4/Logical"),
    (1233, "Mux", "xbsIndex_r4/Mux"),
    (1234, "Relational", "xbsIndex_r4/Relational"),
    (1235, "Terminator2", "Terminator"),
    (1236, "spect_cnt2", "xbsIndex_r4/Counter"),
    (1237, "dout", "Outport"),
    (1238, "valid_out", "Outport"),
    (1239, "sync_out", "Outport")] ∧
    sourceWires = [(1213, 1, 1221, 1),
    (1226, 1, 1232, 2),
    (1232, 1, 1238, 1),
    (1225, 1, 1231, 2),
    (1225, 1, 1232, 1),
    (1225, 1, 1224, 1),
    (1230, 1, 1225, 1),
    (1233, 1, 1216, 2),
    (1236, 1, 1234, 1),
    (1236, 1, 1222, 1),
    (1236, 1, 1228, 4),
    (1214, 1, 1226, 1),
    (1214, 1, 1229, 1),
    (1214, 1, 1236, 2),
    (1214, 1, 1223, 1),
    (1219, 1, 1233, 3),
    (1229, 1, 1227, 1),
    (1229, 1, 1230, 1),
    (1229, 1, 1236, 1),
    (1220, 1, 1228, 6),
    (1223, 1, 1228, 3),
    (1216, 1, 1228, 2),
    (1218, 1, 1234, 2),
    (1231, 1, 1230, 2),
    (1221, 1, 1216, 1),
    (1217, 1, 1228, 5),
    (1234, 1, 1231, 1),
    (1224, 1, 1233, 1),
    (1215, 1, 1229, 2),
    (1227, 1, 1239, 1),
    (1222, 1, 1228, 1),
    (1228, 2, 1237, 1),
    (1228, 2, 1233, 2),
    (1228, 1, 1235, 1)] := ⟨rfl,rfl⟩

end Casper.VaccAsync

namespace Casper.VaccAsync
namespace Simulink
open Casper.Simulink Casper.HW

variable (ty : Ty) (c : Config)

/-- The input pulse is new_acc. Only a valid sample admits that request. -/
def inputs : Ports := join (single ty) (single flagTy)

def outputs : Ports :=
  join (single ⟨c.width, if c.arithmetic == .signed then .signed else .unsigned,
    c.binaryPoint, false⟩) (single flagTy)

def encode (x : Stream (inputs ty)) (t : Nat) : Input :=
  ⟨⟨((x t).tv (.inl ())).val, ty.bp⟩, ((x t).data (.inr ())).toNat == 1, (x t).sync⟩

def decode (y : Output c) : PortFrame (outputs c) :=
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => y.word.toNat) (fun _ => y.valid.toNat) i),
    y.sync⟩

def block : SimulinkBlock (inputs ty) (outputs c) :=
  ⟨fun x t => decode c (execute c (encode ty x) t)⟩

theorem spec :
    Spec (block ty c) (fun x t => decode c (specification c (encode ty x) t)) := by
  intro x
  funext t
  exact congrArg (decode c) ((complete_contract c (encode ty x)).publicOutputs t)

theorem accepted_sync (x : Stream (inputs ty)) :
    pulses ((block ty c).run x) =
      shift 4 false (fun t => (encode ty x t).valid && (x t).sync) := by
  funext t
  change (execute c (encode ty x) t).sync = _
  unfold shift
  split
  · next h =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_comm 4, exact_public_sync, Nat.add_sub_cancel]
      rfl
  · rw [executed_sync, control_startup _ _ _ (by omega)]

end Simulink
end Casper.VaccAsync
