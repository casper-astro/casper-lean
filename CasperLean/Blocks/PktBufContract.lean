import CasperLean.Blocks.PktBufModel

/-!
Independent fieldwise specification and arbitrary-prefix RAM provenance.
These theorems characterize the represented circuit, including its defects.
They do not assert an ideal packet queue or assume child FIFO correctness.
-/

namespace Casper.PktBuf

def ResolvedDomain (r : RawConfig) : Prop :=
  1 ≤ r.dataDepthBits ∧ 1 ≤ r.headerDepthBits ∧
  64 ≤ r.payloadWidth ∧ 1 ≤ r.headerWidth

theorem resolve_ok_iff (r : RawConfig) :
    (∃ c, resolve r = .ok c) ↔ ResolvedDomain r := by
  simp only [resolve, ResolvedDomain]
  split <;> rename_i hd
  · simp_all <;> omega
  · split <;> rename_i hh
    · simp_all <;> omega
    · split <;> rename_i hw
      · simp_all <;> omega
      · split <;> rename_i hi
        · simp_all <;> omega
        · simp_all <;> omega

theorem resolve_supported (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    Supported c := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp only [Supported]
  omega

structure PublicContract (c : Config) (s : State) (i : Input) (o : Output) : Prop where
  data : o.data = s.dataOutput.word % pow2 64
  valid : o.valid = (!s.bubbleDelay && !s.emptyDelay && !s.rewindBlock)
  ip : o.ip = s.headerOutput.word
  eof : o.eof = (s.dataOutput.word / pow2 64 % 2 == 1)
  discard : o.discard = false
  overflow : o.bufferOverflow = (headerFull c s || dataFull c s)
  empty : o.bufferEmpty = (headerEmpty c s && s.emptyDelay)
  acknowledge : o.ackIn = (i.valid && !(dataFull c s))
  status : o.status = 8 * boolNat (headerFull c s) + 4 * boolNat (dataFull c s) +
    2 * boolNat (headerEmpty c s) + boolNat s.emptyDelay
  dataIdentity : o.dataOrigin = s.dataOutput.origin
  headerIdentity : o.headerOrigin = s.headerOutput.origin

structure RollbackContract (capacity : Nat) (old : Rollback)
    (commit discard enabled : Bool) (next : Rollback) : Prop where
  pointer : next.write = if enabled then
    if discard && !old.pendingCommit then old.committed
    else (old.write + 1) % (2 * capacity) else old.write
  commitPointer : next.committed = if old.pendingCommit then old.write else old.committed
  commitDelay : next.pendingCommit = (commit && enabled && !discard)

structure MemoryContract (c : Config) (tick : Nat) (s : State) (i : Input)
    (next : State) : Prop where
  dataWrite : ∀ a, next.dataMemory a =
    if i.valid && !(dataFull c s) then
      if a = s.dataWrite.write % dataCapacity c then
        ⟨(if i.valid && i.eof then pow2 c.payloadWidth else 0) +
          i.payload % pow2 c.payloadWidth, some tick⟩
      else s.dataMemory a
    else s.dataMemory a
  headerWrite : ∀ a, next.headerMemory a =
    if !(headerFull c s) && ((i.valid && i.eof) && !(dataFull c s)) then
      if a = s.headerWrite.write % headerCapacity c then
        ⟨i.ip % pow2 c.headerWidth, some tick⟩
      else s.headerMemory a
    else s.headerMemory a
  dataRead : next.dataOutput = s.dataMemory (s.dataRead % dataCapacity c)
  headerRead : next.headerOutput = s.headerMemory (s.headerRead % headerCapacity c)

structure ControlContract (c : Config) (s : State) (i : Input) (next : State) : Prop where
  dataRead : next.dataRead =
    if s.previousAck && !i.ack && !s.emptyDelay && !(s.rewindBlock && !s.rewindRemember) then
      (s.dataRead + 2 * dataCapacity c - 1) % (2 * dataCapacity c)
    else if i.ack && !(dataEmpty c s) then
      (s.dataRead + 1) % (2 * dataCapacity c) else s.dataRead
  headerRead : next.headerRead =
    if (s.dataOutput.word / pow2 64 % 2 == 1) && !(headerEmpty c s) then
      (s.headerRead + 1) % (2 * headerCapacity c) else s.headerRead
  emptyDelay : next.emptyDelay = ((s.dataWrite.committed == s.dataRead) && !(dataFull c s))
  bubbleDelay : next.bubbleDelay = (s.previousAck && !i.ack && !s.emptyDelay)
  previousAck : next.previousAck = i.ack
  remember : next.rewindRemember = if i.ack then false
    else if s.previousAck && !i.ack then s.previousAck && !i.ack else s.rewindRemember
  block : next.rewindBlock = if s.previousAck && !i.ack then false
    else if i.ack then s.rewindRemember else s.rewindBlock
  almostFull : next.almostFullDelay = decide
    ((s.dataWrite.write % dataCapacity c + dataCapacity c - s.dataRead % dataCapacity c)
      % dataCapacity c > dataCapacity c - pow2 (c.dataDepthBits - 1) - 1)
  writeCount : next.writeCount = if i.valid && !(dataFull c s) then
    (s.writeCount + 1) % (2 * dataCapacity c) else s.writeCount
  ackCount : next.ackCount = if i.ack then
    (s.ackCount + 1) % (2 * dataCapacity c) else s.ackCount
  overflowCount : next.overflowCount = if headerFull c s || dataFull c s then
    (s.overflowCount + 1) % pow2 32 else s.overflowCount

/-- No clause calls step, execute, or a specification copied from their output. -/
structure CycleContract (c : Config) (tick : Nat) (s : State) (i : Input)
    (o : Output) (next : State) : Prop where
  ports : PublicContract c s i o
  dataRollback : RollbackContract (dataCapacity c) s.dataWrite
    (i.valid && i.eof) i.discard (i.valid && !(dataFull c s)) next.dataWrite
  headerRollback : RollbackContract (headerCapacity c) s.headerWrite
    ((i.valid && i.eof) && !(dataFull c s)) false
    (!(headerFull c s) && ((i.valid && i.eof) && !(dataFull c s))) next.headerWrite
  memories : MemoryContract c tick s i next
  controls : ControlContract c s i next

theorem rollback_refines (capacity : Nat) (s : Rollback) (commit discard enabled : Bool) :
    RollbackContract capacity s commit discard enabled
      (rollbackStep capacity s commit discard enabled) := by
  constructor <;> rfl

theorem observe_refines (c : Config) (s : State) (i : Input) :
    PublicContract c s i (observe c s i) := by
  constructor <;> rfl

theorem gated_write_read (enabled : Bool) (memory : Memory) (address : Nat)
    (cell : Cell) (a : Nat) :
    (if enabled then writeMemory memory address cell else memory) a =
      if enabled then if a = address then cell else memory a else memory a := by
  cases enabled <;> rfl

theorem cycle_refines (c : Config) (tick : Nat) (s : State) (i : Input) :
    CycleContract c tick s i (observe c s i) (step c tick s i) := by
  constructor
  · exact observe_refines c s i
  · exact rollback_refines _ _ _ _ _
  · exact rollback_refines _ _ _ _ _
  · constructor
    · intro a
      exact gated_write_read _ _ _ _ _
    · intro a
      exact gated_write_read _ _ _ _ _
    · rfl
    · rfl
  · constructor <;> rfl

/-- An unbounded family of finite-prefix contracts, with no legal-history hypothesis. -/
theorem run_satisfies (c : Config) (startup : Startup) (input : Nat → Input) (n : Nat) :
    CycleContract c n (stateAt c startup input n) (input n)
      (outputAt c startup input n) (stateAt c startup input (n + 1)) := by
  exact cycle_refines c n (stateAt c startup input n) (input n)

theorem run_append (c : Config) (tick : Nat) (s : State) (xs ys : List Input) :
    execute c tick s (xs ++ ys) =
      let first := execute c tick s xs
      let second := execute c (tick + xs.length) first.1 ys
      (second.1, first.2 ++ second.2) := by
  induction xs generalizing tick s with
  | nil => simp [execute]
  | cons x xs ih => simp [execute, ih, Nat.add_comm, Nat.add_left_comm]

theorem run_length (c : Config) (tick : Nat) (s : State) (xs : List Input) :
    (execute c tick s xs).2.length = xs.length := by
  induction xs generalizing tick s with
  | nil => rfl
  | cons x xs ih => simp [execute, ih]

structure WriteEvent where
  tick : Nat
  address : Nat
  word : Nat
  deriving DecidableEq, Repr

/-- Mathematical last-write selection in a newest-first event ledger. -/
def lastWrite (address : Nat) : List WriteEvent → Cell
  | [] => ⟨0, none⟩
  | event :: rest => if event.address = address then
      ⟨event.word, some event.tick⟩ else lastWrite address rest

def dataEvents (c : Config) (startup : Startup) (input : Nat → Input) : Nat → List WriteEvent
  | 0 => []
  | n + 1 =>
    let s := stateAt c startup input n
    if (input n).valid && !(dataFull c s) then
      ⟨n, s.dataWrite.write % dataCapacity c, packedInput c (input n)⟩ ::
        dataEvents c startup input n
    else dataEvents c startup input n

def headerEvents (c : Config) (startup : Startup) (input : Nat → Input) : Nat → List WriteEvent
  | 0 => []
  | n + 1 =>
    let s := stateAt c startup input n
    if !(headerFull c s) && (((input n).valid && (input n).eof) && !(dataFull c s)) then
      ⟨n, s.headerWrite.write % headerCapacity c, (input n).ip % pow2 c.headerWidth⟩ ::
        headerEvents c startup input n
    else headerEvents c startup input n

theorem gated_write_lastWrite (enabled : Bool) (memory : Memory)
    (events : List WriteEvent) (event : WriteEvent) (address : Nat)
    (h : memory address = lastWrite address events) :
    (if enabled then writeMemory memory event.address ⟨event.word, some event.tick⟩
      else memory) address =
      lastWrite address (if enabled then event :: events else events) := by
  cases enabled <;> simp [writeMemory, lastWrite, eq_comm, h]

theorem data_ram_provenance (c : Config) (startup : Startup) (input : Nat → Input)
    (n address : Nat) :
    (stateAt c startup input n).dataMemory address =
      lastWrite address (dataEvents c startup input n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact gated_write_lastWrite
      ((input n).valid && !(dataFull c (stateAt c startup input n)))
      (stateAt c startup input n).dataMemory (dataEvents c startup input n)
      ⟨n, (stateAt c startup input n).dataWrite.write % dataCapacity c,
        packedInput c (input n)⟩ address ih

theorem header_ram_provenance (c : Config) (startup : Startup) (input : Nat → Input)
    (n address : Nat) :
    (stateAt c startup input n).headerMemory address =
      lastWrite address (headerEvents c startup input n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact gated_write_lastWrite
      (!(headerFull c (stateAt c startup input n)) &&
        (((input n).valid && (input n).eof) && !(dataFull c (stateAt c startup input n))))
      (stateAt c startup input n).headerMemory (headerEvents c startup input n)
      ⟨n, (stateAt c startup input n).headerWrite.write % headerCapacity c,
        (input n).ip % pow2 c.headerWidth⟩ address ih

theorem data_output_provenance (c : Config) (startup : Startup) (input : Nat → Input) (n : Nat) :
    (stateAt c startup input (n + 1)).dataOutput =
      lastWrite ((stateAt c startup input n).dataRead % dataCapacity c)
        (dataEvents c startup input n) := by
  exact data_ram_provenance c startup input n _

theorem header_output_provenance (c : Config) (startup : Startup) (input : Nat → Input) (n : Nat) :
    (stateAt c startup input (n + 1)).headerOutput =
      lastWrite ((stateAt c startup input n).headerRead % headerCapacity c)
        (headerEvents c startup input n) := by
  exact header_ram_provenance c startup input n _

theorem data_word_width (c : Config) (s : State) (i : Input) :
    (observe c s i).data < pow2 64 := by
  exact Nat.mod_lt _ (by decide)

theorem status_width (c : Config) (s : State) (i : Input) :
    (observe c s i).status < 16 := by
  simp only [observe]
  generalize headerFull c s = hf
  generalize dataFull c s = df
  generalize headerEmpty c s = he
  generalize s.emptyDelay = de
  cases hf <;> cases df <;> cases he <;> cases de <;> decide

theorem initial_ports (c : Config) (i : Input) :
    (observe c (initial zeroStartup) i).data = 0 ∧
    (observe c (initial zeroStartup) i).ip = 0 ∧
    (observe c (initial zeroStartup) i).valid = true ∧
    (observe c (initial zeroStartup) i).discard = false ∧
    (observe c (initial zeroStartup) i).dataOrigin = none := by
  simp [observe, initial, zeroStartup, dataSignals, pow2]

/-- Full overrides the empty check, even when no write has been committed. -/
theorem full_overrides_uncommitted_empty (c : Config) (s : State)
    (h : dataFull c s = true) : dataEmpty c s = false := by
  simp [dataEmpty, h]

/-- The header read request is independent of ACK and public validity. -/
theorem header_fetch_ignores_ack (c : Config) (s : State) (i j : Input) :
    (headerSignals c s i).advance = (headerSignals c s j).advance := by
  rfl

end Casper.PktBuf
