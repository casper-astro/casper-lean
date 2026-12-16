import CasperLean.Blocks.ParallelToSerialConverterPacking

/-!
# Inherited pin width and metadata

The source does not insert an Assert on `pin_width`. For a wider actual pin,
every generated Slice still reads only its configured range. This module runs
the same generated graph directly on an arbitrary-width raw pin and proves its
equivalence to the nominal family after truncating to the low configured bits.
Signedness and binary point are inherited input metadata; Slice ignores them
and produces unsigned bp=0 words. A too-narrow pin is explicitly classified as
an out-of-bounds slice request, not silently accepted as a physical zero fill.
-/

namespace Casper.ParallelToSerial

structure RawInput (p : Nat) where
  pin : BitVec p
  ld : Bool
  shift : Bool
  signed : Bool := false
  binaryPoint : Int := 0
  boolean : Bool := false
  deriving DecidableEq, Repr

def normalizeRaw {p : Nat} (n w : Nat) (input : RawInput p) : Input n w :=
  ⟨input.pin.setWidth (n * w), input.ld, input.shift⟩

def ControlWire.readRaw {p : Nat} (wire : ControlWire) (input : RawInput p) : Bool :=
  match wire with
  | .ld => input.ld
  | .shift => input.shift
  | .either => input.ld || input.shift
  | .disabled => false

def executeRawChild {p n w : Nat} (node : ChildNode n w) (state : State n w)
    (input : RawInput p) (i : Fin n) : BitVec w :=
  let sliced := BitVec.ofNat w (input.pin.toNat / 2 ^ node.bit0)
  let selected := mux (node.select.readRaw input) (node.previous.read state) sliced
  register (node.enable.readRaw input) (state i) selected

def rawGraphStep {p n w : Nat} (graph : SourceGraph n w) (state : State n w)
    (input : RawInput p) : State n w :=
  fun i => executeRawChild (graph.children i) state input i

def rawGraphRun {p n w : Nat} (graph : SourceGraph n w)
    (inputs : Nat → RawInput p) : Nat → State n w
  | 0 => fun i => (graph.children i).init
  | t + 1 => rawGraphStep graph (rawGraphRun graph inputs t) (inputs t)

def rawGraphOutput {p n w : Nat} (graph : SourceGraph n w)
    (inputs : Nat → RawInput p) (t : Nat) : Option (BitVec w) :=
  graph.output.map (rawGraphRun graph inputs t)

inductive PinError where
  | outOfBoundsSlice (required actual : Nat)
  deriving DecidableEq, Repr

/-- Checked public entry for an inherited pin type. The error class records
model slice legality, not a claim about the vendor's exception text or order. -/
def checkedRawOutput (o : ChunkOrder) {p : Nat} (n w : Nat) (inputs : Nat → RawInput p) (t : Nat) :
    Except PinError (Option (BitVec w)) :=
  if n * w ≤ p then .ok (rawGraphOutput (generatedGraph o n w) inputs t)
  else .error (.outOfBoundsSlice (n * w) p)

/-- The actual source slice bounds, including the zero-stage empty case. -/
theorem all_slices_in_bounds_iff (p n w : Nat) :
    (∀ i : Fin n, i.val * w + w ≤ p) ↔ n * w ≤ p := by
  constructor
  · intro h
    by_cases hn : 0 < n
    · have hb := h ⟨n - 1, by omega⟩
      have heq : n - 1 + 1 = n := by omega
      simpa only [← Nat.succ_mul, Nat.succ_eq_add_one, heq] using hb
    · have hz : n = 0 := by omega
      simp [hz]
  · intro h i
    have hi := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)
    exact Nat.le_trans (by simpa [Nat.succ_mul] using hi) h

theorem generated_bounds_iff (o : ChunkOrder) (p n w : Nat) :
    (∀ i : Fin n, ((generatedGraph o n w).children i).bit0 + w ≤ p) ↔ n * w ≤ p := by
  rw [← all_slices_in_bounds_iff]
  constructor
  · intro h i
    have hj := h ⟨stageLane o n i.val, stageLane_lt o i.isLt⟩
    have hi : stageLane o n (stageLane o n i.val) = i.val := by
      cases o <;> simp only [stageLane] <;> omega
    simpa only [generatedGraph, hi] using hj
  · intro h i
    exact h ⟨_, stageLane_lt o i.isLt⟩

theorem raw_generated_step (o : ChunkOrder) {p n w : Nat} (state : State n w) (input : RawInput p) :
    rawGraphStep (generatedGraph o n w) state input =
      graphStep (generatedGraph o n w) state (normalizeRaw n w input) := by
  funext i
  simp only [rawGraphStep, graphStep, executeRawChild, executeChild, generatedGraph,
    ControlWire.readRaw, ControlWire.read, normalizeRaw]
  rw [slice_truncate input.pin _ (stageLane_lt o i.isLt)]
  rfl

/-- Direct arbitrary-width graph execution refines the nominal bitvector runner.
This is a real interpreter bridge, proved from child wiring and slice extraction. -/
theorem raw_generated_run (o : ChunkOrder) {p n w : Nat} (inputs : Nat → RawInput p) (t : Nat) :
    rawGraphRun (generatedGraph o n w) inputs t =
      run o (fun k => normalizeRaw n w (inputs k)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rawGraphRun, ih, raw_generated_step, generated_step, run_successor]

theorem raw_generated_output (o : ChunkOrder) {p n w : Nat} (inputs : Nat → RawInput p) (t : Nat) :
    rawGraphOutput (generatedGraph o n w) inputs t =
      output o (fun k => normalizeRaw n w (inputs k)) t := by
  unfold rawGraphOutput
  rw [raw_generated_run]
  simp only [generatedGraph, output]
  split <;> rfl

/-- Complete public contract for every legal inherited pin width, every payload,
and arbitrary control histories. Surplus upper pin bits are discarded. -/
theorem checked_raw_contract (o : ChunkOrder) {p n w : Nat} (hp : n * w ≤ p) (hn : 0 < n)
    (inputs : Nat → RawInput p) (t : Nat) :
    checkedRawOutput o n w inputs t = .ok
      (some (wordSpec o (fun k => normalizeRaw n w (inputs k)) t ⟨n - 1, by omega⟩)) := by
  rw [checkedRawOutput, ite_eq_left hp, raw_generated_output, output_contract o hn]

theorem checked_raw_narrow (o : ChunkOrder) {p n w : Nat} (hp : p < n * w)
    (inputs : Nat → RawInput p) (t : Nat) :
    checkedRawOutput o n w inputs t = .error (.outOfBoundsSlice (n * w) p) := by
  simp [checkedRawOutput, Nat.not_le.mpr hp]

theorem checked_raw_empty (o : ChunkOrder) {p w : Nat} (inputs : Nat → RawInput p) (t : Nat) :
    checkedRawOutput o 0 w inputs t = .ok none := by
  simp [checkedRawOutput, raw_generated_output, output_empty]

/-- The slice ignores inherited sign, binary point and Boolean metadata. -/
theorem normalize_metadata_irrelevant {p n w : Nat} (input : RawInput p)
    (signed boolean : Bool) (bp : Int) :
    normalizeRaw n w { input with signed := signed, binaryPoint := bp, boolean := boolean } =
      normalizeRaw n w input := rfl

/-- Equality of the low configured bits and controls determines the entire
state and output, irrespective of surplus upper bits or inherited metadata. -/
theorem raw_high_bits_irrelevant (o : ChunkOrder) {p q n w : Nat}
    (left : Nat → RawInput p) (right : Nat → RawInput q)
    (h : ∀ t, normalizeRaw n w (left t) = normalizeRaw n w (right t)) (t : Nat) :
    rawGraphRun (generatedGraph o n w) left t = rawGraphRun (generatedGraph o n w) right t ∧
    rawGraphOutput (generatedGraph o n w) left t = rawGraphOutput (generatedGraph o n w) right t := by
  have heq : (fun k => normalizeRaw n w (left k)) =
      (fun k => normalizeRaw n w (right k)) := funext h
  simp only [raw_generated_run, raw_generated_output, heq, and_self]

/-- Input-side service delivers each configured source slice through the actual
inherited-width graph runner. The payload is stated directly in terms of the
original raw pin; no output observation is an assumption. -/
theorem raw_service_delivery (o : ChunkOrder) {p n w : Nat} {inputs : Nat → RawInput p}
    {clock : Nat}
    (service : ServiceSchedule (fun k => normalizeRaw n w (inputs k)) clock)
    (j : Nat) (hj : j < n) :
    rawGraphOutput (generatedGraph o n w) inputs (clock + 1 + service.elapsed j) =
      some (BitVec.ofNat w ((inputs clock).pin.toNat / 2 ^ ((serialLane o n j) * w))) := by
  rw [raw_generated_output, service_word_delivery o service j hj]
  have h := slice_truncate (n := n) (w := w) (inputs clock).pin _ (serialLane_lt o hj)
  exact congrArg some h.symm

/-- The checked public entry has the same productive delivery behavior whenever
the inherited pin contains every configured slice. -/
theorem checked_raw_service_delivery (o : ChunkOrder) {p n w : Nat} (hp : n * w ≤ p)
    {inputs : Nat → RawInput p} {clock : Nat}
    (service : ServiceSchedule (fun k => normalizeRaw n w (inputs k)) clock)
    (j : Nat) (hj : j < n) :
    checkedRawOutput o n w inputs (clock + 1 + service.elapsed j) =
      .ok (some (BitVec.ofNat w ((inputs clock).pin.toNat / 2 ^ ((serialLane o n j) * w)))) := by
  rw [checkedRawOutput, ite_eq_left hp, raw_service_delivery o service j hj]

/-- Reassembling serviced outputs of the actual inherited-width interpreter
recovers all configured low bits exactly. Surplus upper bits are intentionally
outside the serialized range, as established by the source slice bounds. -/
theorem raw_service_reconstruction (o : ChunkOrder) {p n w : Nat} {inputs : Nat → RawInput p}
    {clock : Nat}
    (service : ServiceSchedule (fun k => normalizeRaw n w (inputs k)) clock) :
    reassemble o n w (fun j =>
      (rawGraphOutput (generatedGraph o n w) inputs
        (clock + 1 + service.elapsed j)).getD 0) = (inputs clock).pin.setWidth (n * w) := by
  simp only [raw_generated_output]
  exact service_reconstruction o service

/-- From typed arguments on a miss through the installed graph to actual
inherited-width words. The service premises concern input pins alone. -/
theorem rebuilt_frame (args : Arguments) (hash : HashKey) (old : Editor)
    (lib filler : Bool) {o : ChunkOrder} {p n w : Nat}
    (h : Accepted true args ⟨o, n, w⟩) (miss : sameStateExact hash old.cache args = false)
    (hp : n * w ≤ p) {inputs : Nat → RawInput p} {clock : Nat}
    (service : ServiceSchedule (fun k => normalizeRaw n w (inputs k)) clock) :
    let g := generatedGraph o n w
    let installed := (edit true args hash old lib filler false).editor
    installed.drawing = some ⟨generatedNodes g, generatedWires g, o.label⟩ ∧
    installed.cache = saveState hash lib args ∧
    (∀ j, j < n → checkedRawOutput o n w inputs (clock + 1 + service.elapsed j) =
      .ok (some (BitVec.ofNat w ((inputs clock).pin.toNat /
        2 ^ ((if o = .lsb then j else n - 1 - j) * w))))) ∧
    reassemble o n w (fun j =>
      (rawGraphOutput g inputs (clock + 1 + service.elapsed j)).getD 0)
        = (inputs clock).pin.setWidth (n * w) := by
  have rebuilt := (rebuild_contract args hash old lib filler _ h miss).1
  dsimp only
  rw [rebuilt]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro j hj
    rw [checked_raw_service_delivery o hp service j hj]
    cases o <;> rfl
  · exact raw_service_reconstruction o service

end Casper.ParallelToSerial
