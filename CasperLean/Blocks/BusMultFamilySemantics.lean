import CasperLean.Blocks.BusMultFamilyConfig
import CasperLean.Core.Ports

/-! A typed interpreter for the generated parallel register stages. This is
neither the historical Netlist.run nor recursive eval. It retains real signal
widths, missing inputs, arithmetic failures, and ghost event identities. -/
namespace Casper.BusMultFamily

abbrev Stream (α : Type) := Nat → Option α

structure Word where
  width : Nat
  bits : Nat
  deriving DecidableEq, Repr

def Word.normalized (w : Word) : Word := ⟨w.width, w.bits % 2 ^ w.width⟩

/-- Source bus_create: the first input occupies the most significant bits. -/
def packWords : List Word → Word
  | [] => ⟨0, 0⟩
  | w :: ws =>
      let rest := packWords ws
      ⟨w.width + rest.width, (w.bits % 2 ^ w.width) * 2 ^ rest.width + rest.bits⟩

def replicateWord (n : Nat) (w : Word) : Word := packWords (List.replicate n w)

theorem packWords_width (ws : List Word) :
    (packWords ws).width = (ws.map Word.width).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [packWords, ih]

/-- Independent arithmetic encoding of an ordered word sequence. -/
def packedBitsSpec : List Word → Nat
  | [] => 0
  | w :: ws => (w.bits % 2 ^ w.width) * 2 ^ (ws.map Word.width).sum + packedBitsSpec ws

def packWordsSpec (ws : List Word) : Word :=
  ⟨(ws.map Word.width).sum, packedBitsSpec ws⟩

theorem packWords_contract (ws : List Word) : packWords ws = packWordsSpec ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [packWords, packWordsSpec, packedBitsSpec, ih]

/-- Numeric replication specification; no Word constructor or bus primitive. -/
def replicaBitsSpec (width bits : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (bits % 2 ^ width) * 2 ^ (n * width) + replicaBitsSpec width bits n

theorem replicateWord_contract (n : Nat) (w : Word) :
    replicateWord n w = ⟨n * w.width, replicaBitsSpec w.width w.bits n⟩ := by
  induction n with
  | zero => simp [replicateWord, packWords, replicaBitsSpec]
  | succ n ih =>
      change Word.mk (w.width + (replicateWord n w).width)
        ((w.bits % 2 ^ w.width) * 2 ^ (replicateWord n w).width + (replicateWord n w).bits) = _
      rw [ih]
      simp [replicaBitsSpec, Nat.add_mul, Nat.add_comm]

theorem packWords_bounded (ws : List Word) :
    (packWords ws).bits < 2 ^ (packWords ws).width := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
      have hw := Nat.mod_lt w.bits (Nat.two_pow_pos w.width)
      have hm := Nat.mul_le_mul_right (2 ^ (packWords ws).width)
        (show w.bits % 2 ^ w.width + 1 ≤ 2 ^ w.width by omega)
      have hp : (w.bits % 2 ^ w.width) * 2 ^ (packWords ws).width + (packWords ws).bits <
          (w.bits % 2 ^ w.width + 1) * 2 ^ (packWords ws).width := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simpa only [packWords, Nat.pow_add] using Nat.lt_of_lt_of_le hp hm

/-- Actual MSB-first slicing; an undersized supplied bus is an explicit model
boundary, rather than silently padding missing source bits with zero. -/
def slice (field : Field) (w : Word) : Option Nat :=
  if field.offset + field.width ≤ w.width then
    some ((w.bits / 2 ^ (w.width - field.offset - field.width)) % 2 ^ field.width)
  else none

theorem packing_roundtrip (w : Word) (ws : List Word) :
    slice ⟨0, w.width, 0, 0⟩ (packWords (w :: ws)) = some (w.bits % 2 ^ w.width) := by
  have hp := Nat.two_pow_pos (packWords ws).width
  have hr := packWords_bounded ws
  have hd : ((w.bits % 2 ^ w.width) * 2 ^ (packWords ws).width + (packWords ws).bits) /
      2 ^ (packWords ws).width = w.bits % 2 ^ w.width := by
    rw [Nat.mul_comm (w.bits % 2 ^ w.width), Nat.mul_add_div hp,
      Nat.div_eq_of_lt hr, Nat.add_zero]
  simp [slice, packWords, hd, Nat.add_sub_cancel_left]

structure Packet (α : Type) where
  origin : Nat
  value : α
  deriving DecidableEq, Repr

def Packet.map (f : α → β) (p : Packet α) : Packet β := ⟨p.origin, f p.value⟩

def mapStream (f : α → β) (input : Stream α) : Stream β := fun t => (input t).map f

/-- A bank of simultaneous free-running registers, with unobserved initial
contents. There is no enable/reset port on this family. -/
def registers (input : Stream α) : Nat → Stream α
  | 0 => input
  | d + 1 => fun t => match t with
      | 0 => none
      | t + 1 => registers input d t

theorem registers_clock (input : Stream α) (d t : Nat) :
    registers input d t = if d ≤ t then input (t - d) else none := by
  induction d generalizing t with
  | zero => simp [registers]
  | succ d ih => cases t <;> simp [registers, ih, Nat.succ_le_succ_iff]

theorem registers_map (f : α → β) (input : Stream α) (d : Nat) :
    registers (mapStream f input) d = mapStream f (registers input d) := by
  funext t
  simp only [mapStream, registers_clock]
  split <;> rfl

theorem registers_compose (input : Stream α) (a b : Nat) :
    registers (registers input a) b = registers input (a + b) := by
  funext t
  simp only [registers_clock]
  by_cases hb : b ≤ t
  · by_cases ha : a ≤ t - b
    · simp [hb, ha, show a + b ≤ t by omega, Nat.sub_sub, Nat.add_comm]
    · simp [hb, ha, show ¬a + b ≤ t by omega]
  · simp [hb, show ¬a + b ≤ t by omega]

def bankState (input : Stream α) (depth t : Nat) : List (Option α) :=
  (List.range depth).map fun k => registers input (k + 1) t

theorem bankState_shape (input : Stream α) (depth t : Nat) :
    (bankState input depth t).length = depth := by simp [bankState]
theorem bank_initial (input : Stream α) (d : Nat) : registers input (d + 1) 0 = none := rfl
theorem bank_step (input : Stream α) (d t : Nat) :
    registers input (d + 1) (t + 1) = registers input d t := rfl

inductive EvalError where
  | inputTooNarrow (bus : String) (lane : Nat) (required available : Nat)
  | arithmetic (lane : Nat) (reason : Casper.CmultFamily.ArithmeticError)
  deriving DecidableEq, Repr

def mapResult (f : α → β) : Except EvalError α → Except EvalError β
  | .error e => .error e
  | .ok a => .ok (f a)

def bindResult (x : Except EvalError α) (f : α → Except EvalError β) : Except EvalError β :=
  match x with
  | .error e => .error e
  | .ok a => f a

def liftArithmetic (lane : Nat) : LaneResult → Except EvalError Nat
  | .error e => .error (.arithmetic lane e)
  | .ok n => .ok n

structure Inputs where
  a : Stream Word
  b : Stream Word
  misc : Stream Nat

def inputFrames (input : Inputs) : Stream (Packet (Word × Word)) := fun t => do
  let a ← input.a t
  let b ← input.b t
  pure ⟨t, (a, b)⟩

def replicateFrame (r : Resolved) (input : Word × Word) : Word × Word :=
  (replicateWord r.replicationA input.1, replicateWord r.replicationB input.2)

def extractLane (lane : Lane) (input : Word × Word) : Except EvalError (Nat × Nat) := do
  let a ← optionResult (slice lane.fieldA input.1)
    (.inputTooNarrow "a" lane.index (lane.fieldA.offset + lane.fieldA.width) input.1.width)
  let b ← optionResult (slice lane.fieldB input.2)
    (.inputTooNarrow "b" lane.index (lane.fieldB.offset + lane.fieldB.width) input.2.width)
  pure (a, b)

def extractFrame (r : Resolved) (input : Word × Word) : List (Except EvalError (Nat × Nat)) :=
  r.lanes.map (fun lane => extractLane lane input)

/-- The static lane vector is carried alongside values at every stage. -/
def mapLanes (f : Lane → α → β) (lanes : List Lane) (xs : List α) : List β :=
  (lanes.zip xs).map fun pair => f pair.1 pair.2

def multiplyFrame (r : Resolved) : List (Except EvalError (Nat × Nat)) →
    List (Except EvalError LaneProducts) :=
  mapLanes (fun lane => mapResult (fun words : Nat × Nat => productStage lane.format words.1 words.2)) r.lanes
def addFrame (r : Resolved) : List (Except EvalError LaneProducts) → List (Except EvalError LaneSums) :=
  mapLanes (fun lane => mapResult (sumStage lane.format)) r.lanes
def convertFrame (r : Resolved) : List (Except EvalError LaneSums) → List (Except EvalError Nat) :=
  mapLanes (fun lane x => bindResult x (fun sums => liftArithmetic lane.index
    (convertStage lane.format sums))) r.lanes

def collectWords : List (Lane × Except EvalError Nat) → Except EvalError (List Word)
  | [] => .ok []
  | (lane, x) :: xs => do
      let bits ← x
      let rest ← collectWords xs
      pure (⟨lane.format.outputWidth, bits⟩ :: rest)

def packFrame (r : Resolved) (values : List (Except EvalError Nat)) : Except EvalError Word :=
  mapResult packWords (collectWords (r.lanes.zip values))

/-- Six generated stage banks are executed independently. Parallel products
have the same configured latency, as do the complex sums and conversions. -/
def executeData (r : Resolved) (input : Inputs) : Stream (Packet (Except EvalError Word)) :=
  let replicated := registers (mapStream (Packet.map (replicateFrame r)) (inputFrames input)) r.replicaDelay
  let extracted := registers (mapStream (Packet.map (extractFrame r)) replicated) r.inputDelay
  let multiplied := registers (mapStream (Packet.map (multiplyFrame r)) extracted) r.multDelay
  let piped := registers multiplied r.extraDelay
  let added := registers (mapStream (Packet.map (addFrame r)) piped) r.addDelay
  let converted := registers (mapStream (Packet.map (convertFrame r)) added) r.convertDelay
  mapStream (Packet.map (packFrame r)) converted

/-- Independent lane arithmetic uses the closed numerical specification, not
productStage, sumStage, convertStage, or executeData. -/
def fieldSpec (copies : Nat) (field : Field) (input : Word) : Option Nat :=
  if field.offset + field.width ≤ copies * input.width then
    some ((replicaBitsSpec input.width input.bits copies /
      2 ^ (copies * input.width - field.offset - field.width)) % 2 ^ field.width)
  else none

theorem field_replica_contract (copies : Nat) (field : Field) (input : Word) :
    slice field (replicateWord copies input) = fieldSpec copies field input := by
  rw [replicateWord_contract]
  rfl

def laneWordsSpec (r : Resolved) (lane : Lane) (input : Word × Word) :
    Except EvalError (Nat × Nat) := do
  let a ← optionResult (fieldSpec r.replicationA lane.fieldA input.1)
    (.inputTooNarrow "a" lane.index (lane.fieldA.offset + lane.fieldA.width)
      (r.replicationA * input.1.width))
  let b ← optionResult (fieldSpec r.replicationB lane.fieldB input.2)
    (.inputTooNarrow "b" lane.index (lane.fieldB.offset + lane.fieldB.width)
      (r.replicationB * input.2.width))
  pure (a, b)

theorem routed_input_contract (r : Resolved) (lane : Lane) (input : Word × Word) :
    extractLane lane (replicateFrame r input) = laneWordsSpec r lane input := by
  simp only [extractLane, replicateFrame, replicateWord_contract, laneWordsSpec, fieldSpec, slice]

def laneSpec (r : Resolved) (lane : Lane) (input : Word × Word) : Except EvalError Nat := do
  let words ← laneWordsSpec r lane input
  liftArithmetic lane.index (arithmeticSpec lane.format words.1 words.2)

def busSpec (r : Resolved) (input : Word × Word) : Except EvalError Word :=
  mapResult packWordsSpec (collectWords (r.lanes.map fun lane => (lane, laneSpec r lane input)))

def origin (r : Resolved) (t : Nat) : Option Nat :=
  if r.dataDelay ≤ t then some (t - r.dataDelay) else none

def dataSpec (r : Resolved) (input : Inputs) (t : Nat) :
    Option (Packet (Except EvalError Word)) := do
  let event ← origin r t
  let a ← input.a event
  let b ← input.b event
  pure ⟨event, busSpec r (a, b)⟩

theorem mapLanes_map (lanes : List Lane) (f : Lane → α) (g : Lane → α → β) :
    mapLanes g lanes (lanes.map f) = lanes.map (fun lane => g lane (f lane)) := by
  induction lanes with
  | nil => rfl
  | cons lane lanes ih =>
      change g lane (f lane) :: mapLanes g lanes (lanes.map f) =
        g lane (f lane) :: lanes.map (fun lane => g lane (f lane))
      exact congrArg (List.cons (g lane (f lane))) ih

theorem zip_map_same (lanes : List Lane) (f : Lane → α) :
    lanes.zip (lanes.map f) = lanes.map (fun lane => (lane, f lane)) := by
  induction lanes with
  | nil => rfl
  | cons lane lanes ih => simp [ih]

theorem lane_arithmetic_contract (lane : Lane) (input : Word × Word) :
    bindResult (mapResult (sumStage lane.format)
      (mapResult (fun words => productStage lane.format words.1 words.2) (extractLane lane input)))
      (fun sums => liftArithmetic lane.index (convertStage lane.format sums)) =
    (do let words ← extractLane lane input
        liftArithmetic lane.index (arithmeticSpec lane.format words.1 words.2)) := by
  cases h : extractLane lane input with
  | error e => rfl
  | ok words =>
      change liftArithmetic lane.index
        (convertStage lane.format (sumStage lane.format (productStage lane.format words.1 words.2))) =
        liftArithmetic lane.index (arithmeticSpec lane.format words.1 words.2)
      rw [arithmetic_composition]

theorem frame_arithmetic_contract (r : Resolved) (input : Word × Word) :
    packFrame r (convertFrame r (addFrame r (multiplyFrame r (extractFrame r
      (replicateFrame r input))))) = busSpec r input := by
  simp only [extractFrame, multiplyFrame, addFrame, convertFrame, mapLanes_map,
    packFrame, zip_map_same]
  simp only [lane_arithmetic_contract]
  simp only [busSpec, laneSpec, routed_input_contract,
    show packWords = packWordsSpec from funext packWords_contract]

theorem mapStream_compose (f : β → γ) (g : α → β) (input : Stream α) :
    mapStream f (mapStream g input) = mapStream (fun x => f (g x)) input := by
  funext t
  simp [mapStream, Option.map_map, Function.comp_def]

theorem executeData_contract (r : Resolved) (input : Inputs) (t : Nat) :
    executeData r input t = dataSpec r input t := by
  simp only [executeData, registers_map, registers_compose, mapStream_compose]
  simp only [mapStream, registers_clock, inputFrames, dataSpec, origin, Resolved.dataDelay]
  split
  · rename_i h
    simp [Packet.map, frame_arithmetic_contract, Option.map_bind,
      Function.comp_def, h]
  · rename_i h
    simp [h]

def executeMisc (r : Resolved) (input : Inputs) (t : Nat) : Option (Option Nat) :=
  r.miscDelay.map fun d => registers input.misc d t

/-- `none` is no public misc port; `some none` is an existing port with
unobserved startup or absent input, not a validity bit or physical HDL X. -/
def miscSpec (r : Resolved) (input : Inputs) (t : Nat) : Option (Option Nat) :=
  r.miscDelay.map fun d => if d ≤ t then input.misc (t - d) else none

structure Observation where
  data : Option (Packet (Except EvalError Word))
  misc : Option (Option Nat)

def execute (r : Resolved) (input : Inputs) (t : Nat) : Observation :=
  ⟨executeData r input t, executeMisc r input t⟩

theorem complete_contract (r : Resolved) (input : Inputs) (t : Nat) :
    execute r input t = ⟨dataSpec r input t, miscSpec r input t⟩ := by
  simp [execute, executeData_contract, executeMisc, miscSpec, registers_clock]

inductive FamilyObservation where
  | rejected (issue : Issue)
  | empty
  | running (observation : Observation)

def evaluateFamily (p : Params) (input : Inputs) (t : Nat) : FamilyObservation :=
  match resolve p with
  | .error e => .rejected e
  | .ok none => .empty
  | .ok (some r) => .running (execute r input t)

theorem family_contract (p : Params) (input : Inputs) (t : Nat) :
    evaluateFamily p input t =
      match resolve p with
      | .error e => .rejected e
      | .ok none => .empty
      | .ok (some r) => .running ⟨dataSpec r input t, miscSpec r input t⟩ := by
  unfold evaluateFamily
  cases resolve p with
  | error e => rfl
  | ok r => cases r <;> simp only [complete_contract]

def run (r : Resolved) (input : Inputs) (length : Nat) : List Observation :=
  (List.range length).map (execute r input)

theorem run_contract (r : Resolved) (input : Inputs) (length : Nat) :
    run r input length = (List.range length).map fun t =>
      Observation.mk (dataSpec r input t) (miscSpec r input t) := by
  unfold run
  congr 1
  funext t
  exact complete_contract r input t

theorem run_shape (r : Resolved) (input : Inputs) (length : Nat) :
    (run r input length).length = length := by simp [run]

theorem take_map (f : α → β) (xs : List α) (n : Nat) :
    (xs.map f).take n = (xs.take n).map f := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
          change f x :: (xs.map f).take n = f x :: (xs.take n).map f
          exact congrArg (List.cons (f x)) (ih xs)

theorem prefix_consistency (r : Resolved) (input : Inputs) (n m : Nat) (h : n ≤ m) :
    (run r input m).take n = run r input n := by
  simp only [run, take_map, List.take_range, Nat.min_eq_left h]

theorem delivery (r : Resolved) (input : Inputs) (event : Nat) :
    executeData r input (event + r.dataDelay) = (do
      let a ← input.a event
      let b ← input.b event
      pure ⟨event, busSpec r (a, b)⟩) := by
  rw [executeData_contract]
  simp [dataSpec, origin]

theorem output_identity (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet (Except EvalError Word)) (h : executeData r input t = some packet) :
    packet.origin + r.dataDelay = t := by
  rw [executeData_contract] at h
  unfold dataSpec origin at h
  split at h
  · rename_i hd
    cases ha : input.a (t - r.dataDelay) <;>
      cases hb : input.b (t - r.dataDelay) <;>
      simp [ha, hb] at h
    cases h
    change (t - r.dataDelay) + r.dataDelay = t
    omega
  · simp at h

theorem no_loss_no_reordering (r : Resolved) (a b : Nat) :
    origin r (a + r.dataDelay) = some a ∧
    (a < b ↔ a + r.dataDelay < b + r.dataDelay) := by
  simp [origin]

theorem no_duplicate_origin (r : Resolved) (input : Inputs) (t u : Nat)
    (p q : Packet (Except EvalError Word))
    (hp : executeData r input t = some p) (hq : executeData r input u = some q)
    (hsame : p.origin = q.origin) : t = u := by
  have ht := output_identity r input t p hp
  have hu := output_identity r input u q hq
  omega

/-- Ordering is stated for actual output packets, rather than only the
closed clock-to-origin map. Equal payloads do not affect this relation. -/
theorem output_ordering (r : Resolved) (input : Inputs) (t u : Nat)
    (p q : Packet (Except EvalError Word))
    (hp : executeData r input t = some p) (hq : executeData r input u = some q) :
    p.origin < q.origin ↔ t < u := by
  have ht := output_identity r input t p hp
  have hu := output_identity r input u q hq
  omega

/-- A source event produces exactly one observed result when both data inputs
are present. Numerical errors remain explicit result values. -/
theorem delivery_presence (r : Resolved) (input : Inputs) (event : Nat) :
    (∃ packet, executeData r input (event + r.dataDelay) = some packet) ↔
      input.a event ≠ none ∧ input.b event ≠ none := by
  rw [delivery]
  cases ha : input.a event <;> cases hb : input.b event <;> simp

/-- Once one data input stops, no later paired event appears after the exact
pipeline drain interval. The other input history is unrestricted. -/
theorem drain_absent (r : Resolved) (input : Inputs) (stop t : Nat)
    (stopped : ∀ event, stop ≤ event → input.a event = none)
    (elapsed : stop + r.dataDelay ≤ t) : executeData r input t = none := by
  rw [executeData_contract]
  have depth : r.dataDelay ≤ t := by omega
  have absent := stopped (t - r.dataDelay) (by omega)
  simp [dataSpec, origin, depth, absent]

theorem startup_absent (r : Resolved) (input : Inputs) (t : Nat) (h : t < r.dataDelay) :
    executeData r input t = none := by
  rw [executeData_contract]
  simp [dataSpec, origin, show ¬r.dataDelay ≤ t by omega]

theorem productive_stream (r : Resolved) (a b : Word) (event : Nat) :
    executeData r ⟨fun _ => some a, fun _ => some b, fun _ => some 0⟩
      (event + r.dataDelay) = some ⟨event, busSpec r (a, b)⟩ := by
  simp [delivery]

theorem misc_delivery (r : Resolved) (input : Inputs) (d event : Nat)
    (h : r.miscDelay = some d) :
    executeMisc r input (event + d) = some (input.misc event) := by
  simp [executeMisc, h, registers_clock]

/-- Universal sideband alignment at the event level (CASPER-088, CASPER-247,
CASPER-384 fixed): for every resolved `bus_mult` circuit with `misc = true`,
the sideband observation arrives at the exact same clock `event + r.dataDelay`
as the corresponding data product. -/
theorem misc_data_event_aligned (p : Params) (r : Resolved)
    (hr : resolve p = .ok (some r)) (hm : p.misc = true)
    (input : Inputs) (event : Nat) :
    executeMisc r input (event + r.dataDelay) = some (input.misc event) :=
  misc_delivery r input r.dataDelay event (misc_aligned_with_data p r hr hm)

theorem no_extra_control_ports (r : Resolved) :
    r.inputPorts = (if r.parameters.misc then ["a", "b", "misci"] else ["a", "b"]) ∧
    r.outputPorts = (if r.parameters.misc then ["a*b", "misco"] else ["a*b"]) := by
  exact ⟨rfl, rfl⟩

end Casper.BusMultFamily

namespace Casper.BusMultFamily
namespace Simulink
open Casper.Simulink Casper.HW

variable (r : Resolved) (miscTy : Ty)

def sourceWidth (fields : List Field) (copies : Nat) : Nat :=
  ceilDiv (fields.map Field.width).sum copies

def inputs : Ports :=
  join (single (packed (sourceWidth r.fieldsA r.replicationA)))
    (join (single (packed (sourceWidth r.fieldsB r.replicationB)))
      (bus (Fin r.parameters.misc.toNat) miscTy))

def outputs : Ports :=
  join (single (packed (r.lanes.map (·.format.outputWidth)).sum))
    (bus (Fin r.parameters.misc.toNat) miscTy)

def encode (x : Casper.Simulink.Stream (inputs r miscTy)) : Inputs :=
  ⟨fun t => some ⟨sourceWidth r.fieldsA r.replicationA, ((x t).data (.inl ())).toNat⟩,
   fun t => some ⟨sourceWidth r.fieldsB r.replicationB, ((x t).data (.inr (.inl ()))).toNat⟩,
   fun t => if h : 0 < r.parameters.misc.toNat then
     some ((x t).data (.inr (.inr ⟨0, h⟩))).toNat else none⟩

/-- An unfilled stage or arithmetic failure has zero data bits. -/
def decode (x : Casper.Simulink.Stream (inputs r miscTy)) (y : Observation) :
    PortFrame (outputs r miscTy) :=
  let data := (y.data.bind fun p => p.value.toOption.map Word.bits).getD 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun _ => data) (fun _ => y.misc.join.getD 0) i),
    (y.data.map fun p => pulses x p.origin).getD false⟩

def block : SimulinkBlock (inputs r miscTy) (outputs r miscTy) :=
  ⟨fun x t => decode r miscTy x (execute r (encode r miscTy x) t)⟩

theorem spec :
    Spec (block r miscTy) (fun x t =>
      let ins := encode r miscTy x
      decode r miscTy x ⟨dataSpec r ins t, miscSpec r ins t⟩) := by
  intro x
  funext t
  exact congrArg (decode r miscTy x) (complete_contract r _ t)

theorem sync : SyncContract (block r miscTy) r.dataDelay := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec r miscTy x]
  funext t
  change ((dataSpec r (encode r miscTy x) t).map fun p => pulses x p.origin).getD false = _
  unfold dataSpec origin shift
  split <;> rfl

end Simulink
end Casper.BusMultFamily
