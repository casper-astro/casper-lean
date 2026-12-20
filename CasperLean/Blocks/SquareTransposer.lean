import CasperLean.Blocks.SquareTransposerConfig
import CasperLean.Blocks.SquareTransposerHistory
import CasperLean.Blocks.SquareTransposerCounter
import CasperLean.Blocks.SquareTransposerBarrel

/-!
# Executable square-transposer circuit and independent public history contract

`runAt` executes the source-shaped front registers, down counter, individually
registered barrel mux stages, back registers and sidebands. `sourceOrigin`
instead selects original input events by enumerating enabled clock histories.
No implementation function appears in that specification.

The interpreter is a represented circuit, not `Netlist.run` or recursive `eval`.
All payloads use one arbitrary type: a word can carry its exact bits, signedness,
binary point, real/complex representation and metadata without arithmetic.
`initial` is an explicit unwritten-register value. None is an optional model
value when chosen by a client, not a physical voltage or the dvalid signal.
-/

namespace Casper.Blocks.SquareTransposer

structure CircuitInput (α : Type u) where
  data : Nat → Nat → α
  sync : Nat → Bool
  enable : Nat → Bool

structure CircuitOutput (α : Type u) (n : Nat) where
  data : Fin (laneCount n) → α
  sync : Bool
  valid : Option Bool

/-- With async disabled every clock services the front delays and counter. -/
def inputService (async : Bool) (input : CircuitInput α) : Nat → Bool :=
  if async then input.enable else fun _ => true

/-- Clock-only delayed service specification; no circuit evaluator is used. -/
def outputService (n : Nat) (enable : Nat → Bool) (t : Nat) : Bool :=
  if t < n then false else enable (t - n)

/-- Synchronous back delays have no enable port and clock even during startup. -/
def backService (n : Nat) (async : Bool) (enable : Nat → Bool) (t : Nat) : Bool :=
  if async then outputService n enable t else true

/-- The source's reversed front wiring and independent lane delays. -/
def frontPacket (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) : BarrelPacket α :=
  { selector := counterRun (laneCount n) (inputService async input) input.sync t
    sync := input.sync t && inputService async input t
    enable := inputService async input t
    data := fun r =>
      let q := negResidue (laneCount n) r
      registerOutput q initial (inputService async input) (fun s => input.data s q) t }

def barrelTrace (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) : BarrelPacket α :=
  barrelPipeline (laneCount n) initial n (frontPacket n async initial input) t

def backEnable (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) : Bool :=
  if async then (barrelTrace n async initial input t).enable else true

/-- Public populated-circuit runner. Source resolution calls this only for n>0. -/
def runAt (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) : CircuitOutput α n :=
  { data := fun o => registerOutput (laneCount n - 1 - o.val) initial
      (backEnable n async initial input)
      (fun s => (barrelTrace n async initial input s).data o.val) t
    sync := backEnable n async initial input t && registerOutput (laneCount n - 1) false
      (backEnable n async initial input)
      (fun s => (barrelTrace n async initial input s).sync) t
    valid := if async then some (barrelTrace n async initial input t).enable else none }

/-- Exact original clock/lane identity. Positive delays select prior enabled
events; the barrel consumes physical clocks; reset changes only counter phase. -/
def sourceOrigin (n : Nat) (async : Bool) (enable reset : Nat → Bool) (t o : Nat) : Option (Nat × Nat) :=
  (previousClock (laneCount n - 1 - o) (backService n async enable) t).bind fun b =>
    if b < n then none else
      let a := b - n
      let phase := negResidue (laneCount n) (epochCount enable reset a)
      let q := negResidue (laneCount n) (o + phase)
      (previousClock q enable a).map fun s => (s, q)

def contractSync (n : Nat) (async : Bool) (enable reset : Nat → Bool) (t : Nat) : Bool :=
  backService n async enable t &&
  ((previousClock (laneCount n - 1) (backService n async enable) t).map
    (fun b => if b < n then false else reset (b - n) && enable (b - n))).getD false

def contractAt (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) : CircuitOutput α n :=
  { data := fun o =>
      ((sourceOrigin n async (inputService async input) input.sync t o.val).map
        (fun p => input.data p.1 p.2)).getD initial
    sync := contractSync n async (inputService async input) input.sync t
    valid := if async then some (outputService n (inputService async input) t) else none }

theorem barrelTrace_enable (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (barrelTrace n async initial input t).enable = outputService n (inputService async input) t := by
  exact barrelPipeline_enable (laneCount n) n initial (frontPacket n async initial input) t

theorem barrelTrace_sync (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (barrelTrace n async initial input t).sync =
      if t < n then false else input.sync (t - n) && inputService async input (t - n) := by
  exact barrelPipeline_sync (laneCount n) n initial (frontPacket n async initial input) t

theorem backEnable_history (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    backEnable n async initial input t = backService n async (inputService async input) t := by
  simp [backEnable, backService, barrelTrace_enable]

theorem backEnable_function (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) :
    backEnable n async initial input = backService n async (inputService async input) :=
  funext (backEnable_history n async initial input)

theorem barrelTrace_data (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (o : Fin (laneCount n)) :
    (barrelTrace n async initial input t).data o.val =
      if t < n then initial else
        let a := t - n
        let q := negResidue (laneCount n)
          (o.val + negResidue (laneCount n) (epochCount (inputService async input) input.sync a))
        registerOutput q initial (inputService async input) (fun s => input.data s q) a := by
  unfold barrelTrace
  rw [barrelPipeline_data (laneCount_pos n) n initial _ t o.isLt]
  by_cases ht : t < n
  · simp [ht]
  · simp only [ht, ↓reduceIte, frontPacket]
    have hbounded := counterRun_bounded (laneCount_pos n) (inputService async input) input.sync (t - n)
    change counterRun (laneCount n) (inputService async input) input.sync (t - n) < 2 ^ n at hbounded
    rw [Nat.mod_eq_of_lt hbounded, negResidue_mod,
      counterRun_history (laneCount_pos n)]

/-- Every output value, at every physical time, including startup and arbitrary
sync/enable histories, is an initial value or one exactly identified input. -/
theorem runAt_data_history (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (o : Fin (laneCount n)) :
    (runAt n async initial input t).data o =
      ((sourceOrigin n async (inputService async input) input.sync t o.val).map
        (fun p => input.data p.1 p.2)).getD initial := by
  simp only [runAt, registerOutput_history]
  rw [backEnable_function]
  unfold sourceOrigin
  cases hb : previousClock (laneCount n - 1 - o.val)
      (backService n async (inputService async input)) t with
  | none => simp
  | some b =>
      simp only [Option.map_some, Option.getD_some, Option.bind_some]
      rw [barrelTrace_data]
      by_cases hbn : b < n
      · simp [hbn]
      · simp only [hbn, ↓reduceIte]
        rw [registerOutput_history]
        cases previousClock
          (negResidue (laneCount n)
            (o.val + negResidue (laneCount n)
              (epochCount (inputService async input) input.sync (b - n))))
          (inputService async input) (b - n) <;> rfl

theorem runAt_sync_history (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (runAt n async initial input t).sync = contractSync n async (inputService async input) input.sync t := by
  simp only [runAt, registerOutput_history, contractSync]
  rw [backEnable_function]
  simp only [barrelTrace_sync]

theorem idle_sync_ignored (n : Nat) (initial : α) (input : CircuitInput α)
    (t : Nat) (idle : input.enable t = false) :
    (frontPacket n true initial input (t + 1)).selector =
      (frontPacket n true initial input t).selector ∧
    (frontPacket n true initial input t).sync = false := by
  exact ⟨counter_stall _ input.enable input.sync t idle, by simp [frontPacket, inputService, idle]⟩

theorem async_sync_valid (n : Nat) (initial : α) (input : CircuitInput α) (t : Nat)
    (pulse : (runAt n true initial input t).sync = true) :
    (runAt n true initial input t).valid = some true := by
  exact congrArg some (Bool.and_eq_true_iff.mp pulse).1

theorem runAt_valid_history (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (runAt n async initial input t).valid =
      if async then some (outputService n (inputService async input) t) else none := by
  simp [runAt, barrelTrace_enable]

/-- Complete public-interface refinement to a separately defined history
contract. All histories and payload types are quantified; no StepContract,
child-correctness hypothesis, or implementation equality is assumed. -/
theorem runAt_refines_contract (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    runAt n async initial input t = contractAt n async initial input t := by
  have hd := funext (runAt_data_history n async initial input t)
  have hs := runAt_sync_history n async initial input t
  have hv := runAt_valid_history n async initial input t
  cases hrun : runAt n async initial input t with
  | mk data sync valid =>
      simp only [hrun] at hd hs hv
      cases hd
      cases hs
      cases hv
      rfl

/-- A payload homomorphism is preserved exactly, including metadata/packing
chosen by the client. The block performs no arithmetic or quantization. -/
theorem runAt_payload_map (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (f : α → β) (t : Nat) (o : Fin (laneCount n)) :
    (runAt n async (f initial)
      { data := fun s q => f (input.data s q), sync := input.sync, enable := input.enable } t).data o =
      f ((runAt n async initial input t).data o) := by
  rw [runAt_data_history, runAt_data_history]
  have he : inputService async
      ({ data := fun s q => f (input.data s q)
         sync := input.sync
         enable := input.enable } : CircuitInput β) = inputService async input := by
    cases async <;> rfl
  rw [he]
  cases sourceOrigin n async (inputService async input) input.sync t o.val <;> rfl

/-- Any finite observation has a structurally terminating executable evaluation. -/
def runPrefix (n : Nat) (async : Bool) (initial : α) (input : CircuitInput α)
    (length : Nat) : List (CircuitOutput α n) :=
  (List.range length).map (runAt n async initial input)

theorem runPrefix_length (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (length : Nat) :
    (runPrefix n async initial input length).length = length := by simp [runPrefix]

theorem runPrefix_consistent (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (length : Nat) :
    runPrefix n async initial input (length + 1) =
      runPrefix n async initial input length ++ [runAt n async initial input length] := by
  simp [runPrefix, List.range_succ]

end Casper.Blocks.SquareTransposer
