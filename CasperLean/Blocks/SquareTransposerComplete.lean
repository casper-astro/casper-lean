import CasperLean.Core.Ports
import CasperLean.Blocks.SquareTransposer

/-!
# Total family API

Negative resolved integer parameters reject before clearing; zero returns an
empty successful interface; every positive exponent uses the populated runner.
The public list is ordered sync, data lanes, then optional dvalid.
-/

namespace Casper.Blocks.SquareTransposer

inductive PublicValue (α : Type u) where
  | control (value : Bool)
  | payload (value : α)
  deriving Repr, DecidableEq

def publicValues (async : Bool) (out : CircuitOutput α n) : List (PublicValue α) :=
  [PublicValue.control out.sync] ++
    (List.ofFn (fun o => PublicValue.payload (out.data o))) ++
    (if async then [PublicValue.control (out.valid.getD false)] else [])

/-- Total resolved family execution, including successful empty and rejection. -/
def runFamily (parameters : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) : Except String (List (PublicValue α)) :=
  match resolve parameters with
  | .rejected => .error "Number of inputs must be 2^0 or greater."
  | .empty => .ok []
  | .populated n async => .ok (publicValues async (runAt n async initial input t))

/-- Independent public specification uses the integer partition and history
contract, never runFamily, runAt, counterRun, registerState or barrelPipeline. -/
def familySpecification (parameters : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) : Except String (List (PublicValue α)) :=
  if parameters.nInputs < 0 then .error "Number of inputs must be 2^0 or greater."
  else if parameters.nInputs = 0 then .ok []
  else .ok (publicValues parameters.async
    (contractAt parameters.nInputs.toNat parameters.async initial input t))

/-- Complete resolved-family refinement over the original integer parameter. -/
theorem family_contract (parameters : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    runFamily parameters initial input t = familySpecification parameters initial input t := by
  unfold runFamily resolve familySpecification
  by_cases hn : parameters.nInputs < 0
  · simp [hn]
  · by_cases hz : parameters.nInputs = 0
    · simp [hz]
    · simp [hn, hz, runAt_refines_contract]

theorem family_rejects_negative (parameters : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) (h : parameters.nInputs < 0) :
    runFamily parameters initial input t =
      .error "Number of inputs must be 2^0 or greater." := by
  rw [runFamily, resolve_negative parameters h]

theorem family_empty_success (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    runFamily ⟨0, async⟩ initial input t = .ok [] := by
  simp [runFamily, resolve]

theorem family_positive_execution (parameters : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) (h : 0 < parameters.nInputs) :
    runFamily parameters initial input t =
      .ok (publicValues parameters.async
        (runAt parameters.nInputs.toNat parameters.async initial input t)) := by
  rw [runFamily, resolve_positive parameters h]

theorem publicValues_length (async : Bool) (out : CircuitOutput α n) :
    (publicValues async out).length = populatedPortCount n async := by
  cases async <;> simp [publicValues, populatedPortCount] <;> omega

theorem public_output_shape (parameters : Parameters) (initial : α)
    (input : CircuitInput α) (t : Nat) (h : 0 < parameters.nInputs) :
    ∃ values, runFamily parameters initial input t = .ok values ∧
      values.length = (populatedOutputPorts parameters.nInputs.toNat parameters.async).length := by
  refine ⟨publicValues parameters.async
    (runAt parameters.nInputs.toNat parameters.async initial input t),
    family_positive_execution parameters initial input t h, ?_⟩
  rw [publicValues_length, populated_output_port_count]

/-- The first public port is always sync for a populated family. -/
theorem public_sync_first (async : Bool) (out : CircuitOutput α n) :
    (publicValues async out).head? = some (.control out.sync) := by
  simp [publicValues]

theorem synchronous_has_no_valid (n : Nat) (initial : α)
    (input : CircuitInput α) (t : Nat) : (runAt n false initial input t).valid = none := by
  simp [runAt]

theorem asynchronous_valid_exact (n : Nat) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    (runAt n true initial input t).valid =
      some (if t < n then false else input.enable (t - n)) := by
  rw [runAt_valid_history]
  simp [inputService, outputService]

theorem synchronous_back_clocks_during_startup (n : Nat) (initial : α)
    (input : CircuitInput α) (t : Nat) : backEnable n false initial input t = true := by
  simp [backEnable]

theorem asynchronous_back_uses_delayed_enable (n : Nat) (initial : α)
    (input : CircuitInput α) (t : Nat) :
    backEnable n true initial input t =
      if t < n then false else input.enable (t - n) := by
  rw [backEnable_history]
  simp [backService, outputService, inputService]

/-- Identity of an actual supplying event, independent of whether two payloads
happen to compare equal. -/
theorem output_from_identified_event (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (o : Fin (laneCount n)) (s q : Nat)
    (h : sourceOrigin n async (inputService async input) input.sync t o.val = some (s, q)) :
    (runAt n async initial input t).data o = input.data s q := by
  rw [runAt_data_history, h]
  rfl

theorem output_before_fill (n : Nat) (async : Bool) (initial : α)
    (input : CircuitInput α) (t : Nat) (o : Fin (laneCount n))
    (h : sourceOrigin n async (inputService async input) input.sync t o.val = none) :
    (runAt n async initial input t).data o = initial := by
  rw [runAt_data_history, h]
  rfl

end Casper.Blocks.SquareTransposer

namespace Casper.Blocks.SquareTransposer
namespace Simulink
open Casper.Simulink

variable (n : Nat) (async : Bool) (ty : Casper.HW.Ty)

def inputs : Ports := join (bus (Fin (laneCount n)) ty) (bus (Fin async.toNat) flagTy)
def outputs : Ports := inputs n async ty

def encode (x : Stream (inputs n async ty)) : CircuitInput (BitVec ty.w) :=
  { data := fun t i => if h : i < laneCount n then (x t).data (.inl ⟨i, h⟩) else 0
    sync := pulses x
    enable := fun t => if h : 0 < async.toNat then
      ((x t).data (.inr ⟨0, h⟩)).getLsbD 0 else true }

def decode (y : CircuitOutput (BitVec ty.w) n) : PortFrame (outputs n async ty) :=
  ⟨Casper.Simulink.sumCase y.data (fun _ => BitVec.ofBool (y.valid.getD false)), y.sync⟩

def block : SimulinkBlock (inputs n async ty) (outputs n async ty) :=
  ⟨fun x t => decode n async ty (runAt n async 0 (encode n async ty x) t)⟩

theorem spec (hn : 0 < n) :
    Spec (block n async ty) (fun x t =>
      decode n async ty (contractAt n async 0 (encode n async ty x) t)) ∧
    ∀ x t, familySpecification ⟨n, async⟩ 0 (encode n async ty x) t =
      .ok (publicValues async (runAt n async 0 (encode n async ty x) t)) := by
  constructor
  · intro x
    funext t
    exact congrArg (decode n async ty) (runAt_refines_contract n async 0 _ t)
  · intro x t
    rw [← family_contract, family_positive_execution _ _ _ _ (by simp [hn])]
    rfl

/-- With no stalls, the last register follows the barrel by N - 1 clocks. -/
theorem sync : SyncContract (block n false ty) (n + (laneCount n - 1)) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (runAt n false 0 (encode n false ty x) t).sync = _
  rw [runAt_sync_history, contractSync]
  have prev (d : Nat) : previousClock d (fun _ => true) t =
      if d ≤ t then some (t - d) else none := by
    by_cases hz : d = 0
    · simp [previousClock, hz]
    have hft : ∀ l : List Nat, l.filter (fun _ => true) = l := fun l => by
      induction l <;> simp [*]
    simp only [previousClock, hz, ↓reduceIte, acceptedBefore, hft]
    split
    · have hi : d - 1 < (List.range t).length := by simp; omega
      rw [List.getElem?_reverse hi, List.length_range, List.getElem?_range (by omega)]
      congr 1
      omega
    · exact List.getElem?_eq_none (by simp; omega)
  simp only [backService, inputService, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_true]
  rw [show backService n false _ = fun _ => true from rfl, prev, ← shift_add]
  split
  · rename_i h
    simp only [Option.map_some, Option.getD_some, shift, h, ↓reduceIte, encode]
    repeat (first | split | rfl | omega)
  · rename_i h
    simp [shift, h]

end Simulink
end Casper.Blocks.SquareTransposer
