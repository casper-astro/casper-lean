import CasperLean.Core.Ports
import CasperLean.Fixed.Pipeline.Graph

namespace Casper.Fixed.Pipeline

variable {α : Type} [Zero α]

abbrev State (α : Type) := Nat → Option α

def observe (g : Graph) (s : State α) (x : α) (b : Id) : Option α :=
  match route g b with
  | some .d => some x
  | some (.reg i) => s i
  | _ => none

/-- All registers sample the preceding state on the same edge. Only indices
    of installed registers have physical meaning. -/
def run (g : Graph) (x : Nat → α) : Nat → State α
  | 0 => fun _ => some 0
  | t+1 => fun i => observe g (run g x t) (x t) (.reg i)

def output (g : Graph) (x : Nat → α) (t : Nat) :=
  observe g (run g x t) (x t) .q

theorem stage_history (k i : Nat) (hi : i ≤ k) (x : Nat → α) (t : Nat) :
    run (generate (k+1)) x t i = some (if t ≤ i then 0 else x (t-(i+1))) := by
  induction i generalizing t with
  | zero =>
    cases t <;> simp [run, observe, first_driver]
  | succ i ih =>
    cases t with
    | zero => simp [run]
    | succ t =>
      simp [run, observe, internal_driver k i (by omega), ih (by omega)]

theorem bypass_output (x : Nat → α) (t : Nat) :
    output (generate 0) x t = some (x t) := rfl

theorem chain_output (k : Nat) (x : Nat → α) (t : Nat) :
    output (generate (k+1)) x t = some (if t < k+1 then 0 else x (t-(k+1))) := by
  simp [output, observe, last_driver, stage_history, Nat.lt_succ_iff]

theorem complete_contract (n : Nat) (x : Nat → α) (t : Nat) :
    output (generate n) x t = some (if t < n then 0 else x (t-n)) ∧
    ∀ i < n, run (generate n) x t i = some (if t ≤ i then 0 else x (t-(i+1))) := by
  cases n with
  | zero => simp [bypass_output]
  | succ k =>
    exact ⟨chain_output k x t,fun i h => stage_history k i (by omega) x t⟩

theorem delivery (n : Nat) (x : Nat → α) (t : Nat) :
    output (generate n) x (t+n) = some (x t) := by
  simp [(complete_contract n x (t+n)).1, show ¬ t+n < n by omega]

theorem identity_order (n a b : Nat) :
    (a+n = b+n ↔ a = b) ∧ (a+n < b+n ↔ a < b) := by omega

theorem bounded_words (w n : Nat) (x : Nat → Nat) (h : ∀ t, x t < 2^w) (t : Nat) :
    ∃ y < 2^w, output (generate n) x t = some y := by
  rw [(complete_contract n x t).1]
  refine ⟨_,?_,rfl⟩
  split
  · exact Nat.pow_pos (by decide)
  · apply h

theorem productive (w k : Nat) (hw : 0 < w) :
    ∃ x : Nat → Nat, (∀ t, x t < 2^w) ∧
      (∀ t ≤ k, output (generate (k+1)) x t = some 0) ∧
      (∀ t, output (generate (k+1)) x (t+(k+1)) = some 1) := by
  refine ⟨fun _ => 1, fun _ => Nat.one_lt_two_pow (by omega), ?_, fun t => delivery _ _ t⟩
  intro t ht
  simp [chain_output, Nat.lt_succ_iff, ht]

end Casper.Fixed.Pipeline

namespace Casper.Fixed.Pipeline
namespace Simulink
open Casper.Simulink

def inputs (ty : Casper.HW.Ty) : Ports := single ty
def outputs (ty : Casper.HW.Ty) : Ports := single ty

variable (n : Nat) (ty : Casper.HW.Ty)

/-- The sync bit traverses the same generated register chain as the word. -/
def block : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t =>
    ⟨fun _ => (output (generate n) (fun k => (x k).data ()) t).getD 0,
     (output (generate n) (fun k => BitVec.ofBool (x k).sync) t).getD 0 == 1⟩⟩

theorem spec : Spec (block n ty) (fun x t =>
    ⟨fun _ => shift n 0 (fun k => (x k).data ()) t, shift n false (pulses x) t⟩) := by
  intro x
  funext t
  simp only [block, (complete_contract n _ t).1, Option.getD_some, shift, pulses]
  by_cases h : n ≤ t
  · simp [h, Nat.not_lt.mpr h]
    cases (x (t - n)).sync <;> rfl
  · simp [h, Nat.lt_of_not_ge h, inputs, outputs, single, bus]

theorem sync : SyncContract (block n ty) n := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec n ty x]
  rfl

end Simulink
end Casper.Fixed.Pipeline
