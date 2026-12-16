/- Checked read-cone representation for migration captures.
   HDL parsing/elaboration and the vendor primitive meaning remain external.
   The checker below proves a relation between two explicit Lean semantics;
   it does not assume equality of pins with an FFT result. -/
import CasperLean.Generated.ReadPath

namespace Casper.Migration.M2025a
open Casper.HW Casper.HW.Netlist Casper.Generated

def bitAt (word bit : Nat) : Nat := word / 2^bit % 2

/-- A captured bit cone retains the parameters previously discarded by the
Python extractor. `srl` represents its tap-zero projection only; other taps
are rejected, not silently interpreted as a one-register delay. -/
inductive ReadCone
  | read (portB : Bool) (bit : Nat)
  | fde (init : Nat) (clock : Nat) (ce : Bool) (d : ReadCone)
  | srl (init : Nat) (clock : Nat) (ce : Bool) (tap : Nat) (d : ReadCone)
  deriving Repr, DecidableEq

/-- The defined IR semantics observes startup before the first rising edge.
Each register has a permanently fixed CE. The event function permits other
clock identifiers, although accepted cones must use clock zero. SRL tap zero
is the low bit of its shift register; unsupported taps return `none`. -/
def ReadCone.run (words : Array Nat) (a b : Nat → Nat)
    (rise : Nat → Nat → Bool) : ReadCone → Nat → Option Nat
  | .read q bit, t => some (bitAt (words.getD ((if q then b else a) t) 0) bit)
  | .fde init _ _ _, 0 => some (init % 2)
  | .fde init clock ce d, t+1 =>
      if ce && rise clock t then d.run words a b rise t
      else (ReadCone.fde init clock ce d).run words a b rise t
  | .srl init _ _ tap _, 0 => if tap = 0 then some (init % 2) else none
  | .srl init clock ce tap d, t+1 =>
      if tap = 0 then
        if ce && rise clock t then d.run words a b rise t
        else (ReadCone.srl init clock ce tap d).run words a b rise t
      else none
termination_by cone t => (t, sizeOf cone)

/-- Check topology and every relevant primitive parameter inside Lean.
The expected output bit is checked at the actual memory leaf. -/
def ReadCone.decode (expectedBit : Nat) : ReadCone → Option ReadPath
  | .read q bit => if bit = expectedBit then some (.read q) else none
  | .fde init clock ce d =>
      if init = 0 && clock = 0 && ce then d.decode expectedBit |>.map .fde else none
  | .srl init clock ce tap d =>
      if init = 0 && clock = 0 && ce && tap = 0 then
        d.decode expectedBit |>.map .srl0
      else none

/-- Soundness is universal in memory words, address histories and sample time.
There is no finite-trace premise or pre-assumed pin equality. -/
theorem ReadCone.decode_sound (cone : ReadCone) (bit : Nat) (path : ReadPath)
    (ok : cone.decode bit = some path) (words : Array Nat) (a b : Nat → Nat)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true) (t : Nat) :
    cone.run words a b rise t = some (bitAt (path.run words a b t) bit) := by
  induction cone generalizing path t with
  | read q i =>
      simp only [decode] at ok
      split at ok
      · rename_i h
        subst i
        cases ok
        simp [run, ReadPath.run]
      · contradiction
  | fde init clock ce d ih =>
      simp only [decode] at ok
      split at ok
      · rename_i h
        have h' : (init = 0 ∧ clock = 0) ∧ ce = true := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h'
        cases hd : d.decode bit with
        | none => simp [hd] at ok
        | some p =>
          simp only [hd, Option.map_some] at ok
          cases ok
          cases t with
          | zero => simp [run, ReadPath.run, bitAt]
          | succ t => simpa [run, clock0, ReadPath.run] using ih p hd t
      · contradiction
  | srl init clock ce tap d ih =>
      simp only [decode] at ok
      split at ok
      · rename_i h
        have h' : init = 0 ∧ clock = 0 ∧ ce = true ∧ tap = 0 := by
          simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h'
        cases hd : d.decode bit with
        | none => simp [hd] at ok
        | some p =>
          simp only [hd, Option.map_some] at ok
          cases ok
          cases t with
          | zero => simp [run, ReadPath.run, bitAt]
          | succ t => simpa [run, clock0, ReadPath.run] using ih p hd t
      · contradiction

/-- Exact two-register topology, checked in addition to all cone parameters.
Explicit comparison avoids accepting a correct bit from the wrong read port. -/
def checkRead (cone : ReadCone) (portB : Bool) (bit : Nat) : Bool :=
  match cone.decode bit with
  | some (.fde (.srl0 (.read q))) => q == portB
  | _ => false

theorem checkRead_sound (cone : ReadCone) (portB : Bool) (bit : Nat)
    (ok : checkRead cone portB bit = true) :
    cone.decode bit = some (.fde (.srl0 (.read portB))) := by
  unfold checkRead at ok
  split at ok
  · rename_i q h
    have hq : q = portB := by simpa using ok
    simpa [hq] using h
  · contradiction

/-- Compose the accepted represented cone with the pre-existing executable
RAM theorem. This is a concrete RAM component relation, not an FFT bridge. -/
theorem checkedRead_matches_dpram (cone : ReadCone) (portB : Bool) (bit depth : Nat)
    (ok : checkRead cone portB bit = true) (ty : Ty) (words : Array Nat)
    (ins : Array (Array (Option TV))) (T : Nat) (a b : Nat → Nat)
    (hpref : DpramReadOnlyPrefix depth false ins T a b)
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t = true)
    (t : Nat) (ht : t ≤ T) :
    ∃ value : TV,
      ((dpramSem depth 2 ty words false ins T)[if portB then 1 else 0]?.bind (·[t]?)).getD none = some value ∧
      cone.run words a b rise t = some (bitAt value.bits bit) := by
  refine ⟨⟨ty, (ReadPath.fde (.srl0 (.read portB))).run words a b t⟩, ?_, ?_⟩
  · exact registeredRead depth ty words ins T a b hpref portB t ht
  · exact cone.decode_sound bit _ (checkRead_sound cone portB bit ok) words a b rise clock0 t

end Casper.Migration.M2025a
