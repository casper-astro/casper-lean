import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-!
# Ordered parent/group enumeration

Pure list arithmetic connecting the source's parent-major, group-minor loops
with the child-row order and quotient parent used by the regular tree drawing.
The equalities preserve list order and multiplicity, not just membership.
-/
namespace Casper.Blocks.DelayTree.Resolved

/-- Consecutive groups of `b` children enumerate exactly the first `N*b`
child rows, in order. The empty-group case `b = 0` is included. -/
theorem parent_group_range (N b : ℕ) :
    (List.range N).flatMap (fun p => (List.range b).map (fun g => p*b+g)) =
      List.range (N*b) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_singleton]
      rw [ih, Nat.succ_mul, List.range_add]

/-- The same ordered enumeration retains the precise parent identity.
Quotient division recovers the original parent for every child group. -/
theorem parent_group_pairs (N b : ℕ) (hb : 0 < b) :
    (List.range N).flatMap (fun p => (List.range b).map (fun g => (p,p*b+g))) =
      (List.range (N*b)).map (fun r => (r/b,r)) := by
  calc
    (List.range N).flatMap (fun p => (List.range b).map (fun g => (p,p*b+g))) =
        (List.range N).flatMap (fun p =>
          ((List.range b).map (fun g => p*b+g)).map (fun r => (r/b,r))) := by
      apply congrArg (fun f : ℕ → List (ℕ × ℕ) => (List.range N).flatMap f)
      funext p
      rw [List.map_map]
      apply List.map_congr_left
      intro g hg
      have hdiv : (p*b+g)/b = p := by
        rw [Nat.add_comm (p*b) g, Nat.add_mul_div_right g p hb,
          Nat.div_eq_of_lt (List.mem_range.mp hg)]
        exact Nat.zero_add p
      simp [hdiv]
    _ = ((List.range N).flatMap (fun p => (List.range b).map (fun g => p*b+g))).map
        (fun r => (r/b,r)) := List.map_flatMap.symm
    _ = (List.range (N*b)).map (fun r => (r/b,r)) := by rw [parent_group_range]

/-- Any labeling of parent/child pairs preserves the same exact source order. -/
theorem parent_group_map {α : Type*} (f : ℕ → ℕ → α) (N b : ℕ) (hb : 0 < b) :
    (List.range N).flatMap (fun p => (List.range b).map (fun g => f p (p*b+g))) =
      (List.range (N*b)).map (fun r => f (r/b) r) := by
  have h := congrArg (List.map (fun pair : ℕ × ℕ => f pair.1 pair.2)) (parent_group_pairs N b hb)
  simpa only [List.map_flatMap, List.map_map, Function.comp_def] using h

end Casper.Blocks.DelayTree.Resolved
