import CasperLean.Blocks.GaussianRandomNumberGeneratorSource

/-!
Executable source-shaped adder tree.  Each source primitive keeps its own
unsigned output width, wrap/saturate choice, and pipeline latency.  The
independent specification is a flat fourteen-component sum with explicit
component and clock identities.  Unspecified initial arithmetic-pipeline
contents use `none`; synchronous reset affects upstream LFSRs and does not
clear these arithmetic pipelines.
-/

namespace Casper.GaussianRandomNumberGenerator

structure Tagged where
  value : Nat
  origins : List (Component × Nat)
  deriving DecidableEq

inductive AdderTree where
  | input (component : Component)
  | zero
  | add (width latency : Nat) (saturate : Bool) (a b : AdderTree)
  deriving DecidableEq

def unsignedAdd (width : Nat) (saturate : Bool) (a b : Nat) : Nat :=
  if saturate then min (a + b) (2 ^ width - 1)
  else (a + b) % 2 ^ width

def evalTree : AdderTree → (Component → Nat → Nat) → Nat → Option Tagged
  | .input c, input, t => some ⟨input c t, [(c, t)]⟩
  | .zero, _, _ => some ⟨0, []⟩
  | .add width latency saturate a b, input, t =>
      if latency ≤ t then
        match evalTree a input (t - latency), evalTree b input (t - latency) with
        | some x, some y =>
            some ⟨unsignedAdd width saturate x.value y.value, x.origins ++ y.origins⟩
        | _, _ => none
      else none

def treeStageDelay (short : Bool) : Nat := if short then 0 else 1

def sourcePair (short : Bool) (a b : Component) (saturate : Bool) : AdderTree :=
  .add 5 (treeStageDelay short) saturate (.input a) (.input b)

def sourceQuartet (short : Bool) (a b c d : Component)
    (rightSaturates : Bool) : AdderTree :=
  .add 6 1 false (sourcePair short a b false)
    (sourcePair short c d rightSaturates)

def sourceLastQuartet (short : Bool) : AdderTree :=
  .add 6 1 false (sourcePair short 12 13 false) .zero

def sourceLeftHalf (short : Bool) : AdderTree :=
  .add 7 (treeStageDelay short) false
    (sourceQuartet short 0 1 2 3 false)
    (sourceQuartet short 4 5 6 7 false)

def sourceRightHalf (short : Bool) : AdderTree :=
  .add 7 (treeStageDelay short) false
    (sourceQuartet short 8 9 10 11 true)
    (sourceLastQuartet short)

def adderTree (short : Bool) : AdderTree :=
  .add 8 1 false (sourceLeftHalf short) (sourceRightHalf short)

def additionCount : AdderTree → Nat
  | .input _ => 0
  | .zero => 0
  | .add _ _ _ a b => 1 + additionCount a + additionCount b

def inputOrder : AdderTree → List Component
  | .input c => [c]
  | .zero => []
  | .add _ _ _ a b => inputOrder a ++ inputOrder b

theorem source_tree_addition_count (short : Bool) :
    additionCount (adderTree short) = 14 := rfl

theorem source_tree_input_order (short : Bool) :
    inputOrder (adderTree short) =
      [(0 : Component), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := rfl

/-- Flat public arithmetic specification, independent of the AST interpreter. -/
def flatSum (values : Component → Nat) : Nat :=
  values 0 + values 1 + values 2 + values 3 + values 4 + values 5 +
  values 6 + values 7 + values 8 + values 9 + values 10 + values 11 +
  values 12 + values 13

/-- Source component identities, in public arithmetic order, at one clock. -/
def origins (t : Nat) : List (Component × Nat) :=
  [(0, t), (1, t), (2, t), (3, t), (4, t), (5, t), (6, t),
   (7, t), (8, t), (9, t), (10, t), (11, t), (12, t), (13, t)]

theorem flatSum_bound (values : Component → Nat) (h : ∀ c, values c ≤ 15) :
    flatSum values ≤ 210 := by
  have h0 := h (0 : Component)
  have h1 := h (1 : Component)
  have h2 := h (2 : Component)
  have h3 := h (3 : Component)
  have h4 := h (4 : Component)
  have h5 := h (5 : Component)
  have h6 := h (6 : Component)
  have h7 := h (7 : Component)
  have h8 := h (8 : Component)
  have h9 := h (9 : Component)
  have h10 := h (10 : Component)
  have h11 := h (11 : Component)
  have h12 := h (12 : Component)
  have h13 := h (13 : Component)
  unfold flatSum
  omega

theorem unsignedAdd_no_overflow (width : Nat) (saturate : Bool) (a b : Nat)
    (h : a + b < 2 ^ width) : unsignedAdd width saturate a b = a + b := by
  cases saturate with
  | false => exact Nat.mod_eq_of_lt h
  | true =>
    change min (a + b) (2 ^ width - 1) = a + b
    exact Nat.min_eq_left (by omega)

theorem flatSum_fits_output (values : Component → Nat) (h : ∀ c, values c ≤ 15) :
    flatSum values < 2 ^ 8 := by
  have := flatSum_bound values h
  omega

/-- Every represented primitive is below its overflow threshold: each pair is
at most 30, each four-input subtotal at most 60, each half at most 120, and
the complete fourteen-input sum at most 210.  The source's single saturating
pair therefore agrees with ordinary addition on every legal input word. -/
theorem source_primitive_headroom (a b c d e f g i : Nat)
    (ha : a ≤ 15) (hb : b ≤ 15) (hc : c ≤ 15) (hd : d ≤ 15)
    (he : e ≤ 15) (hf : f ≤ 15) (hg : g ≤ 15) (hi : i ≤ 15) :
    a + b < 2 ^ 5 ∧ a + b + c + d < 2 ^ 6 ∧
    a + b + c + d + e + f + g + i < 2 ^ 7 := by omega

/-- Source AST execution after its exact fill latency.  The proof unfolds all
fourteen actual arithmetic primitives, including the padded last quartet and
the one saturating pair; no child arithmetic behavior is assumed. -/
theorem adder_tree_at (short : Bool) (input : Component → Nat → Nat)
    (h : ∀ c t, input c t ≤ 15) (t : Nat) :
    evalTree (adderTree short) input (t + (if short then 2 else 4)) =
      some ⟨flatSum (fun c => input c t), origins t⟩ := by
  have h0 := h (0 : Component) t
  have h1 := h (1 : Component) t
  have h2 := h (2 : Component) t
  have h3 := h (3 : Component) t
  have h4 := h (4 : Component) t
  have h5 := h (5 : Component) t
  have h6 := h (6 : Component) t
  have h7 := h (7 : Component) t
  have h8 := h (8 : Component) t
  have h9 := h (9 : Component) t
  have h10 := h (10 : Component) t
  have h11 := h (11 : Component) t
  have h12 := h (12 : Component) t
  have h13 := h (13 : Component) t
  have sub4 : t + 4 - 1 = t + 3 := by omega
  have sub3 : t + 3 - 1 = t + 2 := by omega
  have sub2 : t + 2 - 1 = t + 1 := by omega
  have sub1 : t + 1 - 1 = t := by omega
  cases short <;>
    simp (disch := omega) [adderTree, sourceLeftHalf, sourceRightHalf,
      sourceQuartet, sourceLastQuartet, sourcePair, treeStageDelay, evalTree,
      sub4, sub3, sub2, sub1, unsignedAdd, Nat.mod_eq_of_lt,
      Nat.min_eq_left, flatSum, origins, Nat.add_assoc]

theorem adder_tree_before (short : Bool) (input : Component → Nat → Nat)
    (t : Nat) (h : t < (if short then 2 else 4)) :
    evalTree (adderTree short) input t = none := by
  cases short with
  | false =>
    change t < 4 at h
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;>
      simp [adderTree, sourceLeftHalf, sourceRightHalf, sourceQuartet,
        sourceLastQuartet, sourcePair, treeStageDelay, evalTree]
  | true =>
    change t < 2 at h
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl <;>
      simp [adderTree, sourceLeftHalf, sourceRightHalf, sourceQuartet,
        sourceLastQuartet, sourcePair, treeStageDelay, evalTree]

/-- Exact value, fill time, component identity, and ordering for arbitrary
legal input histories.  There is one output at every clock after fill. -/
theorem adder_tree_correct (short : Bool) (input : Component → Nat → Nat)
    (h : ∀ c t, input c t ≤ 15) (t : Nat) :
    evalTree (adderTree short) input t =
      if (if short then 2 else 4) ≤ t then
        some ⟨flatSum (fun c => input c (t - (if short then 2 else 4))),
          origins (t - (if short then 2 else 4))⟩
      else none := by
  by_cases ht : (if short then 2 else 4) ≤ t
  · rw [ite_eq_left ht]
    have result := adder_tree_at short input h (t - (if short then 2 else 4))
    simpa only [Nat.sub_add_cancel ht] using result
  · rw [ite_eq_right ht]
    exact adder_tree_before short input t (by omega)

theorem origins_length (t : Nat) : (origins t).length = 14 := rfl

theorem origins_component_order (t : Nat) :
    (origins t).map Prod.fst =
      [(0 : Component), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := rfl

theorem origins_nodup (t : Nat) : (origins t).Nodup := by
  simp [origins]

theorem origins_clock (t : Nat) (p : Component × Nat) (h : p ∈ origins t) :
    p.2 = t := by
  simp only [origins, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Casper.GaussianRandomNumberGenerator
