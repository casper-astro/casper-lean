import CasperLean.Fixed.BusCreate.Graph

namespace Casper.Fixed.BusCreate
open Casper.HW Casper.Blocks

/-- Rows of the depth-one search. The block itself can be a row.
Paths are canonical getfullname strings, handles preserve identity. -/
structure Candidate where
  isBlock : Bool
  parent : String
  name : String
  handle : ℕ

structure Search where
  path : String
  rows : List Candidate
  source : ℕ → String
  force : Bool

def handles (s : Search) (name : String) : List ℕ :=
  ((s.rows.filter fun r => r.isBlock && r.name == name && r.parent == s.path).map
    Candidate.handle).dedup

def childPath (path name : String) := path ++ "/" ++ name.replace "/" "//"

def reference : Prim → String
  | .inport _ => "built-in/inport"
  | .outport _ => "built-in/outport"
  | p => p.kind

inductive Action
  | create (path : String)
  | reuse (handle : ℕ)
  | replace (handle : ℕ) (path : String)
  | forced (handle : ℕ)
  | multiple
  deriving DecidableEq

def compatible (s : Search) (h : ℕ) (p : Prim) : Bool :=
  ((s.source h).replace "\n" " ").toLower == (reference p).toLower

def choose (s : Search) (name : String) (p : Prim) : Action :=
  match handles s name with
  | [] => .create (childPath s.path name)
  | [h] => if compatible s h p then .reuse h
           else if s.force then .forced h else .replace h (childPath s.path name)
  | _ :: _ :: _ => .multiple

def plan (s : Search) (n : ℕ) : List (Node × Action) :=
  (generatedNodes n).map fun v => (v, choose s (nodeName v.1) v.2)

theorem handles_iff (s : Search) (name : String) (h : ℕ) :
    h ∈ handles s name ↔ ∃ r ∈ s.rows, r.isBlock = true ∧
      r.name = name ∧ r.parent = s.path ∧ r.handle = h := by
  simp [handles, and_assoc]

theorem unique_handles (s : Search) (name : String) : (handles s name).Nodup :=
  List.nodup_dedup _

/-- A same-name parent or any unrelated row at any position has no effect
on any choice, even when the remaining search has duplicate handles. -/
theorem parent_excluded (s : Search) (a b : List Candidate) (r : Candidate)
    (hr : r.parent ≠ s.path) (name : String) (p : Prim) :
    choose {s with rows := a ++ r :: b} name p =
      choose {s with rows := a ++ b} name p := by
  simp [choose, handles, hr, compatible]

theorem create_empty (s : Search) (name : String) (p : Prim)
    (h : handles s name = []) :
    choose s name p = .create (s.path ++ "/" ++ name.replace "/" "//") := by
  simp [choose, h, childPath]

theorem single_child (s : Search) (name : String) (p : Prim) (h : ℕ)
    (hs : handles s name = [h]) :
    choose s name p = (if compatible s h p then .reuse h
      else if s.force then .forced h else .replace h (childPath s.path name)) := by
  simp [choose, hs]

theorem duplicate_rows (s : Search) (name : String) (p : Prim) (h : ℕ) :
    let r : Candidate := ⟨true, s.path, name, h⟩
    choose {s with rows := [r,r]} name p = choose {s with rows := [r]} name p := by
  simp [choose, handles, compatible]

theorem multiple_iff (s : Search) (name : String) (p : Prim) :
    choose s name p = .multiple ↔ 1 < (handles s name).length := by
  unfold choose
  cases handles s name with
  | nil => simp
  | cons h t =>
    cases t <;> simp
    split_ifs <;> simp

theorem plan_exact (s : Search) (n : ℕ) (v : Node) (act : Action) :
    (v,act) ∈ plan s n ↔ v ∈ (bcBase n).blocks ∧
      act = choose s ((bcBase n).name v.1) v.2 := by
  rw [← proposed_exact]
  obtain ⟨b, p⟩ := v
  simp [plan, proposed, eq_comm]

theorem parent_plan (s : Search) (a b : List Candidate) (r : Candidate)
    (hr : r.parent ≠ s.path) (n : ℕ) :
    plan {s with rows := a ++ r :: b} n = plan {s with rows := a ++ b} n := by
  simp only [plan, parent_excluded s a b r hr]

/-- Any forced reuse of a different source needs an external interpretation.
For ordinary create, set_param or replace, the requested primitive is installed. -/
def install (forced : ℕ → Node → Prim) (step : Node × Action) : Node :=
  match step.2 with
  | .forced h => (step.1.1, forced h step.1)
  | _ => step.1

def assemble (s : Search) (forced : ℕ → Node → Prim) (n : ℕ) : Netlist BC :=
  (Netlist.mk ((plan s n).map (install forced)) (generatedWires n) nodeName).clean

theorem ordinary_install (s : Search) (off : s.force = false)
    (forced : ℕ → Node → Prim) (v : Node) :
    install forced (v, choose s (nodeName v.1) v.2) = v := by
  unfold choose
  split
  · rfl
  · simp only [off, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  · rfl

theorem assemble_exact (s : Search) (off : s.force = false)
    (forced : ℕ → Node → Prim) (n : ℕ) :
    assemble s forced n = drawing n := by
  simp [assemble, plan, List.map_map, Function.comp_def, ordinary_install s off,
    drawing, proposed]

end Casper.Fixed.BusCreate
