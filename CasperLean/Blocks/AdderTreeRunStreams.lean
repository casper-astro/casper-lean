/- Actual primitive stream equations for the generated adder tree. -/
import CasperLean.Blocks.AdderTreeStructure
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev ATRStream := Array (Option TV)
abbrev ATROutputs := Array ATRStream

/-- A well-founded evaluation of the actual compiled primitive/driver table.
The guard only makes this definition total for arbitrary graphs; the generated
adder-tree ordering proves every actual dependency takes the recursive branch. -/
def atrNodeIndex {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) (i : ℕ) : ATROutputs :=
  runBlockStreams ins T (runPrim nl i)
    ((List.range (runPrim nl i).arity).map fun j =>
      match ((runDrivers nl)[i]!)[j]?.getD none with
      | none => Array.replicate (T+1) none
      | some (s,q) =>
        if h : rank s < rank i then
          (atrNodeIndex nl ins T rank s)[q-1]?.getD (Array.replicate (T+1) none)
        else Array.replicate (T+1) none)
termination_by rank i

/-- The actual compiled input streams selected from a node assignment. -/
def atrSources {ι : Type} [DecidableEq ι] (nl : Netlist ι) (T : ℕ)
    (node : ℕ → ATROutputs) (i : ℕ) : List ATRStream :=
  (List.range (runPrim nl i).arity).map fun j =>
    match ((runDrivers nl)[i]!)[j]?.getD none with
    | none => Array.replicate (T+1) none
    | some (s,q) => (node s)[q-1]?.getD (Array.replicate (T+1) none)

/-- On a real strictly ordered dependency row, the recursion is exactly the
primitive stream operation used by the optimized scheduler. -/
theorem atrNodeIndex_equation {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) (i : ℕ)
    (h : ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → rank s < rank i) :
    atrNodeIndex nl ins T rank i =
      runBlockStreams ins T (runPrim nl i) (atrSources nl T (atrNodeIndex nl ins T rank) i) := by
  rw [atrNodeIndex]
  congr 1
  apply List.map_congr_left
  intro j hj
  cases hd : ((runDrivers nl)[i]!)[j]?.getD none with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    simp only [h j (List.mem_range.mp hj) s q hd, ↓reduceDIte]

/-- Physical node table, still in the original source block order. -/
def atrTable {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) : Array ATROutputs :=
  (Array.range nl.blocks.length).map (atrNodeIndex nl ins T rank)

@[simp] theorem atrTable_size {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) :
    (atrTable nl ins T rank).size = nl.blocks.length := by simp [atrTable]

@[simp] theorem atrTable_get {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) (i : ℕ) (hi : i < nl.blocks.length) :
    (atrTable nl ins T rank)[i]! = atrNodeIndex nl ins T rank i := by simp [atrTable,hi]

private theorem atr_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ a ∈ xs, f a=some (g a)) : xs.mapM f=some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,h a (by simp),ih (by intro a ha; exact h a (by simp [ha]))]
    rfl

/-- A fully present candidate table supplies exactly the actual compiled
sources; a missing wire retains the runner's missing-sample stream. -/
theorem atrTable_runInputs {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) (i : ℕ)
    (hb : ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → s < nl.blocks.length) :
    runInputs nl T ((atrTable nl ins T rank).map some) i =
      some (atrSources nl T (atrNodeIndex nl ins T rank) i) := by
  unfold runInputs atrSources
  apply atr_mapM_some
  intro j hj
  cases hd : ((runDrivers nl)[i]!)[j]?.getD none with
  | none => rfl
  | some sq =>
    obtain ⟨s,q⟩ := sq
    have hs := hb j (List.mem_range.mp hj) s q hd
    simp [atrTable,hs]

/-- The recursively computed table satisfies the original runner equations
when every generated driver exists and decreases its dependency rank. -/
theorem atrTable_equations {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ)
    (h : ∀ i < nl.blocks.length, ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) →
        s < nl.blocks.length ∧ rank s < rank i) :
    RunEquations nl ins T (atrTable nl ins T rank) := by
  intro i hi
  have hi' : i < nl.blocks.length := by simpa using hi
  refine ⟨atrSources nl T (atrNodeIndex nl ins T rank) i,
    atrTable_runInputs nl ins T rank i (by intro j hj s q hd; exact (h i hi' j hj s q hd).1),?_⟩
  rw [←getElem!_pos (atrTable nl ins T rank) i hi,atrTable_get nl ins T rank i hi']
  exact atrNodeIndex_equation nl ins T rank i (by intro j hj s q hd; exact (h i hi' j hj s q hd).2)

/-- The early data outport is evaluated after all arithmetic vertices. This
is a dependency rank, not a changed drawing or scheduler order. -/
def adderTreeRunOrder (N L : ℕ) (first : Bool) (impl : String) (i : ℕ) : ℕ :=
  if i=N+3 then (adderTreeDrawing N L first impl).blocks.length else i

def adderTreeRunNodeIndex (N L : ℕ) (first : Bool) (impl : String)
    (ins : Array ATRStream) (T i : ℕ) : ATROutputs :=
  atrNodeIndex (adderTreeDrawing N L first impl) ins T (adderTreeRunOrder N L first impl) i

def adderTreeRunNode (N L : ℕ) (first : Bool) (impl : String)
    (ins : Array ATRStream) (T : ℕ) (v : AddV) : ATROutputs :=
  adderTreeRunNodeIndex N L first impl ins T
    (((adderTreeDrawing N L first impl).blocks.toArray.findIdx? (·.1=v)).getD 0)

end Casper.Blocks
