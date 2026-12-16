/- Actual enclosing runner for the hierarchical complex conjugator. -/
import CasperLean.Blocks.ComplexConjCorrectness
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def complexConjRunNone (T : ℕ) : Array (Option TV) := Array.replicate (T+1) none
/-- Exact finite input prefix presented to the generated inport. -/
def complexConjRunInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none
/-- The first actual generated munge child. -/
def complexConjRunGroup (p : ComplexConjP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  ((Netlist.sem 64 (munge ⟨2*p.nInputs,complexConjWidths p,complexConjOrderIn p.nInputs,.unsigned,0⟩)
    #[complexConjRunInput ins T] T)[0]?).getD (complexConjRunNone T)
/-- A physical output of the actual generated equal-size split child. -/
def complexConjRunHalf (p : ComplexConjP) (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  ((Netlist.sem 64 (busExpand ⟨true,2,[complexConjWidth p*p.nInputs],[0],[0]⟩)
    #[complexConjRunGroup p ins T] T)[q]?).getD (complexConjRunNone T)
/-- Actual real-side delay, preserving the runner's current-input gating. -/
def complexConjRunReal (p : ComplexConjP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => do
    let now ← (complexConjRunHalf p ins T 0)[t]?.getD none
    if p.latency ≤ t then (complexConjRunHalf p ins T 0)[t-p.latency]?.getD none
    else some {now with bits := 0}
/-- Actual generated signed bus-negate child. -/
def complexConjRunImag (p : ComplexConjP) (code : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  ((Netlist.sem 64 (busNegate
      {nBitsIn := List.replicate p.nInputs (complexConjWidth p),
       binPtIn := [complexConjBp p],cmplx := false,overflow := [code],misc := false,
       latency := p.latency,floatingPoint := p.floatingPoint})
    #[complexConjRunHalf p ins T 1] T)[0]?).getD (complexConjRunNone T)
/-- Actual generated bus-create child. -/
def complexConjRunJoin (p : ComplexConjP) (code : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  ((Netlist.sem 64 (busCreate 2) #[complexConjRunReal p ins T,complexConjRunImag p code ins T] T)[0]?).getD
    (complexConjRunNone T)
/-- Actual final munge child output, including optional samples and type changes. -/
def complexConjRunStream (p : ComplexConjP) (code : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  ((Netlist.sem 64 (munge ⟨2*p.nInputs,complexConjWidths p,complexConjOrderOut p.nInputs,.unsigned,0⟩)
    #[complexConjRunJoin p code ins T] T)[0]?).getD (complexConjRunNone T)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full enclosing optimized runner for the raw drawing, with arbitrary optional streams. -/
theorem complexConjRaw_run (p : ComplexConjP) (code : ℤ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (complexConjRaw p code).run ins T = #[complexConjRunStream p code ins T] := by
  have hf : ∀ (i : ℕ) (h : i < 8), [false,false,false,false,false,false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,complexConjRaw,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,complexConjMunge,complexConjSplit,
    complexConjNegate,complexConjJoin,complexConjRunInput,complexConjRunGroup,
    complexConjRunHalf,complexConjRunReal,complexConjRunImag,complexConjRunJoin,
    complexConjRunStream,complexConjRunNone]


end Casper.Blocks
