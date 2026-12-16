import CasperLean.Blocks.DelayTreeProofs

/-!
# The resolved construction domain of `delay_tree`

Numeric evaluation and `num2str` results are data at this boundary. In particular
equal resolved name keys are NOT assumed to have come from equal numbers. No
parent map, reachability, latency, or stream-correctness fact is supplied here.
The constructor executes reuse, ordered wiring and cleanup on these data.
-/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- The source's four disjoint name prefixes. String keys are resolved numeric
name components, and may alias within and across source loop iterations. -/
inductive Node
  | input
  | reg (column row : String)
  | output (row : String)
  | terminator (row : String)
  deriving DecidableEq, Repr

def nodeName : Node → String
  | .input => "in"
  | .reg c r => "delay_c" ++ c ++ "_r" ++ r
  | .output r => "out" ++ r
  | .terminator r => "term" ++ r

def isSource : Node → Bool
  | .input | .reg .. => true
  | _ => false

/-- Primitive kind/parameters only; this predicate contains no output law. -/
def Fits (n : Node) (p : Prim) : Prop :=
  match n with
  | .input => p = .inport 1
  | .reg .. => ∃ rt, p = .delay 1 rt
  | .output .. => ∃ port, p = .outport port
  | .terminator .. => p = .sink "built-in/terminator" []

/- Realize the lazily generated equation lemmas of `isSource` and `Fits` in this
defining module. Otherwise sibling modules that unfold them each serialize their
own copy, and the family audit (correctly) rejects the ambiguous provenance. -/
theorem isSource_fits_equations : True := by
  have := @isSource.eq_1
  have := @isSource.eq_2
  have := @isSource.eq_3
  have := @Fits.eq_1
  have := @Fits.eq_2
  have := @Fits.eq_3
  have := @Fits.eq_4
  trivial

/-- Structural facts preserved by every construction mutation. Missing nodes,
undriven nodes, aliases, and cycles are not excluded by this predicate. -/
structure WellFormed (nl : Netlist Node) : Prop where
  blocks : ∀ n p, (n,p) ∈ nl.blocks → Fits n p
  wires : ∀ w ∈ nl.wires, w.sp = 1 ∧ w.dp = 1 ∧ isSource w.src = true

structure Column where
  key : String
  rows : List String
  deriving Repr

structure Terminal where
  row : String
  output : Bool
  port : ℕ
  deriving Repr

/-- Results of the source's scalar/loop/name expressions. Bounds and aliases
may differ between creation and connection phases. Cleanup enumeration is an
explicit frontend result; a supplied enumeration is checked before use.
These are construction data, never a proof of internal correctness. -/
structure Plan where
  columns : List Column
  groups : ℕ
  destination : ℕ → ℕ → ℕ → String
  finalColumn : String
  terminals : List Terminal
  cleanupOrder : Option (List Node) := none

end Casper.Blocks.DelayTree.Resolved
