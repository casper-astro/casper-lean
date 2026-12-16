/-
  Static `casper_library_misc/posedge`, SID 101, at mlib_devel m2025a
  a56efef5066d816749dc5829c07173ad4dae4bdf.  The inverter consumes the
  delayed input (unlike the separate edge_detect subsystem).
-/
import CasperLean.Blocks.EdgeDetectProofs

namespace Casper.Blocks
open Casper.HW

/-- The five child identities in the pinned static subsystem. -/
inductive PosedgeV | inp | delay | inverter | logical | out
  deriving DecidableEq, Repr

/-- Exact resolved source graph. The source has no configurable mask parameter,
enable, reset, validity or other sideband. The warning callback does not edit it. -/
def posedge : Netlist PosedgeV where
  blocks := [(.inp, .inport 1), (.delay, .delay 1 false), (.inverter, .inverter 0),
    (.logical, .logical .and 2 0), (.out, .outport 1)]
  wires := [⟨.inp, 1, .delay, 1⟩, ⟨.delay, 1, .inverter, 1⟩,
    ⟨.inverter, 1, .logical, 1⟩, ⟨.inp, 1, .logical, 2⟩,
    ⟨.logical, 1, .out, 1⟩]
  name
    | .inp => "In" | .delay => "Delay" | .inverter => "Inverter"
    | .logical => "Logical" | .out => "Out"

/-- Independent Boolean rising-transition predicate. -/
def posedgeSpec (now previous : Bool) : Bool := now && !previous

/-- Previous wall-clock sample; false at startup is the Lean delay convention.
The pinned vendor instance does not serialize an initial value. -/
def posedgePrevious (x : ℕ → Bool) (t : ℕ) : Bool :=
  if t = 0 then false else x (t - 1)

/-- Independent word-level specification of width-limited complement of the
previous word, followed by bitwise AND with the current word. It also records
the executable model's extension to noncanonical words and all metadata. -/
def posedgeWordValue (now past : TV) : TV :=
  ⟨past.ty, (List.range past.ty.w).foldl (fun a i => a +
    if (decide ((2^past.ty.w - 1 - past.bits) / 2^i % 2 = 1) &&
        decide (now.bits / 2^i % 2 = 1)) then 2^i else 0) 0⟩

/-- Independent total optional-word contract. A missing current sample gates
the delay, missing prior samples propagate, and unequal types are rejected by
the logical node. `none` is a Lean convention, not a physical stall/valid port. -/
def PosedgeWordContract (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  let past ← if t = 0 then some {now with bits := 0} else x (t - 1)
  if now.ty = past.ty then some (posedgeWordValue now past) else none

/-- Independent observation of the delay memory, including the current-sample
guard of the repository's acyclic delay primitive. -/
def PosedgeMemory (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  if t = 0 then some {now with bits := 0} else x (t - 1)

/-- Exhaustive truth table of the sole resolved Boolean configuration. -/
theorem posedge_truth_table :
    posedgeSpec false false = false ∧ posedgeSpec true false = true ∧
    posedgeSpec false true = false ∧ posedgeSpec true true = false := by decide

end Casper.Blocks
