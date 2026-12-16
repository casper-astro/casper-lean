/-
  The fixed deprecated `casper_library_misc/edge`, SLX SID 51, at
  mlib_devel a56efef5066d816749dc5829c07173ad4dae4bdf.
  This is not the configurable `edge_detect` (SID 56).

  Source: casper_library/casper_library_misc.slx,
  simulink/systems/system_51.xml. There are no mask parameters and no
  construction callback; initialization only displays a deprecation warning.
-/
import CasperLean.Core.Netlist

namespace Casper.Blocks
open Casper.HW

/-- The four exact source instances, in their stored order. -/
inductive EdgeFixedV | inp | delay | logical | out
  deriving DecidableEq, Repr

/-- Fixed source drawing. Delay4 drives XOR input 1; the current input drives
input 2. No enable, reset, validity or backpressure port is present.
The primitive's zero startup is a Lean convention, not a proof about vendor
initialization. -/
def edge : Netlist EdgeFixedV where
  blocks := [(.inp, .inport 1), (.delay, .delay 1 false),
    (.logical, .logical .xor 2 0), (.out, .outport 1)]
  wires := [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .logical, 2⟩,
    ⟨.delay, 1, .logical, 1⟩, ⟨.logical, 1, .out, 1⟩]
  name
    | .inp => "in"
    | .delay => "Delay4"
    | .logical => "Logical3"
    | .out => "out"

/-- The source graph, with all internal primitive parameters represented by
the existing Netlist API. There are no `Prim.lib` assumptions or child callbacks. -/
theorem edge_structure :
    edge.blocks = [(.inp, .inport 1), (.delay, .delay 1 false),
      (.logical, .logical .xor 2 0), (.out, .outport 1)] ∧
    edge.wires = [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .logical, 2⟩,
      ⟨.delay, 1, .logical, 1⟩, ⟨.logical, 1, .out, 1⟩] ∧
    edge.name .inp = "in" ∧ edge.name .delay = "Delay4" ∧
    edge.name .logical = "Logical3" ∧ edge.name .out = "out" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exactly one public input and one public output; no sideband ports. -/
theorem edge_ports :
    edge.blocks.filterMap (fun (_, p) => match p with
      | .inport n => some n | _ => none) = [1] ∧
    edge.blocks.filterMap (fun (_, p) => match p with
      | .outport n => some n | _ => none) = [1] := by
  exact ⟨rfl, rfl⟩

/-- Exact one-cycle storage and zero-latency, two-input XOR. -/
theorem edge_primitive_parameters :
    (Prim.delay 1 false).params = [("latency", "1"), ("reg_retiming", "off")] ∧
    (Prim.logical .xor 2 0).params = [("logical_function", "XOR"),
      ("inputs", "2"), ("latency", "0"), ("precision", "Full")] ∧
    (Prim.delay 1 false).arity = 1 ∧
    (Prim.logical .xor 2 0).arity = 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem edge_ids_nodup : (edge.blocks.map Prod.fst).Nodup := by
  simp [edge]

/-- Source order is acyclic, including the precise destination-port wiring. -/
theorem edge_wire_order (w : Wire EdgeFixedV) (hw : w ∈ edge.wires) :
    (edge.blocks.map Prod.fst).idxOf w.src <
      (edge.blocks.map Prod.fst).idxOf w.dst := by
  simp [edge] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp [edge]

/-- No node is pruned by the repository cleanup operation. The original
static source itself does not run a graph-building initializer. -/
theorem edge_clean : edge.clean = edge := rfl

end Casper.Blocks
