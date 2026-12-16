import CasperLean.Blocks.Posedge
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact primitive settings, with no implicit child library calls. -/
theorem posedge_blocks : posedge.blocks =
    [(.inp, .inport 1), (.delay, .delay 1 false), (.inverter, .inverter 0),
      (.logical, .logical .and 2 0), (.out, .outport 1)] := rfl

/-- Exact source wiring: notably the inverter follows the delay. -/
theorem posedge_wires : posedge.wires =
    [⟨.inp, 1, .delay, 1⟩, ⟨.delay, 1, .inverter, 1⟩,
      ⟨.inverter, 1, .logical, 1⟩, ⟨.inp, 1, .logical, 2⟩,
      ⟨.logical, 1, .out, 1⟩] := rfl

theorem posedge_ids_nodup : (posedge.blocks.map Prod.fst).Nodup := by
  simp [posedge]

/-- Every wire is forward in the actual block order; there is no feedback or
hidden scheduling assumption. -/
theorem posedge_wire_order (w : Wire PosedgeV) (hw : w ∈ posedge.wires) :
    (posedge.blocks.map Prod.fst).idxOf w.src <
      (posedge.blocks.map Prod.fst).idxOf w.dst := by
  simp [posedge] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [posedge]

theorem posedge_shape : posedge.blocks.length = 5 ∧ posedge.wires.length = 5 :=
  ⟨rfl, rfl⟩

theorem posedge_ports :
    posedge.blocks.filterMap (fun b => match b.2 with
      | .inport n => some n | _ => none) = [1] ∧
    posedge.blocks.filterMap (fun b => match b.2 with
      | .outport n => some n | _ => none) = [1] := ⟨rfl, rfl⟩

theorem posedge_clean : posedge.clean = posedge := rfl

end Casper.Blocks
