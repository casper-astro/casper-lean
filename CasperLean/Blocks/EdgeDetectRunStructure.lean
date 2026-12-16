/- Source graph and structural order for all six edge_detect mask modes. -/
import CasperLean.Blocks.EdgeDetectProofs
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exactly the function selected by the original six source mask branches. -/
def edgeDetectLogic (kind : EdgeKind) (activeHigh : Bool) : LogicFn :=
  match kind, activeHigh with
  | .rising, true => .nor
  | .falling, true => .and
  | .both, true => .xnor
  | .rising, false => .or
  | .falling, false => .nand
  | .both, false => .xor

/-- The five-node graph returned by the original generator after its mask
choice. The initializer does not perform a cleanup pass. -/
def edgeDetectRaw (kind : EdgeKind) (activeHigh : Bool) : Netlist EdgeV where
  blocks := [(.inp, .inport 1), (.delay, .delay 1 false), (.inverter, .inverter 0),
    (.edgeOp, .logical (edgeDetectLogic kind activeHigh) 2 0), (.out, .outport 1)]
  wires := [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
    ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩,
    ⟨.edgeOp, 1, .out, 1⟩]
  name
    | .inp => "in" | .delay => "Delay" | .inverter => "Inverter"
    | .edgeOp => "edge_op" | .out => "out"

/-- All supported mask/polarity choices return precisely this generated
drawing, with the source's actual node and wire order. -/
theorem edgeDetect_generate (kind : EdgeKind) (activeHigh : Bool) :
    edgeDetect kind.mask (edgePolarity activeHigh) = .ok (edgeDetectRaw kind activeHigh) := by
  cases kind <;> cases activeHigh <;> rfl

@[simp] theorem edgeDetectRaw_blocks (kind : EdgeKind) (activeHigh : Bool) :
    (edgeDetectRaw kind activeHigh).blocks =
      [(.inp, .inport 1), (.delay, .delay 1 false), (.inverter, .inverter 0),
        (.edgeOp, .logical (edgeDetectLogic kind activeHigh) 2 0),
        (.out, .outport 1)] := rfl

@[simp] theorem edgeDetectRaw_wires (kind : EdgeKind) (activeHigh : Bool) :
    (edgeDetectRaw kind activeHigh).wires =
      [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
        ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩,
        ⟨.edgeOp, 1, .out, 1⟩] := rfl

/-- The exact block identities are unique for every source mask choice. -/
theorem edgeDetectRaw_ids_nodup (kind : EdgeKind) (activeHigh : Bool) :
    ((edgeDetectRaw kind activeHigh).blocks.map Prod.fst).Nodup := by
  simp [edgeDetectRaw]

/-- Every generated edge points from a lower to a higher actual block index. -/
theorem edgeDetectRaw_wire_order (kind : EdgeKind) (activeHigh : Bool)
    (w : Wire EdgeV) (hw : w ∈ (edgeDetectRaw kind activeHigh).wires) :
    ((edgeDetectRaw kind activeHigh).blocks.map Prod.fst).idxOf w.src <
      ((edgeDetectRaw kind activeHigh).blocks.map Prod.fst).idxOf w.dst := by
  simp [edgeDetectRaw] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [edgeDetectRaw]

/-- The original graph has five blocks and five wires in all six modes. -/
theorem edgeDetectRaw_shape (kind : EdgeKind) (activeHigh : Bool) :
    (edgeDetectRaw kind activeHigh).blocks.length = 5 ∧
      (edgeDetectRaw kind activeHigh).wires.length = 5 := by
  exact ⟨rfl, rfl⟩

/-- All five blocks survive the ordinary cleanup pass. This is a structural
property; the original edge_detect initializer itself returns the raw graph. -/
theorem edgeDetectRaw_clean (kind : EdgeKind) (activeHigh : Bool) :
    (edgeDetectRaw kind activeHigh).clean = edgeDetectRaw kind activeHigh := by
  cases kind <;> cases activeHigh <;> rfl

end Casper.Blocks
