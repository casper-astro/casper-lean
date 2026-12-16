/-
  Static shifter_unit subsystem, SID 50, casper_library_flow_control.slx.
  mlib_devel m2025a a56efef5066d816749dc5829c07173ad4dae4bdf.
  The drawing is topologically ordered; source names, ports and all seven
  connections are preserved. Vendor execution is a separate correspondence boundary.
-/
import CasperLean.Core.IndexedRunLemmas

namespace Casper.Blocks.ShifterUnit
open Casper.HW Casper.HW.Netlist

/-- Source mask values after integer expression resolution. No initializer exists. -/
structure Params where
  dataWidth : ℤ := 16
  pinOffset : ℤ := 0
  deriving DecidableEq, Repr

/-- Four public inputs, Slice, Full-precision Mux, enabled Register, public output. -/
def prims (width : ℕ) (offset : ℤ) : Array Prim :=
  #[.inport 1, .inport 2, .inport 3, .inport 4,
    .sliceL width offset false, .mux 2 0, .regRE false true 0, .outport 1]

/-- Zero-based destination slot/port; source output ports remain one-based. -/
def drivers : IndexedDrivers
  | 4, 0 => some (2, 1)
  | 5, 0 => some (0, 1)
  | 5, 1 => some (1, 1)
  | 5, 2 => some (4, 1)
  | 6, 0 => some (5, 1)
  | 6, 1 => some (3, 1)
  | 7, 0 => some (6, 1)
  | _, _ => none

def nodeName : ℕ → String
  | 0 => "sel" | 1 => "prev" | 2 => "pin" | 3 => "reg_en"
  | 4 => "Slice" | 5 => "Mux2" | 6 => "Register1" | 7 => "dout"
  | _ => "unused"

/-- The actual represented circuit; width zero remains the existing primitive's model case. -/
def drawing (width : ℕ) (offset : ℤ) : Netlist ℕ :=
  indexedDrawing (prims width offset) drivers nodeName

/-- Negative widths cannot be represented by the repository primitive's natural width.
This is a Lean resolution diagnostic, not an inferred MATLAB/vendor validation order.
Offset errors are retained in the Slice semantics, including negative offsets. -/
def resolve (p : Params) : Except String (Netlist ℕ) :=
  if p.dataWidth < 0 then .error "shifter_unit: negative resolved data_width"
  else .ok (drawing p.dataWidth.toNat p.pinOffset)

theorem resolve_negative (p : Params) (h : p.dataWidth < 0) :
    resolve p = .error "shifter_unit: negative resolved data_width" := by
  simp [resolve, h]

theorem resolve_nonnegative (p : Params) (h : 0 ≤ p.dataWidth) :
    resolve p = .ok (drawing p.dataWidth.toNat p.pinOffset) := by
  simp [resolve, not_lt.mpr h]

theorem resolve_partition (p : Params) :
    (p.dataWidth < 0 ∧ resolve p = .error "shifter_unit: negative resolved data_width") ∨
    (0 ≤ p.dataWidth ∧ resolve p = .ok (drawing p.dataWidth.toNat p.pinOffset)) := by
  by_cases h : p.dataWidth < 0
  · exact Or.inl ⟨h, resolve_negative p h⟩
  · exact Or.inr ⟨by omega, resolve_nonnegative p (by omega)⟩

theorem mask_defaults : resolve {} = .ok (drawing 16 0) := by rfl

theorem drawing_blocks (width : ℕ) (offset : ℤ) :
    (drawing width offset).blocks =
      [(0,.inport 1),(1,.inport 2),(2,.inport 3),(3,.inport 4),
       (4,.sliceL width offset false),(5,.mux 2 0),(6,.regRE false true 0),(7,.outport 1)] := by
  simp [drawing, indexedDrawing, prims, indexedPrim, List.range_succ]

theorem drawing_wires (width : ℕ) (offset : ℤ) :
    (drawing width offset).wires =
      [⟨2,1,4,1⟩,⟨0,1,5,1⟩,⟨1,1,5,2⟩,⟨4,1,5,3⟩,
       ⟨5,1,6,1⟩,⟨3,1,6,2⟩,⟨6,1,7,1⟩] := by
  simp [drawing, indexedDrawing, prims, indexedPrim, drivers, Prim.arity, List.range_succ]

theorem topological (width : ℕ) (offset : ℤ) :
    IndexedTopological (prims width offset) drivers := by
  intro i hi j hj s q hd
  have hi' : i < 8 := by simpa [prims] using hi
  have hj' : j < 3 := by
    interval_cases i <;> simp [indexedPrim, prims, Prim.arity] at hj <;> omega
  interval_cases i <;> interval_cases j <;> simp [drivers] at hd <;>
    rcases hd with ⟨rfl,rfl⟩ <;> omega

theorem drawing_topological (width : ℕ) (offset : ℤ) :
    RunTopological (drawing width offset) :=
  indexedDrawing_topological _ _ _ (topological width offset)

/-- Exactly four input ports and one output; there are no reset, valid, or handshake ports. -/
theorem public_interface (width : ℕ) (offset : ℤ) :
    ((drawing width offset).blocks.filterMap fun (_,p) =>
      match p with | .inport n => some n | _ => none) = [1,2,3,4] ∧
    ((drawing width offset).blocks.filterMap fun (_,p) =>
      match p with | .outport n => some n | _ => none) = [1] := by
  simp [drawing_blocks]

end Casper.Blocks.ShifterUnit

namespace Casper.Blocks
/-- Public resolved-integer family entry point. -/
def shifterUnit (p : ShifterUnit.Params := {}) : Except String (Casper.HW.Netlist ℕ) :=
  ShifterUnit.resolve p
end Casper.Blocks
