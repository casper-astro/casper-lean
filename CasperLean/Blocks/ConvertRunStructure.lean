/- Compiled structure of the original eleven-node `convert` circuit. -/
import CasperLean.Blocks.ConvertProofs
import CasperLean.Blocks.SyncDelayRunEngine

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

/-- Primitive order in the unchanged source drawing. In particular the
adder keeps the source's output width, overflow mode, and latency. -/
def cvrPrims (p : ConvertP) : Array Prim :=
  #[.inport 1,.reinterpret .unsigned 0,.concat 2,
    .constant {w:=1} 1 "1",
    .addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency,
    .constant {w:=(p.binPtIn+1).toNat}
      (almostHalf (cvQuant p) (cvChop p))
      (toString (almostHalf (cvQuant p) (cvChop p))),
    .sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false (cvMsb (cvQuant p)),
    .reinterpret .signed (p.binPtIn+1),.reinterpretBp (p.binPtIn+1),
    .logical (cvFn (cvQuant p)) 2 0,.outport 1]

theorem cvr_length (p : ConvertP) : (convertDrawing p).blocks.length=11 := rfl

theorem cvr_prim (p : ConvertP) (i : ℕ) :
    runPrim (convertDrawing p) i = (cvrPrims p)[i]?.getD (.inport 0) := by
  simp [runPrim,convertDrawing,cvrPrims]

/-- Exact numeric source indices and ports of the eleven original wires. -/
theorem cvr_drivers (p : ConvertP) :
    runDrivers (convertDrawing p) =
      #[#[],#[some (0,1)],#[some (1,1),some (9,1)],#[],
        #[some (7,1),some (8,1)],#[],#[some (0,1)],
        #[some (2,1)],#[some (5,1)],#[some (6,1),some (3,1)],#[some (4,1)]] := by
  simp [runDrivers,convertDrawing,Netlist.driver,Prim.arity,
    List.findIdx?_cons,List.find?_cons,List.range_succ]

/-- The source graph accepts exactly one physical input port. -/
theorem cvr_input_max (p : ConvertP) :
    ((convertDrawing p).blocks.filterMap
      (fun x => match x.2 with | .inport m => some m | _ => none)).foldl max 0 = 1 := by
  simp [convertDrawing]

/-- The source graph's sole outport is its final node, index ten. -/
theorem cvr_collect (p : ConvertP) (T : ℕ) (st : RunState) :
    runCollect (convertDrawing p) T st =
      #[((st[10]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,convertDrawing,List.range_succ,List.findIdx?_cons]

end Casper.Convert
