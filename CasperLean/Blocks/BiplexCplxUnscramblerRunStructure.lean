/- Compiled source-order driver tables for the actual complex unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Driver indices are those computed by the existing `Netlist.run`. -/
def bcurDrivers (async : Bool) : Array (Array (Option (ℕ × ℕ))) :=
  if async then
    #[#[],#[],#[],#[],#[some (2,1),some (3,1)],#[],#[some (5,1),some (4,1)],
      #[some (6,1)],#[some (7,1),some (2,1),some (0,1),some (1,1),some (3,1)],
      #[some (8,1),some (8,4),some (8,2)],#[some (8,1),some (8,4),some (8,3)],
      #[some (10,1)],#[],#[some (9,1),some (9,2)],#[some (12,1),some (13,1)],
      #[some (14,1)],#[some (15,1),some (9,1),some (9,3),some (10,3),some (10,2)],
      #[some (16,2)],#[some (16,3)],#[some (16,1)],#[some (16,4)]]
  else
    #[#[],#[],#[],#[some (2,1)],#[],#[some (4,1),some (3,1)],#[some (5,1)],
      #[some (6,1),some (2,1),some (0,1),some (1,1)],
      #[some (7,1),some (21,1),some (7,2)],#[some (7,1),some (21,1),some (7,3)],
      #[some (9,1)],#[],#[some (8,1)],#[some (11,1),some (12,1)],#[some (13,1)],
      #[some (14,1),some (8,1),some (8,3),some (9,3)],
      #[some (15,2)],#[some (15,3)],#[some (15,1)],#[some (9,2)],#[some (8,2)],#[]]

@[simp] theorem bcurRaw_length (p : BiplexCplxUnscramblerP) :
    (biplexCplxUnscramblerRaw p).blocks.length=if p.async then 21 else 22 := by
  cases hp : p.async <;> simp [biplexCplxUnscramblerRaw,hp]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- The physical wire list compiles to the displayed source-indexed table. -/
theorem bcurDrivers_eq (p : BiplexCplxUnscramblerP) :
    runDrivers (biplexCplxUnscramblerRaw p)=bcurDrivers p.async := by
  cases hp : p.async <;> simp [runDrivers,biplexCplxUnscramblerRaw,Netlist.driver,
    bcuCounter,bcuThreshold,bcuBarrelPrim,bcuReorderPrim,bcuConvert,bcuEnableConstant,
    Prim.arity,hp,List.findIdx?_cons,List.range_succ,bcurDrivers]

end Casper.Blocks
