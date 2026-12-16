import CasperLean.Fixed.BusExpand.Contract
import CasperLean.Fixed.BusCreate.Contract
import CasperLean.Blocks.BusMuxCompletePacking
import CasperLean.Core.BusAlgebra

namespace Casper.Fixed.BusScale
open Casper.HW Casper.Blocks

/-- One evaluation of the two zero-latency Xilinx blocks, including Boolean inputs. -/
theorem scale_cast (x : TV) (f : Int) :
    let scaled := (Prim.scale f).evalComb [x]
    scaled = some ⟨{x.ty with bp := x.ty.bp - f}, x.bits⟩ ∧
    scaled.bind (fun y => (Prim.reinterpret .unsigned 0).evalComb [y]) =
      some ⟨{w := x.ty.w}, x.bits⟩ := ⟨rfl,rfl⟩

def pack (g : Netlist BC) (xs : List (Option TV)) : Option TV :=
  BusCreate.sample (g.run (xs.map (fun x => #[x])).toArray 0) 0 0

/-- The actual child runner, including the singleton bypass and missing inputs. -/
theorem pack_correct (xs : List (Option TV)) (hn : 0 < xs.length) :
    pack (BusCreate.drawing xs.length) xs = busPackOptional xs := by
  let ins := (xs.map (fun x => #[x])).toArray
  change BusCreate.sample (BusCreate.run xs.length ins 0) 0 0 = _
  rw [BusCreate.run_eq _ _ _ 0, BusCreate.sample,
    busCreate_optional_sample _ hn _ _ _ _ (by omega)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [ins, hi]

end Casper.Fixed.BusScale
