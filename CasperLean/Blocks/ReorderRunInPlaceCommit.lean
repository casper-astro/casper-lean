import CasperLean.Blocks.ReorderRunInPlacePrune
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Committing the original residual always records a computed stream table,
including unresolved replay cells which the actual scheduler turns into missing samples. -/
theorem reorderInPlaceCommit_complete (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (v : SDRTrace) :
    (sdrCommit (34+reorderInPlaceExtra bramMap)
      (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
      (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
      (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap) v).map Option.isSome =
      Array.replicate (34+reorderInPlaceExtra bramMap) true := by
  cases bramMap <;> simp [sdrCommit,reorderInPlaceActive,reorderInPlaceExtra,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceStart,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Id.run,pure,bind,Bind.bind]
  all_goals rfl

/-- Literal physical collector after the original residual commit. Inactive
sync/valid streams are retained; data comes from the residual outport row. -/
theorem reorderInPlaceCommit_collect (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (v : SDRTrace) :
    runCollect (reorderSyncInPlaceRaw map ml bl fl bramMap) T
      (sdrCommit (34+reorderInPlaceExtra bramMap)
        (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
        (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
        (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap) v) =
      #[((reorderInPlaceStart map ml bl fl bramMap ins T)[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        ((reorderInPlaceStart map ml bl fl bramMap ins T)[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (((v[16]!).map (fun s => s.map (·.getD none)))[0]?).getD (Array.replicate (T+1) none)] := by
  rw [reorderInPlace_collect]
  cases bramMap <;> simp [sdrCommit,reorderInPlaceActive,reorderInPlaceExtra,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceStart,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Id.run,pure,bind,Bind.bind]

end Casper.Blocks
