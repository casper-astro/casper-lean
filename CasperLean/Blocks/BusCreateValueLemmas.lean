import CasperLean.Blocks.BusCreateProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW

/-- The concatenator's actual primitive semantics on the bus_create reinterprets. -/
theorem bc_evalComb_concat (N : ℕ) (hN : 2 ≤ N) (v : ℕ → TV) :
    Prim.evalComb (.concat N) ((List.range N).map fun q => bcUnsigned (v q)) =
      some ⟨{w := ((List.range N).map fun q => (v q).ty.w).sum},
        Casper.concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w))⟩ := by
  simp [Prim.evalComb, Prim.concatOk, bcUnsigned, List.map_map, Function.comp_def, hN]
  simpa [List.foldl_map, bcUnsigned] using
    bc_foldl_concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w)) 0

/-- Exact concatenation in the existing runner's stream-evaluation step. -/
theorem bc_runBlockStreams_concat_value (N T t : ℕ) (hN : 2 ≤ N) (ins : Array (Array (Option TV)))
    (srcs : ℕ → Array (Option TV)) (v : ℕ → TV) (ht : t ≤ T)
    (hv : ∀ q < N, (srcs q)[t]?.getD none = some (bcUnsigned (v q))) :
    ((Netlist.runBlockStreams ins T (.concat N) ((List.range N).map srcs))[0]?.bind
      (·[t]?)).getD none =
      some ⟨{w := ((List.range N).map fun q => (v q).ty.w).sum},
        Casper.concat ((List.range N).map fun q => ((v q).bits,(v q).ty.w))⟩ := by
  have hm : (List.range N).mapM (fun q => (srcs q)[t]?.getD none) =
      some ((List.range N).map fun q => bcUnsigned (v q)) := by
    exact bc_mapM_some (List.range N) _ _ (fun q hq => hv q (List.mem_range.mp hq))
  simp only [Netlist.runBlockStreams, Prim.stateful, Prim.latency,
    Bool.false_eq_true, ↓reduceIte]
  simp [show t < T+1 by omega, List.map_map, Function.comp_def, hm,
    bc_evalComb_concat N hN]

end Casper.Blocks
