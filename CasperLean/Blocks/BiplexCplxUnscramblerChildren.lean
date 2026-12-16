/- Actual child runners selected by the source maps, with initialization proved. -/
import CasperLean.Blocks.BiplexCplxUnscramblerInit
import CasperLean.Blocks.ReorderRunOrder1Proofs
import CasperLean.Blocks.ReorderRunOrder2Proofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact optional output streams of the source-selected reorder graph. -/
def bcuReorderOutputs (p : BiplexCplxUnscramblerP) (swap : Bool)
    (ins : Array BcuStream) (T : ℕ) : Array BcuStream :=
  if swap=false ∧ p.FFTSize≤2 then
    reorderO1Outputs (bcuMap p swap) (bcuMapLatency p) p.bramLatency 0 ins T
  else reorderO2Outputs (bcuMap p swap) (bcuMapLatency p) p.bramLatency 0 (bcuBramMap p) ins T

/-- Both real child runners, including the identity-map branch, with their
compute_order, power-of-two and generator-success conditions discharged. -/
theorem bcuReorder_sem (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0 < p.FFTSize)
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) :
    Netlist.sem fuel (reorder (bcuReorderParams p swap)) ins T=bcuReorderOutputs p swap ins T := by
  rw [bcuReorder_generate p swap hn]
  unfold bcuReorderDrawing bcuReorderOutputs
  split_ifs
  · exact reorderO1_run _ _ _ _ ins T
  · exact reorderO2_run _ _ _ _ _ ins T

/-- Each source-selected child has all three original physical outputs. -/
theorem bcuReorder_sem_size (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0 < p.FFTSize)
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) :
    (Netlist.sem fuel (reorder (bcuReorderParams p swap)) ins T).size=3 := by
  rw [bcuReorder_sem p swap hn]
  unfold bcuReorderOutputs
  split_ifs <;> rfl

/-- The parent's three-port library wrapper preserves every actual child output. -/
theorem bcuReorderPrim_run (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0 < p.FFTSize)
    (ins : Array BcuStream) (T : ℕ) (srcs : List BcuStream) :
    runBlockStreams ins T (bcuReorderPrim p swap) srcs=bcuReorderOutputs p swap srcs.toArray T := by
  unfold bcuReorderPrim
  simp only [runBlockStreams,bcuReorder_sem p swap hn]
  unfold bcuReorderOutputs
  split_ifs <;> simp [reorderO1Outputs,reorderO2Outputs,List.range_succ]

end Casper.Blocks
