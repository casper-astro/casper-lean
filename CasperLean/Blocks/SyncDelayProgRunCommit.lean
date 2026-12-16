/- The completed source-order state of the programmable sync delay. -/
import CasperLean.Blocks.SyncDelayProgRunTrace
import CasperLean.Blocks.SyncDelayRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The exact completed state, with both physical input streams and the
source counter feedback evaluated at every cycle of the finite prefix. -/
def sdpFinished (w : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let p := sdpPrims w
  let x := sdpStageSync ins T
  let d := sdpStageDelay ins T
  #[some #[sdpInput ins T 0], some #[sdpInput ins T 1],
    some (runBlockStreams ins T ((p[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[3]?).getD (.inport 0)) []),
    some #[sdrComputed T (sdpCountTrace w x d)],
    some #[sdrComputed T (sdpLogicalTrace w x d)],
    some #[sdrComputed T (sdpRelTrace w x d)],
    some #[sdrComputed T (sdpRel1Trace w x d)],
    some #[sdrComputed T (sdpRelTrace w x d)]]

theorem sdpCommit_expected (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrCommit 9 (runPrim (syncDelayProgDrawing w))
      (runDrivers (syncDelayProgDrawing w)) T (sdpStart w ins T) sdpActive
      (sdpExpected w (sdpStageSync ins T) (sdpStageDelay ins T) T (T+1)) =
      sdpFinished w ins T := by
  simp [sdrCommit,sdpActive,sdpExpected,sdpStart,sdpFinished,sdrComputed,
    sdp_prim,sdpPrims,List.range_succ]

theorem sdpFinished_size (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (sdpFinished w ins T).size=9 := by simp [sdpFinished]

theorem sdpFinished_complete (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ∀ i<9, ((sdpFinished w ins T)[i]!).isSome=true := by
  intro i hi
  interval_cases i <;> simp [sdpFinished]

/-- The actual source drawing has exactly one outport, reading node eight. -/
theorem sdpCollect (w T : ℕ) (st : RunState) :
    runCollect (syncDelayProgDrawing w) T st =
      #[((st[8]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,syncDelayProgDrawing,List.range_succ,List.findIdx?_cons]

end Casper.Blocks
