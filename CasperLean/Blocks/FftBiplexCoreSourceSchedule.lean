/- The original three scans, with an arbitrary actual core initializer. -/
import CasperLean.Blocks.FftBiplexCoreSourceEquations

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Replacing the core result preserves the actual source-order scheduler;
only the values calculated by its library primitive change. -/
theorem fbsSchedule (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T : ℕ) (hb : 0<fftBiplexBusNum p) :
    runSchedule (fftBiplexCoreSourceRaw p core) ins T=(fbsValues p core ins T).map some := by
  let table := fbsValues p core ins T
  let states := fun pass => corMask table (fbrRank p) pass 0
  have hs : table.size=(fftBiplexCoreSourceRaw p core).blocks.length := fbsValues_size p core ins T
  have hs' : table.size=(fftBiplexRaw p).blocks.length := hs.trans (fbsRaw_length p core)
  have h := runSchedule_of_scans (fftBiplexCoreSourceRaw p core) ins T 3 states
    (by simp [fbsRaw_blocks,fbrKeys_length,fbrPrefix])
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (fftBiplexCoreSourceRaw p core) ins T table (fbrRank p) pass hs
        (fbsEquations p core ins T)
        (by intro i hi hr; simpa only [fbsInputs_eq] using fbrInputs_ready p T pass i table hs' hi hr)
        (by intro i hi hr; simpa only [fbsInputs_eq] using fbrInputs_blocked p T pass i table hs' hb hi hr)
      rw [fbrPass_changed p table hs' pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (fbrRank p) 3 0)[i]!).isSome=true
      rw [fbrMask_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,fbrMask_complete] using h

/-- Full optional-stream execution of the literal source wrapper. -/
theorem fftBiplexCoreSourceRaw_run (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    (fftBiplexCoreSourceRaw p core).run ins T=
      runCollect (fftBiplexCoreSourceRaw p core) T ((fbsValues p core ins T).map some) := by
  rw [run_eq_schedule,fbsSchedule p core ins T hb]

end Casper.Blocks
