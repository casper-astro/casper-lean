/- Three actual source-order scans of the enclosing fft_biplex wrapper. -/
import CasperLean.Blocks.FftBiplexRunRanks

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fbrMask_complete (p : FftBiplexP) (table : CORTable) :
    corMask table (fbrRank p) 3 0=table.map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : fbrRank p i<3 := by have h := fbrRank_bound p i; omega
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr,true_or,ite_true]

theorem fbrPass_changed (p : FftBiplexP) (table : CORTable)
    (hs : table.size=(fftBiplexRaw p).blocks.length) (pass : ℕ) (hp : pass<3) :
    corChanged (fbrRank p) pass table.size=true := by
  have hsiz : 4<table.size := by
    have h : FftBiplexV.sync∈fbrKeys p := by simp [fbrKeys]
    have hget := (List.getElem?_eq_some_iff.mp (fbrKeys_index p .sync h)).1
    simpa [fbrIndex,hs,fbrRaw_blocks] using hget
  apply decide_eq_true
  have he : pass=0 ∨ pass=1 ∨ pass=2 := by omega
  rcases he with rfl | rfl | rfl
  · refine ⟨4,hsiz,?_⟩
    simpa [fbrIndex,fbrKeyRank] using fbrRank_index p .sync (by simp [fbrKeys])
  · refine ⟨0,by omega,?_⟩
    simpa [fbrIndex,fbrKeyRank] using fbrRank_index p .evenBus (by simp [fbrKeys])
  · refine ⟨2,by omega,?_⟩
    simpa [fbrIndex,fbrKeyRank] using fbrRank_index p .evenSplit (by simp [fbrKeys])

/-- For a nonempty wrapper, the existing source runner resolves inputs,
then both bus creators and children, then splitters and physical outputs. -/
theorem fbrSchedule (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    runSchedule (fftBiplexRaw p) ins T=(fbrValues p ins T).map some := by
  let table := fbrValues p ins T
  let states := fun pass => corMask table (fbrRank p) pass 0
  have hs : table.size=(fftBiplexRaw p).blocks.length := fbrValues_size p ins T
  have h := runSchedule_of_scans (fftBiplexRaw p) ins T 3 states
    (by simp [fbrRaw_blocks,fbrKeys_length,fbrPrefix])
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (fftBiplexRaw p) ins T table (fbrRank p) pass hs
        (fbrEquations p ins T)
        (fbrInputs_ready p T pass · table hs)
        (fbrInputs_blocked p T pass · table hs hb)
      rw [fbrPass_changed p table hs pass hp] at h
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

/-- Exact unrestricted optional-stream run of the original wrapper graph.
Nested core, unscrambler, bus creator and splitters remain their real semantics. -/
theorem fftBiplexRaw_run (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ)
    (hb : 0<fftBiplexBusNum p) :
    (fftBiplexRaw p).run ins T=
      runCollect (fftBiplexRaw p) T ((fbrValues p ins T).map some) := by
  rw [run_eq_schedule,fbrSchedule p ins T hb]

/-- Actual generated source-wrapper semantics with all original child
initializer success conditions retained. The collector is the original
physical-port collector, applied to the proved computed table. -/
theorem fftBiplex_sem_schedule (p : FftBiplexP)
    (hn : 0<p.FFTSize) (hi : 0<p.nInputs) (hs : 0<p.nStreams)
    (hname : fftBiplexDataNamesUnique p=true)
    (core : Netlist BiplexNode) (unscr : Netlist BiplexCplxUnscramblerV)
    (hc : biplexCore (fftBiplexCoreParams p)=.ok core)
    (hu : biplexCplxUnscrambler (fftBiplexUnscramblerParams p)=.ok unscr)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    Netlist.sem fuel (fftBiplex p) ins T=
      runCollect (fftBiplexRaw p) T ((fbrValues p ins T).map some) := by
  rw [fftBiplex_generate_raw p hn hi hname core unscr hc hu]
  exact fftBiplexRaw_run p ins T (Nat.mul_pos hi hs)

end Casper.Blocks
