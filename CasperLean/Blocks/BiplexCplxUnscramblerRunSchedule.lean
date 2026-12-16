/- Certified scans of the actual complex-unscrambler scheduler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerRunEquations

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

def bcurPasses (p : BiplexCplxUnscramblerP) : ℕ := if p.async then 1 else 2

theorem bcurRank_bound (p : BiplexCplxUnscramblerP) (i : ℕ) :
    bcurRank p.async i<bcurPasses p := by
  cases hp : p.async <;> simp [bcurRank,bcurPasses,hp]
  split_ifs <;> omega

theorem bcurMask_complete (p : BiplexCplxUnscramblerP) (table : CORTable) :
    corMask table (bcurRank p.async) (bcurPasses p) 0=table.map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr := bcurRank_bound p i
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr,true_or,ite_true]

theorem bcurPass_changed (p : BiplexCplxUnscramblerP) (table : CORTable)
    (hs : table.size=(biplexCplxUnscramblerRaw p).blocks.length)
    (pass : ℕ) (hp : pass<bcurPasses p) :
    corChanged (bcurRank p.async) pass table.size=true := by
  apply decide_eq_true
  cases ha : p.async
  · have he : pass=0 ∨ pass=1 := by simp [bcurPasses,ha] at hp; omega
    rcases he with rfl | rfl
    · exact ⟨0,by simp [hs,ha],by simp [bcurRank]⟩
    · exact ⟨8,by simp [hs,ha],by simp [bcurRank]⟩
  · have he : pass=0 := by simp [bcurPasses,ha] at hp; omega
    subst pass
    exact ⟨0,by simp [hs,ha],by simp [bcurRank]⟩

/-- The real source-order runner finishes after one asynchronous or two
synchronous scans; the latter first resolves the late enable Constant. -/
theorem bcurSchedule (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) :
    runSchedule (biplexCplxUnscramblerRaw p) ins T=bcurTable p ins T := by
  let table := bcurValues p ins T
  let states := fun pass => corMask table (bcurRank p.async) pass 0
  have hs : table.size=(biplexCplxUnscramblerRaw p).blocks.length := bcurValues_size p ins T
  have h := runSchedule_of_scans (biplexCplxUnscramblerRaw p) ins T (bcurPasses p) states
    (by cases hp : p.async <;> simp [bcurPasses,hp])
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (biplexCplxUnscramblerRaw p) ins T table (bcurRank p.async) pass hs
        (bcurEquations p ins T)
        (bcurInputs_ready p T pass · table hs)
        (bcurInputs_blocked p T pass · table hs)
      rw [bcurPass_changed p table hs pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (bcurRank p.async) (bcurPasses p) 0)[i]!).isSome=true
      rw [bcurMask_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,bcurTable,bcurMask_complete] using h

end Casper.Blocks
