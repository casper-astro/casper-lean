/- Actual source scheduling ranks and blocked/ready dependencies. -/
import CasperLean.Blocks.BiplexCplxUnscramblerRunStructure
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

def bcurRank (async : Bool) (i : ℕ) : ℕ :=
  if async then 0 else if i<8 ∨ i=11 ∨ i=21 then 0 else 1

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem bcurDriver_ready (p : BiplexCplxUnscramblerP)
    (i : ℕ) (hi : i<(biplexCplxUnscramblerRaw p).blocks.length)
    (j : ℕ) (hj : j<(runPrim (biplexCplxUnscramblerRaw p) i).arity)
    (src port : ℕ)
    (hd : ((runDrivers (biplexCplxUnscramblerRaw p))[i]!)[j]?.getD none=some (src,port)) :
    src<(biplexCplxUnscramblerRaw p).blocks.length ∧
    (bcurRank p.async src < bcurRank p.async i ∨
      (bcurRank p.async src = bcurRank p.async i ∧ src < i)) := by
  cases hp : p.async
  · have hi' : i<22 := by simpa [hp] using hi
    interval_cases i
    all_goals simp [runPrim,biplexCplxUnscramblerRaw,hp,bcuCounter,bcuThreshold,
      bcuBarrelPrim,bcuReorderPrim,bcuConvert,bcuEnableConstant,Prim.arity] at hj
    all_goals have hj5 : j<5 := by omega
    all_goals interval_cases j
    all_goals try solve | omega
    all_goals simp [bcurDrivers_eq,bcurDrivers,hp] at hd
    all_goals rcases hd with ⟨rfl,rfl⟩
    all_goals simp [bcurRank,hp]
  · have hi' : i<21 := by simpa [hp] using hi
    interval_cases i
    all_goals simp [runPrim,biplexCplxUnscramblerRaw,hp,bcuCounter,bcuThreshold,
      bcuBarrelPrim,bcuReorderPrim,bcuConvert,Prim.arity] at hj
    all_goals have hj5 : j<5 := by omega
    all_goals interval_cases j
    all_goals try solve | omega
    all_goals simp [bcurDrivers_eq,bcurDrivers,hp] at hd
    all_goals rcases hd with ⟨rfl,rfl⟩
    all_goals simp [bcurRank,hp]

/-- The scan can read every dependency of a node at its source rank. -/
theorem bcurInputs_ready (p : BiplexCplxUnscramblerP) (T pass i : ℕ)
    (table : CORTable) (hs : table.size=(biplexCplxUnscramblerRaw p).blocks.length)
    (hi : i<table.size) (hr : bcurRank p.async i=pass) :
    runInputs (biplexCplxUnscramblerRaw p) T
      (corMask table (bcurRank p.async) pass i) i =
    runInputs (biplexCplxUnscramblerRaw p) T (table.map some) i := by
  apply runInputs_congr
  intro j hj src port hd
  have hh := bcurDriver_ready p i (by omega) j hj src port hd
  have hsrc : src<table.size := by omega
  have hready : corReady (bcurRank p.async) pass i src := by
    unfold corReady
    rw [←hr]
    exact hh.2
  rw [corMask_get]
  simp [hready,hsrc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
/-- A later-rank node has an unresolved source in the current scan. -/
theorem bcurInputs_blocked (p : BiplexCplxUnscramblerP) (T pass i : ℕ)
    (table : CORTable) (hs : table.size=(biplexCplxUnscramblerRaw p).blocks.length)
    (hi : i<table.size) (hr : pass<bcurRank p.async i) :
    runInputs (biplexCplxUnscramblerRaw p) T
      (corMask table (bcurRank p.async) pass i) i=none := by
  cases hp : p.async
  · have hp0 : pass=0 := by
      have hh : bcurRank p.async i≤1 := by simp [bcurRank,hp]; split_ifs <;> omega
      omega
    subst pass
    have hi' : i<22 := by simpa [hp] using (show i<(biplexCplxUnscramblerRaw p).blocks.length by omega)
    interval_cases i
    all_goals simp [bcurRank,hp] at hr
    all_goals unfold runInputs
    all_goals rw [bcurDrivers_eq]
    all_goals simp [runPrim,biplexCplxUnscramblerRaw,hp,bcuCounter,bcuThreshold,
      bcuBarrelPrim,bcuReorderPrim,bcuConvert,bcuEnableConstant,Prim.arity,
      bcurDrivers,List.range_succ,corMask_get,corReady,bcurRank]
  · simp [bcurRank,hp] at hr

end Casper.Blocks
