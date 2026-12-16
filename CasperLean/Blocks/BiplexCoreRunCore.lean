import CasperLean.Blocks.BiplexCoreRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Every synchronous parent wire points to an earlier source-order block. -/
theorem bcsRaw_topological (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ha : p.async=false)
    (hf : 1≤p.FFTSize) :
    RunTopological (bcsRaw p children) := by
  intro i hi j hj src port hd
  have hi' : i < (bcsKeys p).length := by simpa [bcsRaw] using hi
  let key := (bcsKeys p)[i]'hi'
  have hk : key ∈ bcsKeys p := List.getElem_mem hi'
  have hidx0 := bcs_index_at p i hi'
  have hidx : bcsIndex p key = i := by
    simpa [key,List.getElem?_eq_getElem hi'] using hidx0
  have hprim := bcsRaw_runPrim p children key hk
  rw [hidx] at hprim
  rw [hprim] at hj
  have hjd : j < (bcsDepsAt p key).length := by
    rw [bcsDepsAt_length p children key hk]
    exact hj
  have hrow := bcsRaw_runDrivers p children ha hf key hk
  rw [hidx] at hrow
  have hisz : i < (runDrivers (bcsRaw p children)).size := by
    simpa [runDrivers,bcsRaw] using hi
  rw [Array.getElem?_eq_some_getElem! _ i hisz] at hrow
  have hrow' := Option.some.inj hrow
  rw [hrow'] at hd
  simp [hjd] at hd
  have hsrc : src = bcsIndex p (bcsDepsAt p key)[j].1 := by
    exact hd.1.symm
  have hlt := bcsDepsAt_index_lt p key hk (bcsDepsAt p key)[j]
    (List.getElem_mem hjd)
  omega

end Casper.Blocks
