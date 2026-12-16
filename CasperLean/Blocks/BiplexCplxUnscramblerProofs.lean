/- Cleanup and generator factoring of the actual biplex complex unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscrambler
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Every node in both source branches is connected and every input is driven. -/
theorem biplexCplxUnscramblerRaw_clean (p : BiplexCplxUnscramblerP) :
    (biplexCplxUnscramblerRaw p).clean=biplexCplxUnscramblerRaw p := by
  cases hp : p.async
  case false =>
    apply Netlist.clean_eq_self
    · intro blk prim hb j hj
      simp [biplexCplxUnscramblerRaw,hp] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
      all_goals simp [bcuCounter,bcuBarrelPrim,bcuReorderPrim,bcuThreshold,bcuConvert,
        bcuEnableConstant,Prim.arity,hp] at hj
      all_goals have hj5 : j<5 := by omega
      all_goals interval_cases j <;> simp [biplexCplxUnscramblerRaw,Netlist.driver,hp] at *
    · intro blk prim hb
      simp [biplexCplxUnscramblerRaw,hp] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;>
        simp [biplexCplxUnscramblerRaw,hp]

  case true =>
    apply Netlist.clean_eq_self
    · intro blk prim hb j hj
      simp [biplexCplxUnscramblerRaw,hp] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
      all_goals simp [bcuCounter,bcuBarrelPrim,bcuReorderPrim,bcuThreshold,bcuConvert,
        Prim.arity,hp] at hj
      all_goals have hj5 : j<5 := by omega
      all_goals interval_cases j <;> simp [biplexCplxUnscramblerRaw,Netlist.driver,hp] at *
    · intro blk prim hb
      simp [biplexCplxUnscramblerRaw,hp] at hb
      rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;>
        simp [biplexCplxUnscramblerRaw,hp]

/-- If the two original reorder initializers succeed, the parent produces
this exact raw graph. No ideal reordering behavior is assumed. -/
theorem biplexCplxUnscrambler_generate (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (a b : Netlist ReorderV)
    (ha : reorder (bcuReorderParams p false)=.ok a)
    (hb : reorder (bcuReorderParams p true)=.ok b) :
    biplexCplxUnscrambler p=.ok (biplexCplxUnscramblerRaw p) := by
  simp [biplexCplxUnscrambler,hn.ne',ha,hb,biplexCplxUnscramblerRaw_clean]
  rfl

end Casper.Blocks
