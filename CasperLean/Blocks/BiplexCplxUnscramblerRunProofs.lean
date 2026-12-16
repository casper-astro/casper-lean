/- Physical outputs of the actual complex-unscrambler scheduler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerRunSchedule

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem bcurCollect (p : BiplexCplxUnscramblerP) (T : ℕ) (st : RunState) :
    runCollect (biplexCplxUnscramblerRaw p) T st=
      if p.async then
        #[(st[17]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
          (st[18]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
          (st[19]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
          (st[20]!.bind (·[0]?)).getD (Array.replicate (T+1) none)]
      else
        #[(st[16]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
          (st[17]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
          (st[18]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  cases hp : p.async <;> simp [runCollect,biplexCplxUnscramblerRaw,hp,
    bcuCounter,bcuThreshold,bcuBarrelPrim,bcuReorderPrim,bcuConvert,bcuEnableConstant,
    List.findIdx?_cons,List.range_succ]

/-- Exact parent run for arbitrary optional, type-varying input streams. Its
barrel and reorder library calls are those of the original generated children. -/
theorem biplexCplxUnscramblerRaw_run (p : BiplexCplxUnscramblerP)
    (ins : Array BcuStream) (T : ℕ) :
    (biplexCplxUnscramblerRaw p).run ins T=bcurOutputs p ins T := by
  rw [run_eq_schedule,bcurSchedule,bcurCollect]
  cases hp : p.async <;> simp [bcurTable,bcurValues,biplexCplxUnscramblerRaw,hp,
    bcurValue,bcurOutputs,bcurAt]

/-- Actual generated library semantics, provided both original reorder
initializers succeed. This is a runner statement, not ideal reorder behavior. -/
theorem biplexCplxUnscrambler_sem (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (a b : Netlist ReorderV)
    (ha : reorder (bcuReorderParams p false)=.ok a)
    (hb : reorder (bcuReorderParams p true)=.ok b)
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) :
    Netlist.sem fuel (biplexCplxUnscrambler p) ins T=bcurOutputs p ins T := by
  rw [biplexCplxUnscrambler_generate p hn a b ha hb]
  exact biplexCplxUnscramblerRaw_run p ins T

/-- Both source branches have exactly their physical output count. -/
theorem biplexCplxUnscrambler_sem_size (p : BiplexCplxUnscramblerP)
    (hn : 0<p.FFTSize) (a b : Netlist ReorderV)
    (ha : reorder (bcuReorderParams p false)=.ok a)
    (hb : reorder (bcuReorderParams p true)=.ok b)
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) :
    (Netlist.sem fuel (biplexCplxUnscrambler p) ins T).size=if p.async then 4 else 3 := by
  rw [biplexCplxUnscrambler_sem p hn a b ha hb]
  cases hp : p.async <;> simp [bcurOutputs,hp]

end Casper.Blocks
