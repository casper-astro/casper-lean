/- Exact table-mode scheduler and physical output collection. -/
import CasperLean.Blocks.CoeffGenTableRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Both control ports need a third pass because their concatenator follows cosin. -/
def cgtPasses (c : CGTableContext) : ℕ := if c.p.async ∧ c.p.misc then 3 else 2

set_option maxHeartbeats 1000000 in
/-- Complete source scheduler, with the original two- or three-scan ordering. -/
theorem coeffGenTableDrawing_schedule (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) :
    runSchedule c.graph ins T = cgtState c ins T (cgtPasses c) := by
  let states : ℕ → RunState := fun i =>
    if i=0 then Array.replicate c.graph.blocks.length none else cgtState c ins T i
  have h := runSchedule_of_scans c.graph ins T (cgtPasses c) states
    (by rw [cgt_length]; cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;> simp [cgtPasses,ha,hm])
    (by simp [states])
    (by
      intro i hi
      have hi3 : i<3 := by cases ha : c.p.async <;> cases hm : c.p.misc <;> simp [cgtPasses,ha,hm] at hi <;> omega
      interval_cases i
      · simpa [states] using cgt_scan0 c ins T
      · simpa [states] using cgt_scan1 c ins T
      · have ha : c.p.async = true := by cases hx : c.p.async <;> cases hm : c.p.misc <;> simp_all [cgtPasses]
        have hm : c.p.misc = true := by cases hx : c.p.misc <;> simp_all [cgtPasses]
        simpa [states] using cgt_scan2 c ins T ha hm)
    (by
      cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
        simp [states,cgtPasses,cgtState,cgtNodes,cgtRank,cgt_length,ha,hm,ho])
    (by
      intro i hi
      have hi14 : i<14 := by
        rw [cgt_length] at hi
        cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
          simp [ha,hm,ho] at hi <;> omega
      interval_cases i <;> cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
        simp_all [states,cgtPasses,cgtState,cgtNodes,cgtRank,cgtValue,cgt_length])
  cases ha : c.p.async <;> cases hm : c.p.misc <;> simpa [states,cgtPasses,ha,hm] using h

/-- Original graph run, including missing/type-changing streams and the actual cosin child. -/
theorem coeffGenTableDrawing_run (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) :
    c.graph.run ins T = coeffGenTableRunStreams c ins T := by
  rw [run_eq_schedule,coeffGenTableDrawing_schedule]
  cases ha : c.p.async <;> cases hm : c.p.misc <;> cases ho : c.plan.inorder <;>
    simp [runCollect,CGTableContext.graph,coeffGenTableDrawing,coeffGenTableRunStreams,
      cgtPasses,cgtState,cgtNodes,cgtRank,cgtValue,ha,hm,ho,
      coeffGenTablePack,coeffGenStaticPack,coeffGenTableReverse,coeffGenTableLookup,
      List.range_succ,List.findIdx?_cons,cgtValid,cgtMisc,cgtAt,cgtNone]

end Casper.Blocks
