/- Actual stage cosin binding in the packed half-cycle branch. -/
import CasperLean.Blocks.CoeffGenStageSharedInputs
import CasperLean.Blocks.CoeffGenStagePackedMask

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Actual library-node samples from the source's parsed packed cosin child. -/
theorem coeffGenStage_packed_lookup_sample (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (bram : String) (hbram : plan.cosinParams.lookup "bram"=some bram)
    (hpack : plan.cosinParams.lookup "pack"=some "on") (hstore : plan.cosinParams.lookup "store"=some "1")
    (ins : Array CGTableStream) (T t q : ℕ) (hq : q<2) :
    ((cgtCosin (coeffGenStageContext p stage plan) ins T)[q]?.bind (·[t]?)).getD none =
      ((Netlist.sem 64 (cosin (coeffGenStagePackedCosinP p stage bram))
        (coeffGenStageCosinSources p stage plan ins T).toArray T)[q]?.bind (·[t]?)).getD none := by
  unfold cgtCosin coeffGenTableLookup
  have hn : q < (if (coeffGenStageContext p stage plan).p.misc ∨ (coeffGenStageContext p stage plan).p.async then 3 else 2) := by
    cases ha : p.async <;> cases hm : p.misc <;>
      simp [coeffGenStageContext,coeffGenStageParams,ha,hm] <;> omega
  rw [run_lib_sample _ _ _ _ _ _ _ _ q t hn]
  simp only [coeffGenStageContext,coeffGenStageParams,coeffGenStageCosinSources,
    coeffGenStage_packed_cosin_sem p stage hs hf plan hp bram hbram hpack hstore]
  rfl

end Casper.Blocks
