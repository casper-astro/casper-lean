/- Miscellaneous input through the actual resolved coefficient generator. -/
import CasperLean.Blocks.CoeffGenStageThreeResolvedReset

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem coeffGenStageResolved_cosin_misc_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage)
    (ha : p.async=false) (hm : p.misc=true)
    (plan : CoeffGenTablePlan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (t : ℕ) (ht : t≤T) :
    ((cgtCosin (coeffGenStageResolvedContext p stage plan dist words) ins T)[2]?.bind
      (·[t]?)).getD none =
      some ⟨ty,delayed (coeffGenStageLatency p stage) 0 x t⟩ := by
  let child := coeffGenStageSharedCosinP p stage
    (if dist then "distributed RAM" else "BRAM")
  let src := (coeffGenStageCosinSources p stage plan ins T).toArray
  have hb : 2≤child.tableBits := by
    simp [child,coeffGenStageSharedCosinP]; omega
  have hchildmisc : child.misc=true := by
    simp [child,coeffGenStageSharedCosinP,ha,hm]
  have hi (s : ℕ) (hst : s≤T) :
      (src[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩ := by
    simpa [src,coeffGenStageCosinSources,ha,hm,cgtInput,
      show s<T+1 by omega] using hx s hst
  have h := cosinRunSharedResolved_sem_misc_value child dist words hb
    hchildmisc (by rfl) src T ty x hi 64 t ht
  have hq : 2 < (if p.misc ∨ p.async then 3 else 2) := by simp [ha,hm]
  rw [coeffGenStageResolved_lookup_sample p stage plan dist words ins T t 2 hq]
  have hc : cosinLatency child = coeffGenStageLatency p stage := by
    simp [child,coeffGenStageLatency,cosinLatency,coeffGenStageSharedCosinP]
  simpa [Netlist.sem,src,child,hc] using h

/-- In synchronous source mode, output port one carries the original misc
    stream at the actual full coefficient latency, for any declared ROM words. -/
theorem coeffGenStageResolved_sem_misc_value (p : CoeffGenP) (stage : ℕ)
    (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (ha : p.async=false) (hm : p.misc=true)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (words : Array ℕ)
    (ins : Array CGTableStream) (T : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (fuel t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (coeffGen (coeffGenStageParams p stage)
      (coeffGenStageResolvedOverride p stage dist words)) ins T)[1]?.bind
        (·[t]?)).getD none =
      some ⟨ty,delayed (coeffGenStageLatency p stage) 0 x t⟩ := by
  rw [coeffGenStage_sem p stage (by omega) hf
    (coeffGenStageResolvedOverride p stage dist words) plan hp]
  simpa [coeffGenTableRunStreams,coeffGenStageResolvedContext,
    coeffGenStageParams,ha,hm,cgtMisc,cgtAt,cgtNone,run_sample_default] using
      coeffGenStageResolved_cosin_misc_value p stage hs ha hm plan dist words
        ins T ty x hx t ht

end Casper.Blocks
