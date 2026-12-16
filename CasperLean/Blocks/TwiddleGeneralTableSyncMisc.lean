/- The synchronous source misc path forwards arbitrary raw words. Its actual
cosin delay has no enable-prepend/trailing-slice fit requirement. -/
import CasperLean.Blocks.TwiddleGeneralTableMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual synchronous forwarding from the concrete cosin child. -/
theorem tgt_stage_sync_misc_of_cosin (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (ha : p.async=false) (hm : p.misc=true) (ins : Array CGTableStream)
    (T t w L : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩)
    (H : ∀ (src : Array CGTableStream) (ty : Ty) (y : ℕ → ℕ),
      (∀ s≤T, (src[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) →
      ((coeffGenTableCosin plan none src T)[2]?.bind (·[t]?)).getD none=
        some ⟨ty,delayed L 0 y t⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[1]?.bind
      (·[t]?)).getD none=some ⟨{w:=w},delayed L 0 x t⟩ := by
  let c := coeffGenStageContext p stage plan
  let src := (coeffGenStageCosinSources p stage plan ins T).toArray
  have hi : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩ := by
    intro s hs
    simpa [src,coeffGenStageCosinSources,ha,hm,tgt_cgtInput_sample _ _ _ _ hs] using hx s hs
  have hc : ((cgtCosin c ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=w},delayed L 0 x t⟩ := by
    unfold cgtCosin coeffGenTableLookup
    rw [run_lib_sample _ _ _ _ _ _ _ _ 2 t (by simp [c,coeffGenStageContext,coeffGenStageParams,hm])]
    simpa [c,src,coeffGenStageContext,coeffGenStageParams,coeffGenStageCosinSources] using
      H src {w:=w} x hi
  simpa [coeffGenTableRunStreams,c,coeffGenStageContext,coeffGenStageParams,
    cgtMisc,cgtAt,cgtNone,ha,hm,run_sample_default] using hc

/-- Half-cycle shared storage: misc is an ordinary full pipeline delay, independent
of reset/theta availability. -/
theorem tgt_stage_shared_sync_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbr : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "1")
    (ha : p.async=false) (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (ht : t ≤ T)
    (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[1]?.bind (·[t]?)).getD none=
        some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  apply tgt_stage_sync_misc_of_cosin p stage plan ha hm ins T t w _ x hx
  intro src ty y hy
  rw [coeffGenStage_shared_cosin_sem p stage (by omega) hf plan hp _ hbr hpack hstore]
  let child := coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hchild : CosinRunHalfShared child := by constructor <;> rfl
  have hb : 2 ≤ child.tableBits := by simp [child,coeffGenStageSharedCosinP]; omega
  have h := cosinRunShared_sem_misc_value child dist hb
    (by simp [child,coeffGenStageSharedCosinP,hm]) rfl src T ty y hy hchild rfl 64 t ht
  simpa [child,coeffGenStageSharedCosinP,cosinLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- The repacked source branch has the same independent misc latency. -/
theorem tgt_stage_packed_sync_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbr : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "on") (hstore : plan.cosinParams.lookup "store"=some "1")
    (ha : p.async=false) (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (ht : t ≤ T)
    (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[1]?.bind (·[t]?)).getD none=
        some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  apply tgt_stage_sync_misc_of_cosin p stage plan ha hm ins T t w _ x hx
  intro src ty y hy
  rw [coeffGenStage_packed_cosin_sem p stage (by omega) hf plan hp _ hbr hpack hstore]
  let child := coeffGenStagePackedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hchild : CosinRunPackedHalf child := by constructor <;> rfl
  have hb : 2 ≤ child.tableBits := by simp [child,coeffGenStagePackedCosinP]; omega
  have hbr' : child.bram="BRAM" ∨ child.bram="distributed RAM" := by cases dist <;> simp [child,coeffGenStagePackedCosinP]
  have h := cosinRunPackedHalf_sem_misc_value child hb
    (by simp [child,coeffGenStagePackedCosinP,hm]) rfl src T ty y hy hchild hbr' 64 t ht
  simpa [child,coeffGenStagePackedCosinP,cosinLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- Quarter storage retains its endpoint behavior for data; misc still uses the
actual ordinary delay chain, independently of that reflected address. -/
theorem tgt_stage_quarter_sync_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbr : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2")
    (ha : p.async=false) (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (ht : t ≤ T)
    (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[1]?.bind (·[t]?)).getD none=
        some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  apply tgt_stage_sync_misc_of_cosin p stage plan ha hm ins T t w _ x hx
  intro src ty y hy
  rw [coeffGenStage_quarter_cosin_sem p stage (by omega) hf plan hp _ hbr hpack hstore]
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hchild : CosinRunQuarterShared child := by constructor <;> rfl
  have hb : 2 ≤ child.tableBits := by simp [child,coeffGenStageQuarterCosinP]; omega
  have h := cosinRunQuarterShared_sem_misc_value child dist hb
    (by simp [child,coeffGenStageQuarterCosinP,hm]) rfl src T ty y hy hchild rfl 64 t ht
  simpa [child,coeffGenStageQuarterCosinP,cosinLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- All stock source-selected table layouts preserve the actual misc delay. -/
theorem tgt_stage_default_sync_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan)
    (ha : p.async=false) (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (ht : t ≤ T)
    (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  rcases storage with ⟨hst,hpk,hbr|hbr⟩ | ⟨hst,hpk,hbr⟩ | ⟨hst,hpk,hbr⟩
  · exact tgt_stage_shared_sync_misc p stage hs hf plan hp true hbr hpk hst ha hm ins T t w ht x hx
  · exact tgt_stage_shared_sync_misc p stage hs hf plan hp false hbr hpk hst ha hm ins T t w ht x hx
  · exact tgt_stage_packed_sync_misc p stage hs hf plan hp false hbr hpk hst ha hm ins T t w ht x hx
  · exact tgt_stage_quarter_sync_misc p stage hs hf plan hp false hbr hpk hst ha hm ins T t w ht x hx

end Casper.Blocks
