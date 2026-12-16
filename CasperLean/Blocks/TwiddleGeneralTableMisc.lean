/- Finite-prefix table misc timing through the actual parsed cosin and source slices. -/
import CasperLean.Blocks.TwiddleGeneralTableMiscCore
import CasperLean.Blocks.CoeffGenStageDefaultMask

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A local child-to-parent composition lemma; the concrete source-mask theorems
below discharge its child premise using the actual cosin runner. -/
theorem tgt_stage_misc_of_cosin (p : CoeffGenP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (hm : p.misc=true) (ins : Array CGTableStream) (T t w L : ℕ) (hw : 0<w) (ht : t ≤ T)
    (x e : ℕ → ℕ) (hfit : ∀ s ≤ T, x s<2^w)
    (hx : ∀ s ≤ T, (ins[if p.async then 2 else 1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1},e s⟩)
    (H : ∀ (src : Array CGTableStream) (ty : Ty) (y : ℕ → ℕ),
      (∀ s ≤ T, (src[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩) →
      ((coeffGenTableCosin plan none src T)[2]?.bind (·[t]?)).getD none=some ⟨ty,delayed L 0 y t⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none=some ⟨{w:=w},delayed L 0 x t⟩ := by
  let c := coeffGenStageContext p stage plan
  let src := (coeffGenStageCosinSources p stage plan ins T).toArray
  let y := fun s => if p.async then e s*2^w+x s else x s
  let ty : Ty := {w:=if p.async then 1+w else w}
  have hi : ∀ s ≤ T, (src[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩ := by
    intro s hs
    cases ha : p.async
    · simpa [src,coeffGenStageCosinSources,ha,hm,ty,y,tgt_cgtInput_sample _ _ _ _ hs] using hx s hs
    · have hc := tgt_cgtConcat_value c ins T s w (e s) (x s) hs (he ha s hs)
        (by simpa [ha] using hx s hs)
      simpa [src,coeffGenStageCosinSources,ha,hm,ty,y,c,cgtAt,cgtNone,run_sample_default] using hc
  have hchild := H src ty y hi
  have hc : ((cgtCosin c ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=if c.p.async then 1+w else w},
        delayed L 0 (fun s => if c.p.async then e s*2^w+x s else x s) t⟩ := by
    unfold cgtCosin coeffGenTableLookup
    rw [run_lib_sample _ _ _ _ _ _ _ _ 2 t (by simp [c,coeffGenStageContext,coeffGenStageParams,hm])]
    simpa [c,src,ty,y,coeffGenStageContext,coeffGenStageParams,coeffGenStageCosinSources] using hchild
  have hout := tgt_cgtMisc_of_cosin c ins T t w L hw ht x e hfit hc
  cases ha : p.async <;>
    simpa [coeffGenTableRunStreams,c,coeffGenStageContext,coeffGenStageParams,ha,hm] using hout

/-- Half-cycle shared storage: misc is an ordinary full pipeline delay, independent
of reset/theta availability. -/
theorem tgt_stage_shared_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbr : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "1")
    (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (hw : 0<w) (ht : t ≤ T)
    (x e : ℕ → ℕ) (hfit : ∀ s ≤ T, x s<2^w)
    (hx : ∀ s ≤ T, (ins[if p.async then 2 else 1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1},e s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none=
        some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  apply tgt_stage_misc_of_cosin p stage plan hm ins T t w _ hw ht x e hfit hx he
  intro src ty y hy
  rw [coeffGenStage_shared_cosin_sem p stage (by omega) hf plan hp _ hbr hpack hstore]
  let child := coeffGenStageSharedCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hchild : CosinRunHalfShared child := by constructor <;> rfl
  have hb : 2 ≤ child.tableBits := by simp [child,coeffGenStageSharedCosinP]; omega
  have h := cosinRunShared_sem_misc_value child dist hb
    (by simp [child,coeffGenStageSharedCosinP,hm]) rfl src T ty y hy hchild rfl 64 t ht
  simpa [child,coeffGenStageSharedCosinP,cosinLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- The repacked source branch has the same independent misc latency. -/
theorem tgt_stage_packed_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbr : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "on") (hstore : plan.cosinParams.lookup "store"=some "1")
    (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (hw : 0<w) (ht : t ≤ T)
    (x e : ℕ → ℕ) (hfit : ∀ s ≤ T, x s<2^w)
    (hx : ∀ s ≤ T, (ins[if p.async then 2 else 1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1},e s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none=
        some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  apply tgt_stage_misc_of_cosin p stage plan hm ins T t w _ hw ht x e hfit hx he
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
theorem tgt_stage_quarter_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (dist : Bool) (hbr : plan.cosinParams.lookup "bram"=some (if dist then "distributed RAM" else "BRAM"))
    (hpack : plan.cosinParams.lookup "pack"=some "off") (hstore : plan.cosinParams.lookup "store"=some "2")
    (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (hw : 0<w) (ht : t ≤ T)
    (x e : ℕ → ℕ) (hfit : ∀ s ≤ T, x s<2^w)
    (hx : ∀ s ≤ T, (ins[if p.async then 2 else 1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1},e s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none=
        some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  apply tgt_stage_misc_of_cosin p stage plan hm ins T t w _ hw ht x e hfit hx he
  intro src ty y hy
  rw [coeffGenStage_quarter_cosin_sem p stage (by omega) hf plan hp _ hbr hpack hstore]
  let child := coeffGenStageQuarterCosinP p stage (if dist then "distributed RAM" else "BRAM")
  have hchild : CosinRunQuarterShared child := by constructor <;> rfl
  have hb : 2 ≤ child.tableBits := by simp [child,coeffGenStageQuarterCosinP]; omega
  have h := cosinRunQuarterShared_sem_misc_value child dist hb
    (by simp [child,coeffGenStageQuarterCosinP,hm]) rfl src T ty y hy hchild rfl 64 t ht
  simpa [child,coeffGenStageQuarterCosinP,cosinLatency,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

/-- All stock source-selected table layouts preserve the actual misc delay. -/
theorem tgt_stage_default_misc (p : CoeffGenP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan)
    (hm : p.misc=true) (ins : Array CGTableStream) (T t w : ℕ) (hw : 0<w) (ht : t ≤ T)
    (x e : ℕ → ℕ) (hfit : ∀ s ≤ T, x s<2^w)
    (hx : ∀ s ≤ T, (ins[if p.async then 2 else 1]?.bind (·[s]?)).getD none=some ⟨{w:=w},x s⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=1},e s⟩) :
    ((coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none=
      some ⟨{w:=w},delayed (p.addLatency+p.convLatency+p.bramLatency+2) 0 x t⟩ := by
  rcases storage with ⟨hst,hpk,hbr|hbr⟩ | ⟨hst,hpk,hbr⟩ | ⟨hst,hpk,hbr⟩
  · exact tgt_stage_shared_misc p stage hs hf plan hp true hbr hpk hst hm ins T t w hw ht x e hfit hx he
  · exact tgt_stage_shared_misc p stage hs hf plan hp false hbr hpk hst hm ins T t w hw ht x e hfit hx he
  · exact tgt_stage_packed_misc p stage hs hf plan hp false hbr hpk hst hm ins T t w hw ht x e hfit hx he
  · exact tgt_stage_quarter_misc p stage hs hf plan hp false hbr hpk hst hm ins T t w hw ht x e hfit hx he

end Casper.Blocks
