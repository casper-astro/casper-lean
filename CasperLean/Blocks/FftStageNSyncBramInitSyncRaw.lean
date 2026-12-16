/- The source table twiddle's actual sync bit with unrestricted raw startup. -/
import CasperLean.Blocks.FftStageNSyncBramInitFrameValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- This is the real sync field after source packing and slicing. An
unbounded startup A word can carry into it. -/
def fsbTableRawSync (p : TwiddleP) (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.field (tgSideWidths p) (fsbTableRawSide p a b rst t) 0

/-- The actual final mixed splitter exposes the delayed sync field, without
assuming any input word fit. -/
theorem fsbTableRaw_expand1_sync (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgExpand1 (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fsbTableRawSync p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  rw [tgExpand1_sample c ins T 0 t (by simp [c,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,ha])]
  change ((Netlist.sem 64 (busExpand (tgExpand1Params p)) #[tgAt (tgConvert c ins T) T 1] T)[0]?.bind
    (·[t]?)).getD none = _
  rw [tgExpand1Params_eq]
  have hr : 0 < (tgExpand1Lanes p).length := by simp [tgExpand1Lanes,ha]
  have hk : (busExpandMixedLane (tgExpand1Lanes p) 0).kind.kept=true := by
    simp [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedKind.kept,ha]
  have hport : busExpandMixedPort (tgExpand1Lanes p) 0-1=0 := by
    simp [tgExpand1Lanes,busExpandMixedPort,BusExpandMixedKind.kept,ha]
  have hws : busExpandMixedWidths (tgExpand1Lanes p)=tgSideWidths p := by
    simp [busExpandMixedWidths,tgExpand1Lanes,tgSideWidths,ha]
  let side := delayed (tgTableLatency p) 0 (fsbTableRawSide p a b rst) t
  have hx : (#[tgAt (tgConvert c ins T) T 1][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},side⟩ :=
    fsbTableRaw_convert_misc p ha stage d plan hp storage q o ins T t a b rst H ht
  have h := busExpandMixed_sem_value (tgExpand1Lanes p) (tgExpand1Lanes_valid p d.inputs_pos d.input_width_pos)
    0 hr hk 64 T t ht _ ⟨{w:=(tgSideWidths p).sum},side⟩ (by simp [hws]) hx
  have hf : Casper.field (tgSideWidths p) side 0=
      delayed (tgTableLatency p) 0 (fsbTableRawSync p a b rst) t := by
    by_cases hl : tgTableLatency p≤t <;> simp [side,delayed,hl,fsbTableRawSync,Casper.field]
  rw [hport,hws,hf] at h
  simpa [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedLane.ty,ha] using h

/-- With the real Boolean input reset, the parent twiddle's physical sync
output is exactly the sliced raw field and retains any startup carry. -/
theorem fsbTableRaw_syncTV_sync (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawSyncPrefix p ins T a b rst) (ht : t≤T) :
    ((twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fsbTableRawSync p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let ins' := tgtResetInputs ins T rst
  have he := tgtTableRun_syncTV (twiddleGeneralTableStageP p stage) (by simpa [twiddleGeneralTableStageP] using ha)
    plan q o ins T (fun s => ⟨{w:=tgDataWidth p},a s⟩) (fun s => ⟨{w:=tgDataWidth p},b s⟩)
    rst H.aPresent H.bPresent H.resetPresent
  change twiddleGeneralRunStreams c ins T=twiddleGeneralRunStreams c ins' T at he
  have h := fsbTableRaw_expand1_sync p ha stage d plan hp storage q o ins' T t a b rst
    (fsbTableRaw_normalized p ins T a b rst H) ht
  have hca : (tgTableStageContext p stage plan q o).p.async=false := by
    simpa [tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP] using ha
  rw [he]
  simpa [twiddleGeneralRunStreams,hca,tgAt,tgNone,run_sample_default,c] using h

/-- At any input clock where both words fit, the raw source sync field is the
actual incoming reset bit. No claim is made about earlier clocks. -/
theorem fsbTableRaw_sync_fitted (p : TwiddleP) (ha : p.async=false)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (hA : a t<2^(tgDataWidth p)) (hB : b t<2^(tgDataWidth p)) :
    fsbTableRawSync p a b rst t=(if rst t then 1 else 0) := by
  have hs : (twiddleStageTwoControl (rst t)).bits<2 := by cases rst t <;> simp [twiddleStageTwoControl]
  have hf := tgFrameBits_field p (b t) (twiddleStageTwoControl (rst t)).bits (a t) 0
    hB hs hA (by simp [ha])
  have hs' := tgSideBits_fields p (twiddleStageTwoControl (rst t)).bits (a t) 0 hs hA (by simp [ha])
  unfold fsbTableRawSync fsbTableRawSide fsbTableRawFrame
  rw [hf.2]
  simpa [twiddleStageTwoControl] using hs'.1

end Casper.Blocks
