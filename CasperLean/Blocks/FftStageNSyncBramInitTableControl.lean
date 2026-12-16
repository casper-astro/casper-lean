/- Extract the actual A sideband field from the unrestricted source frame. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableStages

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbTableRawA (p : TwiddleP) (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.field (tgSideWidths p) (fsbTableRawSide p a b rst t) 1

/-- The actual final Boolean/arithmetic splitter recovers the physically
packed A field; earlier raw carry is retained until that splitter. -/
theorem fsbTableRaw_expand1_A (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgExpand1 (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableLatency p) 0 (fsbTableRawA p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  rw [tgExpand1_sample c ins T 1 t (by simp [c,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,ha])]
  change ((Netlist.sem 64 (busExpand (tgExpand1Params p)) #[tgAt (tgConvert c ins T) T 1] T)[1]?.bind
    (·[t]?)).getD none = _
  rw [tgExpand1Params_eq]
  have hr : 1 < (tgExpand1Lanes p).length := by simp [tgExpand1Lanes,ha]
  have hk : (busExpandMixedLane (tgExpand1Lanes p) 1).kind.kept=true := by
    simp [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedKind.kept,ha]
  have hport : busExpandMixedPort (tgExpand1Lanes p) 1-1=1 := by
    simp [tgExpand1Lanes,busExpandMixedPort,BusExpandMixedKind.kept,ha]
  have hws : busExpandMixedWidths (tgExpand1Lanes p)=tgSideWidths p := by
    simp [busExpandMixedWidths,tgExpand1Lanes,tgSideWidths,ha]
  let side := delayed (tgTableLatency p) 0 (fsbTableRawSide p a b rst) t
  have hx : (#[tgAt (tgConvert c ins T) T 1][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},side⟩ :=
    fsbTableRaw_convert_misc p ha stage d plan hp storage q o ins T t a b rst H ht
  have h := busExpandMixed_sem_value (tgExpand1Lanes p) (tgExpand1Lanes_valid p d.inputs_pos d.input_width_pos)
    1 hr hk 64 T t ht _ ⟨{w:=(tgSideWidths p).sum},side⟩ (by simp [hws]) hx
  have hf : Casper.field (tgSideWidths p) side 1=
      delayed (tgTableLatency p) 0 (fsbTableRawA p a b rst) t := by
    by_cases hl : tgTableLatency p≤t <;> simp [side,delayed,hl,fsbTableRawA,Casper.field]
  rw [hport,hws,hf] at h
  simpa [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedLane.ty,ha] using h

/-- When the source data do fit, the actual sliced raw fields agree with the
ordinary A and B inputs. This condition will only be used after RAM washout. -/
theorem fsbTableRaw_fields_fitted (p : TwiddleP) (ha : p.async=false)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ)
    (hA : a t<2^(tgDataWidth p)) (hB : b t<2^(tgDataWidth p)) :
    fsbTableRawA p a b rst t=a t ∧ fsbTableRawB p a b rst t=b t := by
  have hs : (twiddleStageTwoControl (rst t)).bits<2 := by cases rst t <;> simp [twiddleStageTwoControl]
  have h := tgFrameBits_field p (b t) (twiddleStageTwoControl (rst t)).bits (a t) 0
    hB hs hA (by simp [ha])
  have hside := tgSideBits_fields p (twiddleStageTwoControl (rst t)).bits (a t) 0 hs hA (by simp [ha])
  constructor
  · simpa [fsbTableRawA,fsbTableRawSide,fsbTableRawFrame,h.2] using hside.2.1
  · exact h.1

end Casper.Blocks
