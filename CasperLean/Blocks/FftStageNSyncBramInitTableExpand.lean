/- The actual synchronous table frame and split fields for unrestricted raw
startup words. No lane-fit condition is used. -/
import CasperLean.Blocks.FftStageNSyncBramInitTableRaw
import CasperLean.Blocks.TwiddleGeneralTableSyncMisc

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Real coefficient-child misc port delays the exact packed frame even if its
raw bits exceed the declared frame width. -/
theorem fsbTableRaw_coeff_misc (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgCoeff (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},
        delayed (tgTableCoeffLatency p) 0 (fsbTableRawFrame p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let src := tgTableCoeffSources c ins T
  have hx : ∀ s≤T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},fsbTableRawFrame p a b rst s⟩ := by
    intro s hs
    exact fsbTableRaw_coeff_frame p ha stage plan q o ins T s a b rst H hs
  have hv := tgt_stage_default_sync_misc (twiddleGeneralCoeffParams p) stage
    d.stage_lower d.stage_upper plan hp storage (by simpa [twiddleGeneralCoeffParams] using ha)
    rfl src T t (tgDataWidth p+(tgSideWidths p).sum) ht (fsbTableRawFrame p a b rst) hx
  rw [tgCoeff_sample c ins T 1 t (by simp [c,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,ha])]
  change ((c.coeff (tgTableCoeffSources c ins T) T)[1]?.bind (·[t]?)).getD none = _
  have he : c.coeff (tgTableCoeffSources c ins T) T =
      coeffGenTableRunStreams (coeffGenStageContext (twiddleGeneralCoeffParams p) stage plan) src T := rfl
  rw [he]
  exact hv

/-- Actual fields of the delayed frame, retaining carries in unrestricted words. -/
theorem fsbTableRaw_expand (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgExpand (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableCoeffLatency p) 0 (fsbTableRawB p a b rst) t⟩ ∧
    (tgAt (tgExpand (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableCoeffLatency p) 0 (fsbTableRawSide p a b rst) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let frame := delayed (tgTableCoeffLatency p) 0 (fsbTableRawFrame p a b rst) t
  have hx : (#[tgAt (tgCoeff c ins T) T 1][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},frame⟩ :=
    fsbTableRaw_coeff_misc p ha stage d plan hp storage q o ins T t a b rst H ht
  have hfields :
      Casper.field [tgDataWidth p,(tgSideWidths p).sum] frame 0=
        delayed (tgTableCoeffLatency p) 0 (fsbTableRawB p a b rst) t ∧
      Casper.field [tgDataWidth p,(tgSideWidths p).sum] frame 1=
        delayed (tgTableCoeffLatency p) 0 (fsbTableRawSide p a b rst) t := by
    by_cases hl : tgTableCoeffLatency p≤t <;>
      simp [frame,delayed,hl,fsbTableRawB,fsbTableRawSide,Casper.field]
  have hcasync : c.p.async=false := ha
  constructor
  · rw [tgExpand_sample c ins T 0 t (by omega)]
    simp only [hcasync,Bool.false_eq_true,↓reduceIte]
    change ((Netlist.sem 64 (busExpand (tgExpandParams p)) _ T)[0]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes p) (by simp [tgExpandLanes])
      (tgExpandLanes_valid p d.inputs_pos d.input_width_pos) 0 64 T t (by simp [tgExpandLanes]) ht _
      ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},frame⟩
      (by simp [tgExpandLanes,busExpandWidths]) hx
    simpa [tgExpandLanes,busExpandWidths,BusExpandLane.ty,frame,hfields.1] using h
  · rw [tgExpand_sample c ins T 1 t (by omega)]
    simp only [hcasync,Bool.false_eq_true,↓reduceIte]
    change ((Netlist.sem 64 (busExpand (tgExpandParams p)) _ T)[1]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes p) (by simp [tgExpandLanes])
      (tgExpandLanes_valid p d.inputs_pos d.input_width_pos) 1 64 T t (by simp [tgExpandLanes]) ht _
      ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},frame⟩
      (by simp [tgExpandLanes,busExpandWidths]) hx
    simpa [tgExpandLanes,busExpandWidths,BusExpandLane.ty,frame,hfields.2] using h

end Casper.Blocks
