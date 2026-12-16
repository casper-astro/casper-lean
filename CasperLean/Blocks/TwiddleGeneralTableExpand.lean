/- Actual first splitter after the coefficient ROM's independently delayed frame. -/
import CasperLean.Blocks.TwiddleGeneralTableInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def tgTableSide (p : TwiddleP) (a : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  tgSideBits p (twiddleStageTwoControl (rst t)).bits (a t).bits (twiddleStageTwoControl (en t)).bits

/-- Field extraction commutes with the actual zero-filled frame delay. -/
theorem tgTableFrame_delayed_fields (p : TwiddleP) (ins : Array TGStream) (T t L : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    Casper.field [tgDataWidth p,(tgSideWidths p).sum] (delayed L 0 (tgTableFrame p a b rst en) t) 0=
      delayed L 0 (fun s => (b s).bits) t ∧
    Casper.field [tgDataWidth p,(tgSideWidths p).sum] (delayed L 0 (tgTableFrame p a b rst en) t) 1=
      delayed L 0 (tgTableSide p a rst en) t := by
  by_cases hl : L ≤ t
  · have hu : t-L ≤ T := by omega
    have h := tgFrameBits_field p (b (t-L)).bits (twiddleStageTwoControl (rst (t-L))).bits
      (a (t-L)).bits (twiddleStageTwoControl (en (t-L))).bits
      (H.bFit _ hu) (H.sFit _ hu) (H.aFit _ hu) (H.eFit _ hu)
    simpa [delayed,hl,tgTableFrame,tgTableSide] using h
  · simp [delayed,hl,Casper.field]

/-- The actual splitter recovers B and sideband after the complete coefficient
misc latency, including zero fill. Address enable does not gate these streams. -/
theorem tgExpandTable_value (p : TwiddleP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan)
    (q : BusConvertQuant) (o : Ovf) (hn : 0<p.nInputs) (hi : 0<p.inputBitWidth)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgExpand (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableCoeffLatency p) 0 (fun s => (b s).bits) t⟩ ∧
    (tgAt (tgExpand (tgTableStageContext p stage plan q o) ins T) T 1)[t]?.getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableCoeffLatency p) 0 (tgTableSide p a rst en) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let frame := delayed (tgTableCoeffLatency p) 0 (tgTableFrame p a b rst en) t
  have hx : (#[tgAt (tgCoeff c ins T) T (if p.async then 2 else 1)][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},frame⟩ :=
    tgCoeffTable_misc p stage hs hf plan hp storage q o ins T t a b rst en ht H
  have hfields := tgTableFrame_delayed_fields p ins T t (tgTableCoeffLatency p) a b rst en ht H
  constructor
  · rw [tgExpand_sample c ins T 0 t (by omega)]
    change ((Netlist.sem 64 (busExpand (tgExpandParams p)) _ T)[0]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes p) (by simp [tgExpandLanes])
      (tgExpandLanes_valid p hn hi) 0 64 T t (by simp [tgExpandLanes]) ht _
      ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},frame⟩
      (by simp [tgExpandLanes,busExpandWidths]) hx
    simpa [c,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,tgExpandLanes,busExpandWidths,BusExpandLane.ty,frame,hfields.1] using h
  · rw [tgExpand_sample c ins T 1 t (by omega)]
    change ((Netlist.sem 64 (busExpand (tgExpandParams p)) _ T)[1]?.bind (·[t]?)).getD none = _
    rw [tgExpandParams_eq]
    have h := busExpand_sem_value (tgExpandLanes p) (by simp [tgExpandLanes])
      (tgExpandLanes_valid p hn hi) 1 64 T t (by simp [tgExpandLanes]) ht _
      ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},frame⟩
      (by simp [tgExpandLanes,busExpandWidths]) hx
    simpa [c,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,tgExpandLanes,busExpandWidths,BusExpandLane.ty,frame,hfields.2] using h

end Casper.Blocks
