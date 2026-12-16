/- Exact ordinary control/data-side timing of the actual table twiddle. -/
import CasperLean.Blocks.TwiddleGeneralTableValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def tgTableLatency (p : TwiddleP) : ℕ := tgTableCoeffLatency p+p.multLatency+p.addLatency+p.convLatency

/-- The last splitter is the original mixed Boolean/arithmetic child runner. -/
theorem tgExpand1Table_value (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t r : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (hr : r < if p.async then 3 else 2) (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgExpand1 (tgTableStageContext p stage plan q o) ins T) T r)[t]?.getD none=
      some ⟨(busExpandMixedLane (tgExpand1Lanes p) r).ty,
        Casper.field (tgSideWidths p) (delayed (tgTableLatency p) 0 (tgTableSide p a rst en) t) r⟩ := by
  let c := tgTableStageContext p stage plan q o
  rw [tgExpand1_sample c ins T r t hr]
  change ((Netlist.sem 64 (busExpand (tgExpand1Params p)) #[tgAt (tgConvert c ins T) T 1] T)[r]?.bind (·[t]?)).getD none = _
  rw [tgExpand1Params_eq]
  have hr' : r < (tgExpand1Lanes p).length := by cases ha : p.async <;> simp [tgExpand1Lanes,ha] at * <;> omega
  have hk : (busExpandMixedLane (tgExpand1Lanes p) r).kind.kept=true := by
    cases ha : p.async <;> simp [ha] at hr <;> interval_cases r <;>
      simp [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedKind.kept,ha]
  have hport : busExpandMixedPort (tgExpand1Lanes p) r-1=r := by
    cases ha : p.async <;> simp [ha] at hr <;> interval_cases r <;>
      simp [tgExpand1Lanes,busExpandMixedPort,BusExpandMixedKind.kept,ha]
  have hws : busExpandMixedWidths (tgExpand1Lanes p)=tgSideWidths p := by
    cases ha : p.async <;> simp [busExpandMixedWidths,tgExpand1Lanes,tgSideWidths,ha]
  have hx : (#[tgAt (tgConvert c ins T) T 1][0]?.bind (·[t]?)).getD none=
      some ⟨{w:=(tgSideWidths p).sum},delayed (tgTableLatency p) 0 (tgTableSide p a rst en) t⟩ :=
    tgConvertTable_misc p stage d plan hp storage q o ins T t a b rst en ht H
  have h := busExpandMixed_sem_value (tgExpand1Lanes p) (tgExpand1Lanes_valid p d.inputs_pos d.input_width_pos)
    r hr' hk 64 T t ht _ ⟨{w:=(tgSideWidths p).sum},
      delayed (tgTableLatency p) 0 (tgTableSide p a rst en) t⟩ (by simp [hws]) hx
  simpa [hport,hws] using h

/-- Field recovery through any zero-filled sideband delay. -/
theorem tgTableSide_delayed_fields (p : TwiddleP) (ins : Array TGStream) (T t L : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    Casper.field (tgSideWidths p) (delayed L 0 (tgTableSide p a rst en) t) 0=
      delayed L 0 (fun s => (twiddleStageTwoControl (rst s)).bits) t ∧
    Casper.field (tgSideWidths p) (delayed L 0 (tgTableSide p a rst en) t) 1=
      delayed L 0 (fun s => (a s).bits) t ∧
    (p.async=true → Casper.field (tgSideWidths p) (delayed L 0 (tgTableSide p a rst en) t) 2=
      delayed L 0 (fun s => (twiddleStageTwoControl (en s)).bits) t) := by
  by_cases hl : L ≤ t
  · have hu : t-L ≤ T := by omega
    have h := tgSideBits_fields p (twiddleStageTwoControl (rst (t-L))).bits (a (t-L)).bits
      (twiddleStageTwoControl (en (t-L))).bits (H.sFit _ hu) (H.aFit _ hu) (H.eFit _ hu)
    simpa [delayed,hl,tgTableSide] using h
  · simp [delayed,hl,Casper.field]

/-- A, sync and optional valid follow ordinary latency, even when address advance
is disabled. Boolean output tags are produced by the real final splitter. -/
theorem tgExpand1Table_controls (p : TwiddleP) (stage : ℕ) (d : TwiddleGeneralTableDomain p stage)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    let c := tgTableStageContext p stage plan q o
    (tgAt (tgExpand1 c ins T) T 1)[t]?.getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableLatency p) 0 (fun s => (a s).bits) t⟩ ∧
    (tgAt (tgExpand1 c ins T) T 0)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => (twiddleStageTwoControl (rst s)).bits) t⟩ ∧
    (p.async=true → (tgAt (tgExpand1 c ins T) T 2)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => (twiddleStageTwoControl (en s)).bits) t⟩) := by
  dsimp only
  have hf := tgTableSide_delayed_fields p ins T t (tgTableLatency p) a b rst en ht H
  have h0 := tgExpand1Table_value p stage d plan hp storage q o ins T t 0 a b rst en ht
    (by cases p.async <;> simp) H
  have h1 := tgExpand1Table_value p stage d plan hp storage q o ins T t 1 a b rst en ht
    (by cases p.async <;> simp) H
  constructor
  · cases ha : p.async <;> simpa [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedLane.ty,ha,hf.2.1] using h1
  constructor
  · cases ha : p.async <;> simpa [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedLane.ty,ha,hf.1] using h0
  · intro ha
    have h2 := tgExpand1Table_value p stage d plan hp storage q o ins T t 2 a b rst en ht (by simp [ha]) H
    simpa [tgExpand1Lanes,busExpandMixedLane,BusExpandMixedLane.ty,ha,hf.2.2 ha] using h2

end Casper.Blocks
