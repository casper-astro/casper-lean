/- Typed synchronous table twiddle with Boolean reset inputs from real timing children. -/
import CasperLean.Blocks.TwiddleGeneralTableResetStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev TwiddleGeneralTableSyncPrefix (p : TwiddleP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) :=
  TwiddleGeneralInputPrefix p ins T a b (fun s => syncTV (rst s))
    (fun _ => twiddleStageTwoControl false)

/-- The unsigned view is justified by the real framing and counter congruences. -/
theorem tgtResetInputs_prefix (p : TwiddleP) (ha : p.async=false) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : TwiddleGeneralTableSyncPrefix p ins T a b rst) :
    TwiddleGeneralTablePrefix p (tgtResetInputs ins T rst) T a b rst (fun _ => false) where
  aWidth := H.aWidth
  bWidth := H.bWidth
  sWidth := by intros; rfl
  eWidth := by simp [ha]
  aFit := H.aFit
  bFit := H.bFit
  sFit := by intro t _; cases rst t <;> simp [twiddleStageTwoControl]
  eFit := by simp [ha]
  aPresent := by intro t ht; rw [tgtResetInputs_data ins T rst 0 t (by omega) ht]; exact H.aPresent t ht
  bPresent := by intro t ht; rw [tgtResetInputs_data ins T rst 1 t (by omega) ht]; exact H.bPresent t ht
  sPresent := tgtResetInputs_reset ins T rst
  ePresent := by simp [ha]

/-- Exact original output arrays after the proved Boolean reset normalization. -/
theorem tgtStageRun_syncTV (p : TwiddleP) (ha : p.async=false) (stage : ℕ) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst : ℕ → Bool) (H : TwiddleGeneralTableSyncPrefix p ins T a b rst) :
    twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T=
      twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) (tgtResetInputs ins T rst) T :=
  tgtTableRun_syncTV (twiddleGeneralTableStageP p stage) ha plan q o ins T a b rst
    H.aPresent H.bPresent H.sPresent

/-- The coefficient-driven B output retains every actual ROM startup phase. -/
theorem tgtStageRun_syncTV_value (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTableSyncPrefix p ins T a b rst) :
    ((twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T)[1]?.bind (·[t]?)).getD none=
      some (tgTableOutput p stage q o b rst (fun _ => false) t) := by
  rw [tgtStageRun_syncTV p ha stage plan q o ins T a b rst H]
  have h := tgConvertTable_value p stage d plan hp storage q o (tgtResetInputs ins T rst) T t a b rst
    (fun _ => false) ht (tgtResetInputs_prefix p ha ins T a b rst H)
  simpa [twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,ha,
    tgAt,tgNone,run_sample_default] using h

/-- A and sync retain their separate ordinary full-pipeline latency. -/
theorem tgtStageRun_syncTV_controls (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → TV) (rst : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTableSyncPrefix p ins T a b rst) :
    ((twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p},delayed (tgTableLatency p) 0 (fun s => (a s).bits) t⟩ ∧
    ((twiddleGeneralRunStreams (tgTableStageContext p stage plan q o) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (tgTableLatency p) 0 (fun s => if rst s then 1 else 0) t⟩ := by
  rw [tgtStageRun_syncTV p ha stage plan q o ins T a b rst H]
  have h := tgExpand1Table_controls p stage d plan hp storage q o (tgtResetInputs ins T rst) T t a b rst
    (fun _ => false) ht (tgtResetInputs_prefix p ha ins T a b rst H)
  have hh := And.intro h.1 h.2.1
  simpa [twiddleGeneralRunStreams,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,ha,
    tgAt,tgNone,run_sample_default,twiddleStageTwoControl] using hh

/-- Actual source initializer/runner transfer for the new control metadata domain. -/
theorem twiddleGeneralTableStage_sem_syncTV_value (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array TGStream) (a b : ℕ → TV) (rst : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTableSyncPrefix p ins T a b rst) :
    ((Netlist.sem fuel (twiddleGeneral (twiddleGeneralTableStageP p stage) none) ins T)[1]?.bind (·[t]?)).getD none=
      some (tgTableOutput p stage q o b rst (fun _ => false) t) := by
  obtain ⟨plan,hp,storage⟩ := twiddleGeneralTableStage_plan p stage d
  rw [twiddleGeneralTableStage_sem p stage d plan hp q o hq ho]
  exact tgtStageRun_syncTV_value p ha stage d plan hp storage q o ins T t a b rst ht H

end Casper.Blocks
