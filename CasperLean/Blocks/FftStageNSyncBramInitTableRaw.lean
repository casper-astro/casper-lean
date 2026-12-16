/- The synchronous table twiddle's true packed frame when input words need not
fit their tags. In particular, arbitrary initialized RAM words may carry into
neighboring packed fields until the stage's RAM washout. -/
import CasperLean.Blocks.FftStageNSyncBramInitTwo
import CasperLean.Blocks.ButterflyGeneralTableResetValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Presence and source tags only; the data words need not fit their widths. -/
structure FsbTableRawPrefix (p : TwiddleP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=tgDataWidth p},a s⟩
  bPresent : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=tgDataWidth p},b s⟩
  resetPresent : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (twiddleStageTwoControl (rst s))

/-- Exact source packed frame, without assuming field fit. -/
def fsbTableRawFrame (p : TwiddleP) (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  tgFrameBits p (b t) (twiddleStageTwoControl (rst t)).bits (a t) 0

/-- What the actual first splitter receives after the packed frame's source
coefficient latency. These are the source fields, including any startup carry. -/
def fsbTableRawB (p : TwiddleP) (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.field [tgDataWidth p,(tgSideWidths p).sum] (fsbTableRawFrame p a b rst t) 0

def fsbTableRawSide (p : TwiddleP) (a b : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.field [tgDataWidth p,(tgSideWidths p).sum] (fsbTableRawFrame p a b rst t) 1

/-- Actual source frame at the coefficient child's misc input, with no fit. -/
theorem fsbTableRaw_coeff_frame (p : TwiddleP) (ha : p.async=false)
    (stage : ℕ) (plan : CoeffGenTablePlan) (q : BusConvertQuant) (o : Ovf)
    (ins : Array TGStream) (T t : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    ((tgTableCoeffSources (tgTableStageContext p stage plan q o) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},fsbTableRawFrame p a b rst t⟩ := by
  let c := tgTableStageContext p stage plan q o
  have hc := tgCreate_frame c ins T t ⟨{w:=tgDataWidth p},a t⟩ ⟨{w:=tgDataWidth p},b t⟩
    (twiddleStageTwoControl (rst t)) (twiddleStageTwoControl false) ht rfl rfl rfl
    (by simp [c,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,ha])
    (H.aPresent t ht) (H.bPresent t ht) (H.resetPresent t ht)
    (by simp [c,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,ha])
  change (tgAt (tgCreate c ins T) T 0)[t]?.getD none =
    some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},fsbTableRawFrame p a b rst t⟩ at hc
  have ha' : c.p.async=false := ha
  change ((tgTableCoeffSources c ins T)[1]?.bind (·[t]?)).getD none = _
  simpa [tgTableCoeffSources,ha'] using hc

/-- Coefficient address and actual ROM value depend on the real reset, not on
whether unrelated packed data words fit their tags. -/
theorem fsbTableRaw_coeff_value (p : TwiddleP) (ha : p.async=false) (stage : ℕ)
    (d : TwiddleGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T t : ℕ)
    (a b : ℕ → ℕ) (rst : ℕ → Bool) (H : FsbTableRawPrefix p ins T a b rst) (ht : t≤T) :
    (tgAt (tgCoeff (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none =
      some (tgTableCoefficient p stage rst (fun _ => false) t) := by
  let c := tgTableStageContext p stage plan q o
  let src := tgTableCoeffSources c ins T
  let controls : CoeffGenStageControls (twiddleGeneralCoeffParams p) src T := {
    rst:=rst, en:=fun _ => false,
    reset_input:=by
      intro s hs
      simpa [src,c,tgTableCoeffSources,tgTableStageContext,twiddleGeneralTableContext,
        twiddleGeneralTableStageP,ha,tgInput_sample _ _ _ _ hs] using H.resetPresent s hs,
    enable_input:=by
      intro he; simp [twiddleGeneralCoeffParams,ha] at he }
  have h := coeffGenStage_default_sem_value (twiddleGeneralCoeffParams p) stage d.stage_lower d.stage_upper
    d.coeff_width d.coeff_limit d.sharing d.decimation src T controls 64 t ht
  have hs : 2 ≤ stage := by have hh := d.stage_lower; omega
  rw [tgt_stage_sem _ stage hs d.stage_upper plan hp] at h
  rw [tgCoeff_sample c ins T 0 t (by simp [c,tgTableStageContext,twiddleGeneralTableContext,
    twiddleGeneralTableStageP,ha])]
  exact h

end Casper.Blocks
