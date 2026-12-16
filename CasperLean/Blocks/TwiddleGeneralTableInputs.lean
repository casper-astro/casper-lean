/- Source-stage coefficient and delayed frame inputs of the actual table twiddle. -/
import CasperLean.Blocks.TwiddleGeneralTableGenerator
import CasperLean.Blocks.TwiddleGeneralTableMisc
import CasperLean.Blocks.TwiddleGeneralValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exactly the coefficient list and step period emitted for an FFT stage. -/
def twiddleGeneralTableStageP (p : TwiddleP) (stage : ℕ) : TwiddleP :=
  {p with coeffs:=coeffGenStageCoeffs stage,stepPeriod:=p.FFTSize-stage}

theorem twiddleGeneralTableStage_coeff (p : TwiddleP) (stage : ℕ) :
    twiddleGeneralCoeffParams (twiddleGeneralTableStageP p stage)=
      coeffGenStageParams (twiddleGeneralCoeffParams p) stage := rfl

def tgTableStageContext (p : TwiddleP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) : TwiddleGeneralRunContext :=
  twiddleGeneralTableContext (twiddleGeneralTableStageP p stage) plan q o

def tgTableCoeffSources (c : TwiddleGeneralRunContext) (ins : Array TGStream) (T : ℕ) : Array TGStream :=
  if c.p.async then #[tgInput ins T 2,tgInput ins T 3,tgAt (tgCreate c ins T) T 0]
  else #[tgInput ins T 2,tgAt (tgCreate c ins T) T 0]

abbrev TwiddleGeneralTablePrefix (p : TwiddleP) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) :=
  TwiddleGeneralInputPrefix p ins T a b (fun s => twiddleStageTwoControl (rst s))
    (fun s => twiddleStageTwoControl (en s))

def tgTableCoeffLatency (p : TwiddleP) : ℕ := p.addLatency+p.convLatency+p.bramLatency+2

def tgTableFrame (p : TwiddleP) (a b : ℕ → TV) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  tgFrameBits p (b t).bits (twiddleStageTwoControl (rst t)).bits (a t).bits
    (twiddleStageTwoControl (en t)).bits

/-- The address controls are the original reset and optional enable ports. -/
def tgTableControls (p : TwiddleP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    CoeffGenStageControls (twiddleGeneralCoeffParams p)
      (tgTableCoeffSources (tgTableStageContext p stage plan q o) ins T) T where
  rst := rst
  en := en
  reset_input := by
    intro s hs
    cases ha : p.async <;> simpa [tgTableCoeffSources,tgTableStageContext,twiddleGeneralTableContext,
      twiddleGeneralTableStageP,ha,tgInput_sample _ _ _ _ hs] using H.sPresent s hs
  enable_input := by
    intro ha s hs
    have ha' : p.async=true := ha
    simpa [tgTableCoeffSources,tgTableStageContext,twiddleGeneralTableContext,
      twiddleGeneralTableStageP,ha',tgInput_sample _ _ _ _ hs] using H.ePresent s hs ha'

/-- Source framing fits because every source input field fits its declared width. -/
theorem tgTableFrame_fit (p : TwiddleP) (ins : Array TGStream) (T t : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    tgTableFrame p a b rst en t < 2^(tgDataWidth p+(tgSideWidths p).sum) := by
  rw [tgTableFrame,tgFrameBits_group]
  have hs := tgSideBits_fit p _ _ _ (H.sFit t ht) (H.aFit t ht) (H.eFit t ht)
  simpa using Casper.concat_lt [((b t).bits,tgDataWidth p),
    (tgSideBits p (twiddleStageTwoControl (rst t)).bits (a t).bits
      (twiddleStageTwoControl (en t)).bits,(tgSideWidths p).sum)]
      (by simp [Casper.Fits,H.bFit t ht,hs])

/-- Actual source frame at the coefficient child's misc input. -/
theorem tgTableCoeffSource_frame (p : TwiddleP) (stage : ℕ) (plan : CoeffGenTablePlan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T t : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    ((tgTableCoeffSources (tgTableStageContext p stage plan q o) ins T)[if p.async then 2 else 1]?.bind (·[t]?)).getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},tgTableFrame p a b rst en t⟩ := by
  have h := tgCreate_frame (tgTableStageContext p stage plan q o) ins T t (a t) (b t)
    (twiddleStageTwoControl (rst t)) (twiddleStageTwoControl (en t)) ht
    (H.aWidth t ht) (H.bWidth t ht) (H.sWidth t ht) (H.eWidth t ht)
    (H.aPresent t ht) (H.bPresent t ht) (H.sPresent t ht) (H.ePresent t ht)
  cases ha : p.async <;>
    simpa [tgTableCoeffSources,tgTableFrame,tgTableStageContext,twiddleGeneralTableContext,
      twiddleGeneralTableStageP,tgDataWidth,tgSideWidths,tgFrameBits,ha] using h

/-- The actual stage initializer and finite-prefix runner, for its computed plan. -/
theorem tgt_stage_sem (p : CoeffGenP) (stage : ℕ) (hs : 2 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan)
    (fuel T : ℕ) (ins : Array CGTableStream) :
    Netlist.sem fuel (coeffGen (coeffGenStageParams p stage) none) ins T=
      coeffGenTableRunStreams (coeffGenStageContext p stage plan) ins T := by
  have hl := (coeffGenStageCoeffs_length stage hs).2
  rcases hcs : coeffGenStageCoeffs stage with _ | ⟨a,cs⟩
  · rw [hcs] at hl
    simp at hl
  rcases cs with _ | ⟨b,cs⟩
  · rw [hcs] at hl
    simp at hl
  exact coeffGenTable_sem (coeffGenStageParams p stage) a b cs (by simp [coeffGenStageParams]; omega)
    (by simpa [coeffGenStageParams] using hcs) none plan hp fuel T ins

/-- The coefficient port uses actual source-selected ROM values, including all
address/sign/ROM startup phases and async address gating. -/
theorem tgCoeffTable_value (p : TwiddleP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (hwidth : p.coeffBitWidth=18) (hlimit : p.coeffsBitLimit=8)
    (hshare : p.coeffSharing=true) (hdec : p.coeffDecimation=true)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T t : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgCoeff (tgTableStageContext p stage plan q o) ins T) T 0)[t]?.getD none=
      some (coeffGenStageDefaultValue (twiddleGeneralCoeffParams p) stage rst en t) := by
  let c := tgTableStageContext p stage plan q o
  let src := tgTableCoeffSources c ins T
  let controls := tgTableControls p stage plan q o ins T a b rst en H
  have h := coeffGenStage_default_sem_value (twiddleGeneralCoeffParams p) stage hs hf
    hwidth hlimit hshare hdec src T controls 64 t ht
  rw [tgt_stage_sem _ stage (by omega) hf plan hp] at h
  rw [tgCoeff_sample c ins T 0 t (by cases ha : p.async <;> simp [c,tgTableStageContext,
    twiddleGeneralTableContext,twiddleGeneralTableStageP,ha])]
  exact h

/-- Misc is the original packed B/control/A frame delayed through the actual
coefficient child, rather than gated by its address counter. -/
theorem tgCoeffTable_misc (p : TwiddleP) (stage : ℕ) (hs : 3 ≤ stage) (hf : stage ≤ p.FFTSize)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams p) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan)
    (q : BusConvertQuant) (o : Ovf) (ins : Array TGStream) (T t : ℕ)
    (a b : ℕ → TV) (rst en : ℕ → Bool) (ht : t ≤ T)
    (H : TwiddleGeneralTablePrefix p ins T a b rst en) :
    (tgAt (tgCoeff (tgTableStageContext p stage plan q o) ins T) T (if p.async then 2 else 1))[t]?.getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},
        delayed (tgTableCoeffLatency p) 0 (tgTableFrame p a b rst en) t⟩ := by
  let c := tgTableStageContext p stage plan q o
  let src := tgTableCoeffSources c ins T
  have hw : 0<tgDataWidth p+(tgSideWidths p).sum := by rw [tgSideWidths_sum]; omega
  have hx : ∀ s ≤ T, (src[if p.async then 2 else 1]?.bind (·[s]?)).getD none=
      some ⟨{w:=tgDataWidth p+(tgSideWidths p).sum},tgTableFrame p a b rst en s⟩ :=
    fun s hs' => tgTableCoeffSource_frame p stage plan q o ins T s a b rst en hs' H
  have he : p.async=true → ∀ s ≤ T, (src[1]?.bind (·[s]?)).getD none=
      some ⟨{w:=1},(twiddleStageTwoControl (en s)).bits⟩ := by
    intro ha s hs'
    simpa [src,c,tgTableCoeffSources,tgTableStageContext,twiddleGeneralTableContext,
      twiddleGeneralTableStageP,ha,tgInput_sample _ _ _ _ hs',twiddleStageTwoControl] using H.ePresent s hs' ha
  have h := tgt_stage_default_misc (twiddleGeneralCoeffParams p) stage hs hf plan hp storage rfl
    src T t _ hw ht (tgTableFrame p a b rst en) (fun s => (twiddleStageTwoControl (en s)).bits)
    (fun s hs' => tgTableFrame_fit p ins T s a b rst en hs' H) hx he
  rw [tgCoeff_sample c ins T (if p.async then 2 else 1) t
    (by cases ha : p.async <;> simp [c,tgTableStageContext,twiddleGeneralTableContext,twiddleGeneralTableStageP,ha])]
  exact h

end Casper.Blocks
