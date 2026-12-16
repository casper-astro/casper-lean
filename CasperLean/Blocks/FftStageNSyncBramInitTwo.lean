/- Actual source stage-two butterfly on the alternate initialized RAM graph. -/
import CasperLean.Blocks.FftStageNSyncBramInitPass
import CasperLean.Blocks.FftStageNSyncBramTwoValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The cyclic sync child is independent of either RAM's initial contents. -/
theorem fsbInitButterflyInputs_sync (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (rst : ℕ → Bool)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbInitButterflyInputs p word init ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (fsbSync p rst t)) := by
  have hv := fsbSyncDelay_value p ins T rst hr t ht
  have he : fsbSyncDelay (fftStageNSyncBramInitialized p word init) ins T =
      fsbSyncDelay (fftStageNSyncBramResolved p) ins T := by rfl
  simpa [fsbInitButterflyInputs,he] using hv

/-- All actual data and Boolean-reset inputs to the source stage-two child. -/
theorem fsbInitTwo_child_prefix (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) :
    ButterflyStageTwoSyncPrefix (fftStageNButterfly p) (fsbInitButterflyInputs p word init ins T) T
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) where
  aWidth := rfl
  bWidth := rfl
  aPresent := by
    intro s hs
    exact (fsbInitButterflyInputs_all p word d.data init ins T x y rst H.aPresent H.bPresent H.resetPresent s hs).1
  bPresent := by
    intro s hs
    exact (fsbInitButterflyInputs_all p word d.data init ins T x y rst H.aPresent H.bPresent H.resetPresent s hs).2
  resetPresent := by intro s hs; exact fsbInitButterflyInputs_sync p word init ins T rst H.resetPresent s hs

def fsbInitTwoOperandA (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) : ℕ → ℕ :=
  butterflyStageTwoA (fftStageNButterfly p) (fsbInitSecond p word init ins T)

def fsbInitTwoOperandB (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  butterflyStageTwoB (fftStageNButterfly p) (fsbInitBypass p word init ins T x rst) (fsbSync p rst)

theorem fsbInitTwo_twiddle_prefix (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ) (q o : ℤ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q o (butterflyStageTwoTwSem (fftStageNButterfly p))
      (fsbInitButterflyInputs p word init ins T) T {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst) := by
  exact butterflyStageTwo_syncTV_prefix (fftStageNButterfly p) d.data.sync
    (fsbTwo_coeffs p word d) (fsbTwo_step p word d) d.data.inputsPositive d.data.widthPositive
    d.input_bp d.fft_size d.mca d.alignment q o (fsbInitButterflyInputs p word init ins T) T
    {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
    (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst)
    (fsbInitTwo_child_prefix p word d init ins T x y rst H)

def fsbInitTwoData (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  let a := fsbInitTwoOperandA p word init ins T
  let b := fsbInitTwoOperandB p word init ins T x rst
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o a b t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o a b t
  else butterflyDynamicData (fftStageNButterfly p) q o
    (fun s => shift s / 2^(p.FFTStage-1)%2) a b t

def fsbInitTwoOutput (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsbTableOutputWidth p},Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p]
    (fsbInitTwoData p word init q o ins T x shift rst t).bits port⟩

/-- Both actual alternate parent data outputs, with the real stage-two rotation
and arbitrary initial RAM words, in every source growth/shift branch. -/
theorem fftStageNSyncBramInitTwo_sem_data (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=some (fsbInitTwoOutput p word init q o ins T x shift rst t port) := by
  rw [fsbInit_data_sample p word init fuel T t port ins hp]
  have hn := d.data.inputsPositive
  have hw := d.data.widthPositive
  have hf : 0<(fftStageNButterfly p).FFTSize := by change 0<p.FFTSize; have := d.fft_size; omega
  have hbp : (fftStageNButterfly p).binPtIn≤(fftStageNButterfly p).inputBitWidth := d.input_bp
  have hq' := fsbPass_quant p q hq
  have htype : (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by rw [fsbTwo_type p word d]; decide
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s≤T, ((fsbInitButterflyInputs p word init ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},shift s / 2^(p.FFTStage-1)%2⟩ := by
        intro s hst
        exact fsbInitButterflyInputs_shift p word init ins T tyShift shift (by rw [d.stage_two]; decide)
          (hsw hg hh) (hshift hg hh) s hst
      have hc := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.data.sync hg hh (hv hg hh)
        hn hw hbp hf htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
        hq' (fsbPass_dynamic_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst)
        (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbInitTwo_twiddle_prefix p word d init q.code _ ins T x y rst H) rfl hs ht port hp
      simpa [fsbInitTwoOutput,fsbTableOutputWidth,fsbInitTwoData,hg,hh,fftStageNButterfly] using hc
    · have hc := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.data.sync hg hh hn hw hbp hf
        htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
        hq' (fsbPass_static_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
        (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst)
        (fsbInitTwo_twiddle_prefix p word d init q.code _ ins T x y rst H) ht port hp
      simpa [fsbInitTwoOutput,fsbTableOutputWidth,fsbInitTwoData,hg,hh,fftStageNButterfly] using hc
  · have hc := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.data.sync hg hn hw hbp (by omega)
      htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
      hq' (fsbPass_growth_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst)
      (fsbInitTwo_twiddle_prefix p word d init q.code _ ins T x y rst H) ht port hp
    simpa [fsbInitTwoOutput,fsbTableOutputWidth,fsbInitTwoData,hg,fftStageNButterfly] using hc

/-- Once a settled commutator sample has traversed the real stage-two
latency, both rotated butterfly operands agree, including saturation endpoints. -/
theorem fsbInitTwoOperand_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (ht : t≤T)
    (hcut : fsbInitCutoff p+butterflyStageTwoLatency (fftStageNButterfly p)≤t) :
    fsbInitTwoOperandA p word init ins T t=fsbTwoOperandA p x y rst t ∧
    fsbInitTwoOperandB p word init ins T x rst t=fsbTwoOperandB p x y rst t := by
  let b := fftStageNButterfly p
  let L := butterflyStageTwoLatency b
  have hc : fsbInitCutoff p+L≤t := by simpa [L,b] using hcut
  have hs : fsbInitCutoff p≤t-L := by omega
  have he := fsbInitData_after p word d.data init ins T x y rst
    H.aPresent H.bPresent H.resetPresent (t-L) (by omega) hs
  have hl : L≤t := by omega
  constructor
  · simp [fsbInitTwoOperandA,fsbTwoOperandA,butterflyStageTwoA,delayed,hl,L,b,he.1]
  · unfold fsbInitTwoOperandB fsbTwoOperandB
    rw [butterflyStageTwoB_after b _ (fsbSync p rst) d.mca d.alignment t hl,
      butterflyStageTwoB_after b _ (fsbSync p rst) d.mca d.alignment t hl]
    simp [twiddleStageTwoNegNow,busNegateOutput,busNegateLaneValue,delayed,L,b,he.2]

/-- Add the real stage-two twiddle latency to the pass arithmetic cutoff. -/
def fsbInitTwoCutoff (p : FftStageNP) : ℕ :=
  fsbInitPassCutoff p+butterflyStageTwoLatency (fftStageNButterfly p)

/-- Every stage-two growth/shift mode agrees after initialized RAM washout,
the real phase-controlled twiddle and the selected arithmetic pipeline. -/
theorem fsbInitTwoOutput_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T t port : ℕ)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst)
    (ht : t≤T) (hcut : fsbInitTwoCutoff p≤t) :
    fsbInitTwoOutput p word init q o ins T x shift rst t port =
      fsbTwoOutput p q o x y shift rst t port := by
  let C := fsbInitCutoff p+butterflyStageTwoLatency (fftStageNButterfly p)
  have ha : ∀ s, C ≤ s → s≤T →
      fsbInitTwoOperandA p word init ins T s=fsbTwoOperandA p x y rst s := by
    intro s hs hst
    exact (fsbInitTwoOperand_after p word d init ins T s x y rst H hst hs).1
  have hb : ∀ s, C ≤ s → s≤T →
      fsbInitTwoOperandB p word init ins T x rst s=fsbTwoOperandB p x y rst s := by
    intro s hs hst
    exact (fsbInitTwoOperand_after p word d init ins T s x y rst H hst hs).2
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hcut' : C+butterflyPassAddL (fftStageNButterfly p)+1+
          (fftStageNButterfly p).convLatency≤t := by
        simp [fsbInitTwoCutoff,fsbInitPassCutoff,hg,hh] at hcut
        dsimp [C]
        omega
      have he := fsbInitDynamic_suffix (fftStageNButterfly p) q o
        (fun s => shift s/2^(p.FFTStage-1)%2)
        (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst)
        (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) C T t ha hb ht hcut'
      simp [fsbInitTwoOutput,fsbTwoOutput,fsbInitTwoData,fsbTwoData,hg,hh,he]
    · have hcut' : C+butterflyPassAddL (fftStageNButterfly p)+
          (fftStageNButterfly p).convLatency≤t := by
        simp [fsbInitTwoCutoff,fsbInitPassCutoff,hg,hh] at hcut
        dsimp [C]
        omega
      have he := fsbInitStatic_suffix (fftStageNButterfly p) q o
        (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst)
        (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) C T t ha hb ht hcut'
      simp [fsbInitTwoOutput,fsbTwoOutput,fsbInitTwoData,fsbTwoData,hg,hh,he]
  · have hcut' : C+butterflyPassAddL (fftStageNButterfly p)+
        (fftStageNButterfly p).convLatency≤t := by
      simp [fsbInitTwoCutoff,fsbInitPassCutoff,hg] at hcut
      dsimp [C]
      omega
    have he := fsbInitGrowth_suffix (fftStageNButterfly p) q o
      (fsbInitTwoOperandA p word init ins T) (fsbInitTwoOperandB p word init ins T x rst)
      (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) C T t ha hb ht hcut'
    simp [fsbInitTwoOutput,fsbTwoOutput,fsbInitTwoData,fsbTwoData,hg,he]

/-- The actual alternate and original stage-two physical data ports agree once
the two RAM tours and all original butterfly registers have completed. -/
theorem fftStageNSyncBramInitTwo_sem_data_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hcut : fsbInitTwoCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramInitTwo_sem_data p word d init q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp,
    fftStageN_sync_bram_two_sem_data p word d q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp,
    fsbInitTwoOutput_after p word d init q o ins T t port x y shift rst H ht hcut]

end Casper.Blocks
