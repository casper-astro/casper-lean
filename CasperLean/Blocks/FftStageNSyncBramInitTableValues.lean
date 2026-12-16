/- Actual table butterfly arithmetic under unrestricted initialized RAM startup. -/
import CasperLean.Blocks.FftStageNSyncBramInitTablePrefix

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbInitTableA (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → ℕ :=
  delayed (butterflyGeneralTableLatency (fftStageNButterfly p)) 0
    (fsbTableRawA (butterflyTwiddleParams (fftStageNButterfly p))
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst))

def fsbInitTableB (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  (fsbTableRawOutput (butterflyTwiddleParams (fftStageNButterfly p)) p.FFTStage q o
    (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) t).bits

theorem fsbInitTable_twiddle_prefix (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams
      (twiddleGeneralCoeffParams (butterflyTwiddleParams (fftStageNButterfly p))) p.FFTStage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q.code ofl
      (butterflyGeneralTableTwSem (fftStageNButterfly p) p.FFTStage plan q o)
      (fsbInitButterflyInputs p word init ins T) T {w:=fsdPackedWidth p}
      {w:=2*p.nInputs*(p.inputBitWidth+1)}
      (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst) := by
  exact fsbTableRaw_twiddle_prefix (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) plan hp storage q o ofl
    (fsbInitButterflyInputs p word init ins T) T
    (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst)
    (fsbInitTable_child_prefix p word d init ins T x y rst H)

def fsbInitTableData (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  let a := fsbInitTableA p word init ins T x rst
  let b := fsbInitTableB p word init q o ins T x rst
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o a b t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o a b t
  else butterflyDynamicData (fftStageNButterfly p) q o
    (fun s => shift s / 2^(p.FFTStage-1)%2) a b t

def fsbInitTableOutput (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsbTableOutputWidth p},Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p]
    (fsbInitTableData p word init q o ins T x shift rst t).bits port⟩

/-- Both physical outputs of the real alternate table butterfly for arbitrary
initialized words. Source ROM, frame packing, and all selected shift modes are retained. -/
theorem fftStageNSyncBramInitTable_sem_data (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hport : port<2) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=some (fsbInitTableOutput p word init q o ins T x shift rst t port) := by
  rw [fsbInit_data_sample p word init fuel T t port ins hport]
  let bd := fsbTable_butterfly_domain p word d
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan (fftStageNButterfly p) p.FFTStage bd
  have hn := d.data.inputsPositive
  have hw := d.data.widthPositive
  have hf : 0<(fftStageNButterfly p).FFTSize := by change 0<p.FFTSize; have := d.stage_upper; have := d.stage_lower; omega
  have hbp : (fftStageNButterfly p).binPtIn≤(fftStageNButterfly p).inputBitWidth := d.input_bp
  have hq' := fsbPass_quant p q hq
  have htype : (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by
    rw [butterflyGeneralTable_type _ _ bd]; decide
  have hsem := butterflyGeneralTable_subSem (fftStageNButterfly p) p.FFTStage bd plan hp q o hq ho
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s≤T, ((fsbInitButterflyInputs p word init ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},shift s / 2^(p.FFTStage-1)%2⟩ := by
        intro s hst
        exact fsbInitButterflyInputs_shift p word init ins T tyShift shift (by have := d.stage_lower; omega)
          (hsw hg hh) (hshift hg hh) s hst
      have hc := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.data.sync hg hh (hv hg hh)
        hn hw hbp hf htype q o _ hsem hq' (fsbPass_dynamic_overflow p q o ho)
        64 T t (fsbInitButterflyInputs p word init ins T)
        {w:=fsdPackedWidth p} {w:=2*p.nInputs*(p.inputBitWidth+1)} {w:=1,bool:=true}
        (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst)
        (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbInitTable_twiddle_prefix p word d init plan hp storage q o _ ins T x y rst H) rfl hs ht port hport
      simpa [fsbInitTableOutput,fsbTableOutputWidth,fsbInitTableData,hg,hh,fftStageNButterfly] using hc
    · have hc := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.data.sync hg hh hn hw hbp hf
        htype q o _ hsem hq' (fsbPass_static_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
        {w:=fsdPackedWidth p} {w:=2*p.nInputs*(p.inputBitWidth+1)}
        (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst)
        (fsbInitTable_twiddle_prefix p word d init plan hp storage q o _ ins T x y rst H) ht port hport
      simpa [fsbInitTableOutput,fsbTableOutputWidth,fsbInitTableData,hg,hh,fftStageNButterfly] using hc
  · have hc := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.data.sync hg hn hw hbp (by omega)
      htype q o _ hsem hq' (fsbPass_growth_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
      {w:=fsdPackedWidth p} {w:=2*p.nInputs*(p.inputBitWidth+1)}
      (fsbInitTableA p word init ins T x rst) (fsbInitTableB p word init q o ins T x rst)
      (fsbInitTable_twiddle_prefix p word d init plan hp storage q o _ ins T x y rst H) ht port hport
    simpa [fsbInitTableOutput,fsbTableOutputWidth,fsbInitTableData,hg,fftStageNButterfly] using hc

end Casper.Blocks
