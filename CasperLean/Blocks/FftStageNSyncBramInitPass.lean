/- Actual stage-one butterfly output on the alternate initialized BRAM graph.
This file does not bind the alternate graph to the frozen FFT initializer. -/
import CasperLean.Blocks.FftStageNSyncBramInitCausality
import CasperLean.Blocks.FftStageNSyncBramPassValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual alternate stage's butterfly node uses the original generated
butterfly child and the original physical input streams. -/
theorem fsbInitButterfly_sample (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T q t : ℕ) (hq : q<4) :
    ((fsbButterfly (fftStageNSyncBramInitialized p word init) ins T)[q]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p))
        (fsbInitButterflyInputs p word init ins T) T)[q]?.bind (·[t]?)).getD none := by
  unfold fsbButterfly fsbStep
  simp only [fsbPrim,fftStageNSyncBramInitialized]
  exact run_lib_sample ins T "casper_library_ffts/butterfly_direct" (fftStageNButterflyMask p) 4 4 _ _ q t hq

/-- Physical alternate stage data ports are its real butterfly child outputs. -/
theorem fsbInit_data_sample (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (fuel T t port : ℕ) (ins : Array FSBStream) (hp : port<2) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none =
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p))
        (fsbInitButterflyInputs p word init ins T) T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramInitGraph_sem]
  interval_cases port <;> simpa [fftStageNSyncBramStreams] using
    fsbInitButterfly_sample p word init ins T _ t (by omega)

/-- The source shift selector retains its actual Boolean tag and source bit. -/
theorem fsbInitButterflyInputs_shift (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (ty : Ty) (shift : ℕ → ℕ)
    (hs : 0<p.FFTStage) (hw : p.FFTStage≤ty.w)
    (hshift : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,shift s⟩)
    (t : ℕ) (ht : t≤T) :
    ((fsbInitButterflyInputs p word init ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},shift t / 2^(p.FFTStage-1)%2⟩ := by
  simpa [fsbInitButterflyInputs,fftStageNSyncBramInitialized] using
    fsbSlice0_value (fftStageNSyncBramInitialized p word init) ins T ty shift hs hw hshift t ht

/-- Actual pass-through twiddle outputs, with arbitrary initialized startup
words and no raw-word fit assumption. -/
theorem fsbInitPass_input_prefix (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (init : ℕ → Ty → List ℕ) (q o : ℤ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) :
    ButterflyTwiddlePrefix (fftStageNButterfly p) q o butterflyPassTwSem
      (fsbInitButterflyInputs p word init ins T) T {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) where
  aWidth := by rfl
  bWidth := by simp only [butterflyArithmeticBWidth,fsbPass_butterfly_type p word d]; rfl
  aPresent := by
    intro s hs
    rw [butterflyPassTwiddle_sample _ q o _ T s 0 (by omega) hs]
    exact (fsbInitButterflyInputs_all p word d.data init ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs).1
  bPresent := by
    intro s hs
    rw [butterflyPassTwiddle_sample _ q o _ T s 1 (by omega) hs]
    exact (fsbInitButterflyInputs_all p word d.data init ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hs).2

def fsbInitPassData (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  let a := fsbInitSecond p word init ins T
  let b := fsbInitBypass p word init ins T x rst
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o a b t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o a b t
  else butterflyDynamicData (fftStageNButterfly p) q o
    (fun s => shift s / 2^(p.FFTStage-1)%2) a b t

def fsbInitPassOutput (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T : ℕ)
    (x shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsbTableOutputWidth p},Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p]
    (fsbInitPassData p word init q o ins T x shift rst t).bits port⟩

/-- Every source shift branch at the actual alternate parent data ports,
including arbitrary startup from the initialized RAMs. -/
theorem fftStageNSyncBramInitPass_sem_data (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=some (fsbInitPassOutput p word init q o ins T x shift rst t port) := by
  rw [fsbInit_data_sample p word init fuel T t port ins hp]
  have hn := d.data.inputsPositive
  have hw := d.data.widthPositive
  have hf : 0<(fftStageNButterfly p).FFTSize := d.fft_size
  have hbp : (fftStageNButterfly p).binPtIn≤(fftStageNButterfly p).inputBitWidth := d.input_bp
  have hq' := fsbPass_quant p q hq
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s≤T, ((fsbInitButterflyInputs p word init ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},shift s / 2^(p.FFTStage-1)%2⟩ := by
        intro s hst
        exact fsbInitButterflyInputs_shift p word init ins T tyShift shift (by rw [d.stage_one]; decide)
          (hsw hg hh) (hshift hg hh) s hst
      have hc := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.data.sync hg hh (hv hg hh)
        hn hw hbp hf (fsbPass_not_coeff1 p word d) q o butterflyPassTwSem (fsbPass_subSem p word d)
        hq' (fsbPass_dynamic_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst)
        (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbInitPass_input_prefix p word d init q.code _ ins T x y rst H) rfl hs ht port hp
      simpa [fsbInitPassOutput,fsbTableOutputWidth,fsbInitPassData,hg,hh,fftStageNButterfly] using hc
    · have hc := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.data.sync hg hh hn hw hbp hf
        (fsbPass_not_coeff1 p word d) q o butterflyPassTwSem (fsbPass_subSem p word d)
        hq' (fsbPass_static_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
        (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst)
        (fsbInitPass_input_prefix p word d init q.code _ ins T x y rst H) ht port hp
      simpa [fsbInitPassOutput,fsbTableOutputWidth,fsbInitPassData,hg,hh,fftStageNButterfly] using hc
  · have hc := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.data.sync hg hn hw hbp (by omega)
      (fsbPass_not_coeff1 p word d) q o butterflyPassTwSem (fsbPass_subSem p word d)
      hq' (fsbPass_growth_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T)
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst)
      (fsbInitPass_input_prefix p word d init q.code _ ins T x y rst H) ht port hp
    simpa [fsbInitPassOutput,fsbTableOutputWidth,fsbInitPassData,hg,fftStageNButterfly] using hc

/-- The pass branch's input cutoff plus the exact source butterfly data
latency. Dynamic shifts add the physical mux cycle. -/
def fsbInitPassCutoff (p : FftStageNP) : ℕ :=
  fsbInitCutoff p+butterflyPassAddL (fftStageNButterfly p)+
    (fftStageNButterfly p).convLatency+
    (if p.bitgrowth then 0 else if p.hardcodeShifts then 0 else 1)

/-- Every pass-through output mode agrees after initialized RAM washout and the
actual arithmetic pipeline. The physical shift stream is the same on both sides. -/
theorem fsbInitPassOutput_after (p : FftStageNP) (word : ℕ)
    (h : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf) (ins : Array FSBStream) (T t port : ℕ)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst)
    (ht : t≤T) (hcut : fsbInitPassCutoff p≤t) :
    fsbInitPassOutput p word init q o ins T x shift rst t port =
      fsbPassOutput p q o x y shift rst t port := by
  have ha : ∀ s, fsbInitCutoff p ≤ s → s≤T →
      fsbInitSecond p word init ins T s=fsbDataA p x y rst s := by
    intro s hs hst
    exact (fsbInitData_after p word h init ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hst hs).1
  have hb : ∀ s, fsbInitCutoff p ≤ s → s≤T →
      fsbInitBypass p word init ins T x rst s=fsbDataB p x y rst s := by
    intro s hs hst
    exact (fsbInitData_after p word h init ins T x y rst
      H.aPresent H.bPresent H.resetPresent s hst hs).2
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hcut' : fsbInitCutoff p+butterflyPassAddL (fftStageNButterfly p)+1+
          (fftStageNButterfly p).convLatency≤t := by
        simp [fsbInitPassCutoff,hg,hh] at hcut
        omega
      have he := fsbInitDynamic_suffix (fftStageNButterfly p) q o
        (fun s => shift s/2^(p.FFTStage-1)%2)
        (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst)
        (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbInitCutoff p) T t ha hb ht hcut'
      simp [fsbInitPassOutput,fsbPassOutput,fsbInitPassData,fsbPassData,hg,hh,he]
    · have hcut' : fsbInitCutoff p+butterflyPassAddL (fftStageNButterfly p)+
          (fftStageNButterfly p).convLatency≤t := by
        simpa [fsbInitPassCutoff,hg,hh] using hcut
      have he := fsbInitStatic_suffix (fftStageNButterfly p) q o
        (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst)
        (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbInitCutoff p) T t ha hb ht hcut'
      simp [fsbInitPassOutput,fsbPassOutput,fsbInitPassData,fsbPassData,hg,hh,he]
  · have hcut' : fsbInitCutoff p+butterflyPassAddL (fftStageNButterfly p)+
        (fftStageNButterfly p).convLatency≤t := by
      simpa [fsbInitPassCutoff,hg] using hcut
    have he := fsbInitGrowth_suffix (fftStageNButterfly p) q o
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst)
      (fsbDataA p x y rst) (fsbDataB p x y rst) (fsbInitCutoff p) T t ha hb ht hcut'
    simp [fsbInitPassOutput,fsbPassOutput,fsbInitPassData,fsbPassData,hg,he]

/-- At both actual physical stage-one data ports, the alternate initialized
source-form graph equals the existing generated zero graph after the explicit
RAM and butterfly cutoff. No initialized startup values are equated. -/
theorem fftStageNSyncBramInitPass_sem_data_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) (hcut : fsbInitPassCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[port]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramInitPass_sem_data p word d init q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp,
    fftStageN_sync_bram_pass_sem_data p word d q o hq ho fuel T t port ins x y shift rst
      H tyShift hsw hshift hv ht hp,
    fsbInitPassOutput_after p word d.data init q o ins T t port x y shift rst H ht hcut]

end Casper.Blocks
