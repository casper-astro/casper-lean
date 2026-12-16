/- All source growth/shift branches of the synchronous BRAM stage-one butterfly. -/
import CasperLean.Blocks.FftStageNSyncBramPassInputs
import CasperLean.Blocks.FftStageNSyncBramTableUnified
import CasperLean.Blocks.ButterflyStaticShiftOutputs
import CasperLean.Blocks.ButterflyDynamicShiftOutputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem fsbPass_quant (p : FftStageNP) (q : BusConvertQuant)
    (hq : p.quantization=twiddleGeneralQuantString q) :
    butterflyQuantCode (fftStageNButterfly p).quantization=.ok q.code := by
  rw [show (fftStageNButterfly p).quantization=p.quantization from rfl,hq]
  exact butterflyGeneralTable_quant q

theorem fsbPass_growth_overflow (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    butterflyOverflowCode (fftStageNButterfly p).overflow=.ok (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode := by
  rw [show (fftStageNButterfly p).overflow=p.overflow from rfl,ho]
  exact butterflyGeneralTable_overflow _ _ _

theorem fsbPass_static_overflow (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    butterflyOverflowCode (fftStageNButterfly p).overflow=.ok (butterflyStaticShiftLane (fftStageNButterfly p) q o).overflowCode := by
  rw [show (fftStageNButterfly p).overflow=p.overflow from rfl,ho]
  cases o <;> rfl

theorem fsbPass_dynamic_overflow (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (ho : p.overflow=twiddleGeneralOverflowString o) :
    butterflyOverflowCode (fftStageNButterfly p).overflow=.ok (butterflyDynamicLane (fftStageNButterfly p) q o).overflowCode := by
  rw [show (fftStageNButterfly p).overflow=p.overflow from rfl,ho]
  cases o <;> rfl

def fsbPassData (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o (fsbDataA p x y rst) (fsbDataB p x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o
    (fsbDataA p x y rst) (fsbDataB p x y rst) t
  else butterflyDynamicData (fftStageNButterfly p) q o (fun s => shift s / 2^(p.FFTStage-1)%2)
    (fsbDataA p x y rst) (fsbDataB p x y rst) t

def fsbPassOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsbTableOutputWidth p},Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p]
    (fsbPassData p q o x y shift rst t).bits port⟩

/-- Both physical data ports of the actual stage-one BRAM source, covering all
three source shift branches and arbitrary raw packed A/B words. -/
theorem fftStageN_sync_bram_pass_sem_data (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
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
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsbPassOutput p q o x y shift rst t port) := by
  rw [fsbPass_data_sample p word d q o hq ho fuel T t port ins hp]
  have hn := d.data.inputsPositive
  have hw := d.data.widthPositive
  have hf : 0<(fftStageNButterfly p).FFTSize := d.fft_size
  have hbp : (fftStageNButterfly p).binPtIn≤(fftStageNButterfly p).inputBitWidth := d.input_bp
  have hq' := fsbPass_quant p q hq
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s≤T, ((fsbButterflyInputs p ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},shift s / 2^(p.FFTStage-1)%2⟩ := by
        intro s hst
        exact fsbButterflyInputs_shift p ins T tyShift shift (by rw [d.stage_one]; decide)
          (hsw hg hh) (hshift hg hh) s hst
      have hc := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.data.sync hg hh (hv hg hh)
        hn hw hbp hf (fsbPass_not_coeff1 p word d) q o butterflyPassTwSem (fsbPass_subSem p word d)
        hq' (fsbPass_dynamic_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsbDataA p x y rst) (fsbDataB p x y rst) (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbPass_input_prefix p word d q.code _ ins T x y rst H) rfl hs ht port hp
      simpa [fsbPassOutput,fsbTableOutputWidth,fsbPassData,hg,hh,fftStageNButterfly] using hc
    · have hc := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.data.sync hg hh hn hw hbp hf
        (fsbPass_not_coeff1 p word d) q o butterflyPassTwSem (fsbPass_subSem p word d)
        hq' (fsbPass_static_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbDataA p x y rst) (fsbDataB p x y rst)
        (fsbPass_input_prefix p word d q.code _ ins T x y rst H) ht port hp
      simpa [fsbPassOutput,fsbTableOutputWidth,fsbPassData,hg,hh,fftStageNButterfly] using hc
  · have hc := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.data.sync hg hn hw hbp (by omega)
      (fsbPass_not_coeff1 p word d) q o butterflyPassTwSem (fsbPass_subSem p word d)
      hq' (fsbPass_growth_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbDataA p x y rst) (fsbDataB p x y rst)
      (fsbPass_input_prefix p word d q.code _ ins T x y rst H) ht port hp
    simpa [fsbPassOutput,fsbTableOutputWidth,fsbPassData,hg,fftStageNButterfly] using hc

/-- Boolean sync uses the actual cyclic stage delay and original butterfly sync registers. -/
theorem fftStageN_sync_bram_pass_sem_sync (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflySyncLatency (fftStageNButterfly p)) 0
        (fun s => if fsbSync p rst s then 1 else 0) t⟩ := by
  rw [fsbPass_sync_sample p word d q o hq ho fuel T t ins]
  exact butterfly_sem_sync_value (fftStageNButterfly p) d.data.sync d.data.inputsPositive
    (by change p.FFTSize≠0; have := d.fft_size; omega)
    (fsbPass_not_coeff1 p word d) butterflyPassTwSem (fsbPass_subSem p word d) q.code
    (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode (fsbPass_quant p q hq)
    (fsbPass_growth_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T) ht {w:=1,bool:=true}
    (fun s => if fsbSync p rst s then 1 else 0)
    (fsbPass_sync_prefix p word d q.code _ ins T x y rst H)

end Casper.Blocks
