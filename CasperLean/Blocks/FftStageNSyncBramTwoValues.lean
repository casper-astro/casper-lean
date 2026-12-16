/- Actual stage-two BRAM outputs with phase-controlled, saturating twiddle. -/
import CasperLean.Blocks.FftStageNSyncBramTwoPrefix
import CasperLean.Blocks.FftStageNSyncBramPassValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbTwoData (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o
    (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o
    (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) t
  else butterflyDynamicData (fftStageNButterfly p) q o (fun s => shift s / 2^(p.FFTStage-1)%2)
    (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) t

def fsbTwoOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsbTableOutputWidth p},Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p]
    (fsbTwoData p q o x y shift rst t).bits port⟩

/-- Both actual data ports retain the source phase counter, saturation,
BRAM timing and all three growth/shift branches. -/
theorem fftStageN_sync_bram_two_sem_data (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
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
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsbTwoOutput p q o x y shift rst t port) := by
  rw [fsbTwo_data_sample p word d q o hq ho fuel T t port ins hp]
  have hn := d.data.inputsPositive
  have hw := d.data.widthPositive
  have hf : 0<(fftStageNButterfly p).FFTSize := by change 0<p.FFTSize; have := d.fft_size; omega
  have hbp : (fftStageNButterfly p).binPtIn≤(fftStageNButterfly p).inputBitWidth := d.input_bp
  have hq' := fsbPass_quant p q hq
  have htype : (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by rw [fsbTwo_type p word d]; decide
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s≤T, ((fsbButterflyInputs p ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},shift s / 2^(p.FFTStage-1)%2⟩ := by
        intro s hst
        exact fsbButterflyInputs_shift p ins T tyShift shift (by rw [d.stage_two]; decide)
          (hsw hg hh) (hshift hg hh) s hst
      have hc := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.data.sync hg hh (hv hg hh)
        hn hw hbp hf htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
        hq' (fsbPass_dynamic_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbTwo_twiddle_prefix p word d q.code _ ins T x y rst H) rfl hs ht port hp
      simpa [fsbTwoOutput,fsbTableOutputWidth,fsbTwoData,hg,hh,fftStageNButterfly] using hc
    · have hc := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.data.sync hg hh hn hw hbp hf
        htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
        hq' (fsbPass_static_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst)
        (fsbTwo_twiddle_prefix p word d q.code _ ins T x y rst H) ht port hp
      simpa [fsbTwoOutput,fsbTableOutputWidth,fsbTwoData,hg,hh,fftStageNButterfly] using hc
  · have hc := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.data.sync hg hn hw hbp (by omega)
      htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
      hq' (fsbPass_growth_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst)
      (fsbTwo_twiddle_prefix p word d q.code _ ins T x y rst H) ht port hp
    simpa [fsbTwoOutput,fsbTableOutputWidth,fsbTwoData,hg,fftStageNButterfly] using hc

/-- Source Boolean sync travels through the stage-two child and butterfly. -/
theorem fftStageN_sync_bram_two_sem_sync (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflySyncLatency (fftStageNButterfly p)) 0
        (butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst)) t⟩ := by
  rw [fsbTwo_sync_sample p word d q o hq ho fuel T t ins]
  exact butterfly_sem_sync_value (fftStageNButterfly p) d.data.sync d.data.inputsPositive
    (by change p.FFTSize≠0; have := d.fft_size; omega) (by rw [fsbTwo_type p word d]; decide)
    (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d) q.code
    (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode (fsbPass_quant p q hq)
    (fsbPass_growth_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T) ht {w:=1,bool:=true}
    (butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst))
    (fsbTwo_twiddle_sync_prefix p word d q.code _ ins T x y rst H)

end Casper.Blocks
