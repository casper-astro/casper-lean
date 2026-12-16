/- Actual second-stage data and sync in all source shift modes. -/
import CasperLean.Blocks.FftStageNSyncDistTwoInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdTwoData (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t
  else butterflyDynamicData (fftStageNButterfly p) q o (fsdShiftBit p shift) (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t

def fsdTwoOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsdTableOutputWidth p},field [fsdTableOutputWidth p,fsdTableOutputWidth p]
    (fsdTwoData p q o x y shift rst t).bits port⟩

/-- Actual second-stage sum/difference after the source commutator. The actual
stage-two child retains its counter phase, saturation and source timing. -/
theorem fftStageN_sync_dist_two_sem_data (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : 2 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) (hport : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsdTwoOutput p q o x y shift rst t port) := by
  have hsamp : ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsdButterflyInputs p ins T) T)[port]?.bind (·[t]?)).getD none := by
    rw [fftStageN_sync_dist_two_sem p d q o hq ho]
    interval_cases port <;> simpa [fftStageNSyncDistStreams] using fsdButterfly_sample p ins T _ t (by omega)
  rw [hsamp]
  have HI (ofl : ℤ) := fsdTwo_input_prefix p d q.code ofl ins T x y rst H
  have htw := fsdTwo_subSem p d
  have htype : (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by rw [fsdTwo_type p d]; decide
  have hq' : butterflyQuantCode (fftStageNButterfly p).quantization=.ok q.code := by
    change butterflyQuantCode p.quantization=_; rw [hq]; exact butterflyGeneralTable_quant q
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s ≤ T, ((fsdButterflyInputs p ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},fsdShiftBit p shift s⟩ := by
        intro s hst
        exact fsdButterflyInputs_shift p ins T tyShift shift (by rw [d.stage_two]; omega)
          (by rw [d.stage_two]; exact hsw) (hshift hg hh) s hst
      have h := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.synchronous hg hh (hv hg hh)
        d.inputs_pos d.input_width_pos d.input_bp (by change 0<p.FFTSize; have := d.fft_min; omega) htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) htw hq'
        (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
        64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) (fsdShiftBit p shift) (HI _) rfl hs ht port hport
      simpa [fsdTwoOutput,fsdTableOutputWidth,fsdTwoData,hg,hh,fftStageNButterfly] using h
    · have h := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.synchronous hg hh
        d.inputs_pos d.input_width_pos d.input_bp (by change 0<p.FFTSize; have := d.fft_min; omega) htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) htw hq'
        (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
        64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
        (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) (HI _) ht port hport
      simpa [fsdTwoOutput,fsdTableOutputWidth,fsdTwoData,hg,hh,fftStageNButterfly] using h
  · have h := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.synchronous hg
      d.inputs_pos d.input_width_pos d.input_bp (by change p.FFTSize≠0; have := d.fft_min; omega)
      htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) htw hq'
      (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
      64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) (HI _) ht port hport
    simpa [fsdTwoOutput,fsdTableOutputWidth,fsdTwoData,hg,fftStageNButterfly] using h

/-- The source second-stage sync path: actual countdown then actual parent registers. -/
theorem fftStageN_sync_dist_two_sem_sync (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSDStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst) (ht : t ≤ T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflyStageTwoLatency (fftStageNButterfly p)+butterflySyncLatency (fftStageNButterfly p)) 0
        (fun s => if fsdSync p rst s then 1 else 0) t⟩ := by
  rw [fftStageN_sync_dist_two_sem p d q o hq ho]
  have h := butterfly_sem_sync_value (fftStageNButterfly p) d.synchronous d.inputs_pos
    (by change p.FFTSize≠0; have := d.fft_min; omega) (by rw [fsdTwo_type p d]; decide)
    (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsdTwo_subSem p d) q.code (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode
    (by change butterflyQuantCode p.quantization=_; rw [hq]; exact butterflyGeneralTable_quant q)
    (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
    64 T t (fsdButterflyInputs p ins T) ht {w:=1,bool:=true} (butterflyStageTwoSync (fftStageNButterfly p) (fsdSync p rst))
    (fsdTwo_sync_prefix p d _ _ ins T x y rst H)
  simp only [butterflyStageTwoSync,delayed_delayed] at h
  rw [Nat.add_comm (butterflySyncLatency (fftStageNButterfly p))] at h
  have hs := (fsdButterfly_sample p ins T 3 t (by omega)).trans h
  simpa [fftStageNSyncDistStreams] using hs

end Casper.Blocks
