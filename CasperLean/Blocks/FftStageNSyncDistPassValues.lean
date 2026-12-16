/- Actual first-stage data and sync in all source shift modes. -/
import CasperLean.Blocks.FftStageNSyncDistPassInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdPassData (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthData (fftStageNButterfly p) q o (fsdDataA p x y rst) (fsdDataB p x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftData (fftStageNButterfly p) q o (fsdDataA p x y rst) (fsdDataB p x y rst) t
  else butterflyDynamicData (fftStageNButterfly p) q o (fsdShiftBit p shift) (fsdDataA p x y rst) (fsdDataB p x y rst) t

def fsdPassOutput (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : TV :=
  ⟨{w:=fsdTableOutputWidth p},field [fsdTableOutputWidth p,fsdTableOutputWidth p]
    (fsdPassData p q o x y shift rst t).bits port⟩

/-- Actual first-stage sum/difference after the source commutator. The pass-through
child has no coefficient latency and no extra internal B component bit. -/
theorem fftStageN_sync_dist_pass_sem_data (p : FftStageNP) (d : FftStageNSyncDistPassDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPassPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : 1 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) (hport : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      some (fsdPassOutput p q o x y shift rst t port) := by
  have hsamp : ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsdButterflyInputs p ins T) T)[port]?.bind (·[t]?)).getD none := by
    rw [fftStageN_sync_dist_pass_sem p d q o hq ho]
    interval_cases port <;> simpa [fftStageNSyncDistStreams] using fsdButterfly_sample p ins T _ t (by omega)
  rw [hsamp]
  have HI (ofl : ℤ) := fsdPass_input_prefix p d q.code ofl ins T x y rst H
  have htw := fsdPass_subSem p d
  have htype : (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by rw [fsdPass_type p d]; decide
  have hq' : butterflyQuantCode (fftStageNButterfly p).quantization=.ok q.code := by
    change butterflyQuantCode p.quantization=_; rw [hq]; exact butterflyGeneralTable_quant q
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s ≤ T, ((fsdButterflyInputs p ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},fsdShiftBit p shift s⟩ := by
        intro s hst
        exact fsdButterflyInputs_shift p ins T tyShift shift (by rw [d.stage_one]; omega)
          (by rw [d.stage_one]; exact hsw) (hshift hg hh) s hst
      have h := butterflyDynamic_sem_data_value (fftStageNButterfly p) d.synchronous hg hh (hv hg hh)
        d.inputs_pos d.input_width_pos d.input_bp d.fft_pos htype q o butterflyPassTwSem htw hq'
        (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
        64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsdDataA p x y rst) (fsdDataB p x y rst) (fsdShiftBit p shift) (HI _) rfl hs ht port hport
      simpa [fsdPassOutput,fsdTableOutputWidth,fsdPassData,hg,hh,fftStageNButterfly] using h
    · have h := butterflyStaticShift_sem_data_value (fftStageNButterfly p) d.synchronous hg hh
        d.inputs_pos d.input_width_pos d.input_bp d.fft_pos htype q o butterflyPassTwSem htw hq'
        (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
        64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
        (fsdDataA p x y rst) (fsdDataB p x y rst) (HI _) ht port hport
      simpa [fsdPassOutput,fsdTableOutputWidth,fsdPassData,hg,hh,fftStageNButterfly] using h
  · have h := butterflyGrowth_sem_data_value (fftStageNButterfly p) d.synchronous hg
      d.inputs_pos d.input_width_pos d.input_bp (by change p.FFTSize≠0; have := d.fft_pos; omega)
      htype q o butterflyPassTwSem htw hq'
      (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
      64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsdDataA p x y rst) (fsdDataB p x y rst) (HI _) ht port hport
    simpa [fsdPassOutput,fsdTableOutputWidth,fsdPassData,hg,fftStageNButterfly] using h

/-- The source first-stage sync path: actual countdown then actual parent registers. -/
theorem fftStageN_sync_dist_pass_sem_sync (p : FftStageNP) (d : FftStageNSyncDistPassDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSDStream) (rst : ℕ → Bool)
    (hr : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s))) (ht : t ≤ T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},delayed (butterflySyncLatency (fftStageNButterfly p)) 0
        (fun s => if fsdSync p rst s then 1 else 0) t⟩ := by
  rw [fftStageN_sync_dist_pass_sem p d q o hq ho]
  have h := butterfly_sem_sync_value (fftStageNButterfly p) d.synchronous d.inputs_pos
    (by change p.FFTSize≠0; have := d.fft_pos; omega) (by rw [fsdPass_type p d]; decide)
    butterflyPassTwSem (fsdPass_subSem p d) q.code (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode
    (by change butterflyQuantCode p.quantization=_; rw [hq]; exact butterflyGeneralTable_quant q)
    (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
    64 T t (fsdButterflyInputs p ins T) ht {w:=1,bool:=true} (fun s => if fsdSync p rst s then 1 else 0)
    (fsdPass_sync_prefix p _ _ ins T rst hr)
  have hs := (fsdButterfly_sample p ins T 3 t (by omega)).trans h
  simpa [fftStageNSyncDistStreams] using hs

end Casper.Blocks
