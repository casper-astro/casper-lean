/- Actual source stage-two flag predicates and registered incoming-flag merge. -/
import CasperLean.Blocks.FftStageNSyncDistTwoValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdTwoRawFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthFlags (fftStageNButterfly p) q o (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftFlags (fftStageNButterfly p) q o (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t
  else butterflyDynamicFlags (fftStageNButterfly p) q o (fsdShiftBit p shift) (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t

def fsdTwoChildFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.concat ((List.range p.nInputs).map fun i =>
    (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
      (fsdTwoRawFlags p q o x y shift rst s).bits i ≠ 0 then 1 else 0) t,1))

theorem fsdTwo_child_flags (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (T t : ℕ) (ins : Array FSDStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : 2 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t ≤ T) :
    ((fsdButterfly (fftStageNSyncDistResolved p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},fsdTwoChildFlags p q o x y shift rst t⟩ := by
  rw [fsdButterfly_sample p ins T 2 t (by omega)]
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
      have h := butterflyDynamic_sem_flags_value (fftStageNButterfly p) d.synchronous hg hh (hv hg hh)
        d.inputs_pos d.input_width_pos d.input_bp (by change 0<p.FFTSize; have := d.fft_min; omega) htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) htw hq'
        (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
        64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) (fsdShiftBit p shift) (HI _) rfl hs ht
      simpa [fsdTwoChildFlags,fsdTwoRawFlags,hg,hh,fftStageNButterfly] using h
    · have h := butterflyStaticShift_sem_flags_value (fftStageNButterfly p) d.synchronous hg hh
        d.inputs_pos d.input_width_pos d.input_bp (by change 0<p.FFTSize; have := d.fft_min; omega) htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) htw hq'
        (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
        64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
        (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) (HI _) ht
      simpa [fsdTwoChildFlags,fsdTwoRawFlags,hg,hh,fftStageNButterfly] using h
  · have h := butterflyGrowth_sem_flags_value (fftStageNButterfly p) d.synchronous hg
      d.inputs_pos d.input_width_pos d.input_bp (by change p.FFTSize≠0; have := d.fft_min; omega)
      htype q o (butterflyStageTwoTwSem (fftStageNButterfly p)) htw hq'
      (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow (fftStageNButterfly p) q o)
      64 T t (fsdButterflyInputs p ins T) {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) (HI _) ht
    simpa [fsdTwoChildFlags,fsdTwoRawFlags,hg,fftStageNButterfly] using h

/-- The final flag bus includes the original one-cycle incoming-flag merge. -/
theorem fftStageN_sync_dist_two_sem_flags (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSDStream) (x y shift incoming : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistTwoPrefix p ins T x y rst)
    (tyShift : Ty) (hsw : 2 ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s ≤ T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false → (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (hi : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},incoming s⟩)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0 (fun s => fsdFlagOr p.nInputs
        (fsdTwoChildFlags p q o x y shift rst s) (incoming s)) t⟩ := by
  rw [fftStageN_sync_dist_two_sem p d q o hq ho]
  have hf : ∀ s ≤ T, ((fsdButterfly (fftStageNSyncDistResolved p) ins T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nInputs},fsdTwoChildFlags p q o x y shift rst s⟩ :=
    fun s hs => fsdTwo_child_flags p d q o hq ho T s ins x y shift rst H tyShift hsw hshift hv hs
  simpa [fftStageNSyncDistStreams] using
    fsdLogical_value p ins T (fsdTwoChildFlags p q o x y shift rst) incoming hf hi t ht

end Casper.Blocks
