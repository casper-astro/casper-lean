/- Actual stock flags and registered incoming-flag merge of stage two. -/
import CasperLean.Blocks.FftStageNSyncBramTwoValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsbTwoRawFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : TV :=
  if p.bitgrowth then butterflyGrowthFlags (fftStageNButterfly p) q o (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) t
  else if p.hardcodeShifts then butterflyStaticShiftFlags (fftStageNButterfly p) q o
    (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) t
  else butterflyDynamicFlags (fftStageNButterfly p) q o (fun s => shift s / 2^(p.FFTStage-1)%2)
    (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) t

def fsbTwoChildFlags (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  Casper.concat ((List.range p.nInputs).map fun i =>
    (delayed 1 0 (fun s => if butterflyFlagPair p.nInputs
      (fsbTwoRawFlags p q o x y shift rst s).bits i ≠ 0 then 1 else 0) t,1))

/-- Physical butterfly flags use the real stock predicate and comparison delay. -/
theorem fsbTwo_child_flags (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (T t : ℕ) (ins : Array FSBStream) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid) (ht : t≤T) :
    ((fsbButterfly (fftStageNSyncBramResolved p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},fsbTwoChildFlags p q o x y shift rst t⟩ := by
  rw [fsbButterfly_sample p ins T 2 t (by omega)]
  have hn := d.data.inputsPositive
  have hw := d.data.widthPositive
  have hf : 0<(fftStageNButterfly p).FFTSize := by change 0<p.FFTSize; have := d.fft_size; omega
  have hbp : (fftStageNButterfly p).binPtIn≤(fftStageNButterfly p).inputBitWidth := d.input_bp
  have hq' := fsbPass_quant p q hq
  cases hg : p.bitgrowth
  · cases hh : p.hardcodeShifts
    · have hs : ∀ s≤T, ((fsbButterflyInputs p ins T)[3]?.bind (·[s]?)).getD none=
          some ⟨{w:=1,bool:=true},shift s / 2^(p.FFTStage-1)%2⟩ := by
        intro s hst
        exact fsbButterflyInputs_shift p ins T tyShift shift (by rw [d.stage_two]; decide)
          (hsw hg hh) (hshift hg hh) s hst
      have hc := butterflyDynamic_sem_flags_value (fftStageNButterfly p) d.data.sync hg hh (hv hg hh)
        hn hw hbp hf (by rw [fsbTwo_type p word d]; decide) q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
        hq' (fsbPass_dynamic_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} {w:=1,bool:=true}
        (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst) (fun s => shift s / 2^(p.FFTStage-1)%2)
        (fsbTwo_twiddle_prefix p word d q.code _ ins T x y rst H) rfl hs ht
      simpa [fsbTwoChildFlags,fsbTwoRawFlags,hg,hh,fftStageNButterfly] using hc
    · have hc := butterflyStaticShift_sem_flags_value (fftStageNButterfly p) d.data.sync hg hh hn hw hbp hf
        (by rw [fsbTwo_type p word d]; decide) q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
        hq' (fsbPass_static_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
        {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst)
        (fsbTwo_twiddle_prefix p word d q.code _ ins T x y rst H) ht
      simpa [fsbTwoChildFlags,fsbTwoRawFlags,hg,hh,fftStageNButterfly] using hc
  · have hc := butterflyGrowth_sem_flags_value (fftStageNButterfly p) d.data.sync hg hn hw hbp (by omega)
      (by rw [fsbTwo_type p word d]; decide) q o (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d)
      hq' (fsbPass_growth_overflow p q o ho) 64 T t (fsbButterflyInputs p ins T)
      {w:=fsdPackedWidth p} {w:=fsdPackedWidth p} (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst)
      (fsbTwo_twiddle_prefix p word d q.code _ ins T x y rst H) ht
    simpa [fsbTwoChildFlags,fsbTwoRawFlags,hg,fftStageNButterfly] using hc

/-- The physical output includes source incoming flags in the real registered
width-n bitwise Logical block. -/
theorem fftStageN_sync_bram_two_sem_flags (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y shift ext : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (he : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},ext s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (fftStageN p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0
        (fun s => fsbOrBits p.nInputs (fsbTwoChildFlags p q o x y shift rst s) (ext s)) t⟩ := by
  rw [fftStageN_sync_bram_two_sem p word d q o hq ho]
  change ((fsbAt (fsbLogical (fftStageNSyncBramResolved p) ins T) T 0)[t]?.getD none)=_
  rw [fsbAt_sample]
  unfold fsbLogical fsbStep
  change ((runBlockStreams ins T (.logical .or 2 1)
    [fsbAt (fsbButterfly (fftStageNSyncBramResolved p) ins T) T 2,fsbInput ins T 2])[0]?.bind
      (·[t]?)).getD none=_
  apply run_comb_delayed ins T (.logical .or 2 1) _ rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=p.nInputs},fsbTwoChildFlags p q o x y shift rst s⟩,⟨{w:=p.nInputs},ext s⟩]) {w:=p.nInputs} _
  · intro s hs
    simp only [List.map_cons,List.map_nil,fsbAt_sample,fsbInput_sample _ _ _ _ hs]
    rw [fsbTwo_child_flags p word d q o hq ho T s ins x y shift rst H tyShift hsw hshift hv hs,he s hs]
    rfl
  · intro s _
    exact fsbOr_eval p.nInputs _ _
  · exact ht

end Casper.Blocks
