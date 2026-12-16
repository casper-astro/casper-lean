/- Width and binary-point compatibility of the source-selected biplex stages. -/
import CasperLean.Blocks.BiplexCoreSourceProofs
import CasperLean.Blocks.FftStageNSyncDistTableValues
import CasperLean.Blocks.FftStageNSyncBramTableUnified

namespace Casper.Blocks
open Casper.HW

/-- The source's growth cap gives exactly the next stage's input width. -/
theorem biplexCore_stage_width_succ (p : BiplexCoreP) (k : ℕ) (hk : 1≤k) :
    biplexCoreStageWidth p (k+1) =
      biplexCoreStageWidth p k + if biplexCoreStageGrowth p k then 1 else 0 := by
  cases hg : p.bitgrowth
  · simp [biplexCoreStageWidth,biplexCoreStageGrowth,hg]
  · by_cases hc : min p.maxBits (p.inputBitWidth+k-1)+1≤p.maxBits
    all_goals (simp [biplexCoreStageWidth,biplexCoreStageGrowth,hg,hc]; omega)

/-- Source stage widths never decrease after the first stage. -/
theorem biplexCore_stage_width_mono (p : BiplexCoreP) (j k : ℕ) (hjk : j≤k) :
    biplexCoreStageWidth p j ≤ biplexCoreStageWidth p k := by
  cases hg : p.bitgrowth
  · simp [biplexCoreStageWidth,hg]
  · simp only [biplexCoreStageWidth,hg,↓reduceIte]
    omega

/-- Positive input and growth cap ensure every active stage has positive width. -/
theorem biplexCore_stage_width_pos (p : BiplexCoreP) (k : ℕ) (hk : 1≤k)
    (hw : 0<p.inputBitWidth) (hc : p.bitgrowth=true → 0<p.maxBits) :
    0<biplexCoreStageWidth p k := by
  cases hg : p.bitgrowth <;> simp [biplexCoreStageWidth,hg]
  · exact hw
  · exact ⟨hc hg,by omega⟩

/-- The first source stage may already clip the requested input width to maxBits. -/
theorem biplexCore_stage_width_one (p : BiplexCoreP) :
    biplexCoreStageWidth p 1 =
      if p.bitgrowth then min p.maxBits p.inputBitWidth else p.inputBitWidth := by
  simp [biplexCoreStageWidth]

/-- With a sufficiently large cap, physical input width equals the first stage width. -/
theorem biplexCore_stage_width_one_of_cap (p : BiplexCoreP)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits) :
    biplexCoreStageWidth p 1=p.inputBitWidth := by
  rw [biplexCore_stage_width_one]
  cases hg : p.bitgrowth
  · rfl
  · simp [hc hg]

/-- A normalized nonnegative parent binary point is not reinterpreted as a sentinel. -/
theorem biplexCore_stage_binpt (p : BiplexCoreP) (k : ℕ)
    (hb : 0≤biplexCoreBinPt p) :
    fftStageNBinPt (biplexCoreStageParams p k)=biplexCoreBinPt p := by
  have hn : biplexCoreBinPt p≠-1 := by omega
  simp [fftStageNBinPt,biplexCoreStageParams,hn]

/-- Checking the first stage binary point suffices for every later stage. -/
theorem biplexCore_stage_binpt_le (p : BiplexCoreP) (k : ℕ) (hk : 1≤k)
    (hb : 0≤biplexCoreBinPt p)
    (hw : biplexCoreBinPt p≤biplexCoreStageWidth p 1) :
    fftStageNBinPt (biplexCoreStageParams p k)≤(biplexCoreStageParams p k).inputBitWidth := by
  rw [biplexCore_stage_binpt p k hb]
  have hm := biplexCore_stage_width_mono p 1 k hk
  change biplexCoreBinPt p≤(biplexCoreStageWidth p k : ℤ)
  omega

/-- Both distributed data output ports have the precise width of the next stage. -/
theorem biplexCore_dist_output_width (p : BiplexCoreP) (k : ℕ) (hk : 1≤k) :
    fsdTableOutputWidth (biplexCoreStageParams p k)=
      fsdPackedWidth (biplexCoreStageParams p (k+1)) := by
  change 2*p.nInputs*(biplexCoreStageWidth p k+if biplexCoreStageGrowth p k then 1 else 0)=
    2*p.nInputs*biplexCoreStageWidth p (k+1)
  rw [biplexCore_stage_width_succ p k hk]

/-- The BRAM branch uses the same physical data format across stage boundaries. -/
theorem biplexCore_bram_output_width (p : BiplexCoreP) (k : ℕ) (hk : 1≤k) :
    fsbTableOutputWidth (biplexCoreStageParams p k)=
      fsdPackedWidth (biplexCoreStageParams p (k+1)) :=
  biplexCore_dist_output_width p k hk

/-- The incoming overflow bus is unchanged in width throughout the source chain. -/
theorem biplexCore_stage_flag_width (p : BiplexCoreP) (j k : ℕ) :
    (biplexCoreStageParams p j).nInputs=(biplexCoreStageParams p k).nInputs := rfl

end Casper.Blocks
