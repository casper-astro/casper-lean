import CasperLean.Blocks.BiplexCore

namespace Casper.Blocks
open Casper.HW

/-- The source's singleton multiplier code is copied to every stage. -/
theorem biplexCore_mult_singleton (p : BiplexCoreP) (code : ℕ)
    (h : p.multSpec = [code]) (stage : ℕ) :
    biplexCoreMultCode p stage = code := by
  simp [biplexCoreMultCode, h]

/-- With a non-singleton short list, the source helper fills missing stages with HDL code 2. -/
theorem biplexCore_mult_missing (p : BiplexCoreP) (stage : ℕ)
    (hm : p.multSpec.length ≠ 1) (h : p.multSpec.length < stage) :
    biplexCoreMultCode p stage = 2 := by
  have hs : p.multSpec.length ≤ stage-1 := by omega
  simp [biplexCoreMultCode, hm, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none hs]

theorem biplexCore_mult_zero :
    biplexCoreUseHdl 0 = false ∧ biplexCoreUseEmbedded 0 = false := by
  decide

theorem biplexCore_mult_one :
    biplexCoreUseHdl 1 = false ∧ biplexCoreUseEmbedded 1 = true := by
  decide

theorem biplexCore_mult_two :
    biplexCoreUseHdl 2 = true ∧ biplexCoreUseEmbedded 2 = false := by
  decide

/-- Ordinary default `num2str(2)` is one character with code point 50. -/
theorem biplexCore_char_default (depth : ℕ) :
    biplexCoreCharDepthGt depth "2" = decide (50 < depth) := by
  simp [biplexCoreCharDepthGt]

theorem biplexCore_bram_default (p : BiplexCoreP) (stage : ℕ)
    (h : p.bramLatencyText = "2") :
    biplexCoreStageBram p stage =
      (decide (p.FFTSize-stage > p.delaysBitLimit) &&
        decide (50 < 2^(p.FFTSize-stage))) := by
  simp only [biplexCoreStageBram, h, biplexCore_char_default]

theorem biplexCore_bram_text_default_valid (p : BiplexCoreP)
    (h : p.bramLatencyText = "2") :
    biplexCoreBramTextValid p = true := by
  simp [biplexCoreBramTextValid,h]

/-- A reached nonscalar RHS is outside the source's `&&` domain. -/
theorem biplexCore_bram_text_error (p : BiplexCoreP)
    (hn : 0 < p.nInputs) (hf : 2 ≤ p.FFTSize)
    (hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize) = false)
    (hmult : (List.range p.FFTSize).all
      (fun j => biplexCoreMultCode p (j+1) ≤ 2) = true)
    (hbram : biplexCoreBramTextValid p = false) :
    biplexCore p = .error "model domain: non-scalar BRAM latency character comparison" := by
  have he : ¬(p.FFTSize=0 ∨ p.nInputs=0) := by omega
  have hf' : ¬p.FFTSize<2 := by omega
  simp [biplexCore,he,hf',hshift,hmult,hbram,bind,Except.bind]
  rfl

theorem biplexCore_bp_minus_one (p : BiplexCoreP) (h : p.binPtIn = -1) :
    biplexCoreBinPt p = (p.inputBitWidth : ℤ)-1 := by
  simp [biplexCoreBinPt, h]

theorem biplexCore_stage_width_fixed (p : BiplexCoreP) (stage : ℕ)
    (h : p.bitgrowth = false) :
    biplexCoreStageWidth p stage = p.inputBitWidth ∧
    biplexCoreStageGrowth p stage = false := by
  simp [biplexCoreStageWidth,biplexCoreStageGrowth,h]

theorem biplexCore_stage_params_mask (p : BiplexCoreP) (stage : ℕ) :
    (biplexCoreStageParams p stage).inputBitWidth = biplexCoreStageWidth p stage ∧
    (biplexCoreStageParams p stage).binPtIn = biplexCoreBinPt p ∧
    (biplexCoreStageParams p stage).bitgrowth = biplexCoreStageGrowth p stage ∧
    (biplexCoreStageParams p stage).delaysBram = biplexCoreStageBram p stage ∧
    (biplexCoreStageParams p stage).useHdl =
      biplexCoreUseHdl (biplexCoreMultCode p stage) ∧
    (biplexCoreStageParams p stage).useEmbedded =
      biplexCoreUseEmbedded (biplexCoreMultCode p stage) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The source's empty branch precedes every stage and multiplier-domain check. -/
theorem biplexCore_empty (p : BiplexCoreP) (h : p.FFTSize=0 ∨ p.nInputs=0) :
    biplexCore p = .ok (Netlist.mk [] [] biplexCoreName) := by
  simp [biplexCore, h, pure, Except.pure]

/-- The exact ordered stage list after binding each generated `fftStageN` child. -/
def biplexCoreBoundStages (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) : List (BiplexNode × Prim) :=
  (List.range p.FFTSize).map fun j =>
    (.stage (j+1), .lib "casper_library_ffts/fft_stage_n"
      (biplexCoreStageMask p (j+1))
      (if p.async then 6 else 5) (if p.async then 5 else 4)
      (fun ins T => (children (j+1)).run ins T))

private theorem biplexCore_except_mapM {α β : Type} (xs : List α)
    (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,List.map_cons,h x (by simp)]
    rw [ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- Generator success exposes the original graph and each actual generated child runner.
The hypotheses state exactly where this model can bind the source stages. -/
theorem biplexCore_generate (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (hn : 0 < p.nInputs) (hf : 2 ≤ p.FFTSize)
    (hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize) = false)
    (hmult : (List.range p.FFTSize).all
      (fun j => biplexCoreMultCode p (j+1) ≤ 2) = true)
    (hbram : biplexCoreBramTextValid p = true)
    (hchild : ∀ j, j < p.FFTSize →
      fftStageN (biplexCoreStageParams p (j+1)) = .ok (children (j+1))) :
    biplexCore p = .ok (biplexCoreRaw p (biplexCoreBoundStages p children)).clean := by
  have hmap := biplexCore_except_mapM (List.range p.FFTSize)
    (fun j => do
      let k := j+1
      let child ← fftStageN (biplexCoreStageParams p k)
      let prim := Prim.lib "casper_library_ffts/fft_stage_n" (biplexCoreStageMask p k)
        (if p.async then 6 else 5) (if p.async then 5 else 4)
        (fun ins T => child.run ins T)
      pure (BiplexNode.stage k, prim))
    (fun j => (BiplexNode.stage (j+1), Prim.lib "casper_library_ffts/fft_stage_n"
      (biplexCoreStageMask p (j+1))
      (if p.async then 6 else 5) (if p.async then 5 else 4)
      (fun ins T => (children (j+1)).run ins T))) (by
        intro j hj
        have hj' : j < p.FFTSize := List.mem_range.mp hj
        simp [hchild j hj'])
  have he : ¬(p.FFTSize=0 ∨ p.nInputs=0) := by omega
  have hf' : ¬ p.FFTSize < 2 := by omega
  simp only [biplexCore, he, ↓reduceIte, hf', hshift, hmult, hbram,
    Bool.not_true, hmap]
  rfl

end Casper.Blocks
