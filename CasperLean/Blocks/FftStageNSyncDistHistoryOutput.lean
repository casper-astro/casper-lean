/- Actual output with only first-frame upstream agreement. -/
import CasperLean.Blocks.FftStageNSyncDistHistoryOperands

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- The three synchronous distributed source branches. -/
inductive FftStageNSyncDistHistoryDomain (p : FftStageNP) : Prop where
  | pass : FftStageNSyncDistPassDomain p → FftStageNSyncDistHistoryDomain p
  | two : FftStageNSyncDistTwoDomain p → FftStageNSyncDistHistoryDomain p
  | table : FftStageNSyncDistTableDomain p → FftStageNSyncDistHistoryDomain p

/-- Pure source output equality after the real selected twiddle and butterfly
pipelines. Data and reset histories may differ before their separate cutoffs. -/
theorem fsdInit_output_history (p : FftStageNP)
    (d : FftStageNSyncDistHistoryDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y xr yr shift : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t port : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata≤t0+1)
    (ht : t≤T) (hc : fsdFrameStart p t0+fsnSyncLatency p≤t) :
    fsnOutput p q o x y shift rst t port=fsnOutput p q o xr yr shift (syncImpulse t0) t port := by
  let S := fsdFrameStart p t0
  have ha : ∀ u, S ≤ u → u≤T → fsdDataA p x y rst u=fsdDataA p xr yr (syncImpulse t0) u := by
    intro u hu hut
    exact (fsdInit_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).1
  have hb : ∀ u, S ≤ u → u≤T → fsdDataB p x y rst u=fsdDataB p xr yr (syncImpulse t0) u := by
    intro u hu hut
    exact (fsdInit_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
  cases d with
  | pass d =>
    have hc' : S+butterflySyncLatency (fftStageNButterfly p)≤t := by
      simpa [S,fsnSyncLatency,d.stage_one] using hc
    have he := fsbInit_arithmetic_history p q o shift
      (fsdDataA p x y rst) (fsdDataB p x y rst)
      (fsdDataA p xr yr (syncImpulse t0)) (fsdDataB p xr yr (syncImpulse t0)) S T t ha hb ht hc'
    simp only [fsnOutput,d.stage_one,d.distributed,Bool.false_eq_true,↓reduceIte]
    change (⟨{w:=fsdTableOutputWidth p},Casper.field [fsdTableOutputWidth p,fsdTableOutputWidth p]
      (fsbInitHistoryArithmetic p q o shift (fsdDataA p x y rst) (fsdDataB p x y rst) t).bits port⟩ : TV)=_
    rw [he]
    rfl
  | two d =>
    let C := S+butterflyStageTwoLatency (fftStageNButterfly p)
    have ha' : ∀ u, C ≤ u → u≤T → fsdTwoOperandA p x y rst u=fsdTwoOperandA p xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsdInit_two_operands_history p d x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).1
    have hb' : ∀ u, C ≤ u → u≤T → fsdTwoOperandB p x y rst u=fsdTwoOperandB p xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsdInit_two_operands_history p d x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
    have hc' : C+butterflySyncLatency (fftStageNButterfly p)≤t := by
      simpa [C,S,fsnSyncLatency,d.stage_two,Nat.add_assoc] using hc
    have he := fsbInit_arithmetic_history p q o shift
      (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst)
      (fsdTwoOperandA p xr yr (syncImpulse t0)) (fsdTwoOperandB p xr yr (syncImpulse t0)) C T t ha' hb' ht hc'
    simp only [fsnOutput,d.stage_two,d.distributed,show (2:ℕ)≠1 by decide,Bool.false_eq_true,↓reduceIte]
    change (⟨{w:=fsdTableOutputWidth p},Casper.field [fsdTableOutputWidth p,fsdTableOutputWidth p]
      (fsbInitHistoryArithmetic p q o shift (fsdTwoOperandA p x y rst) (fsdTwoOperandB p x y rst) t).bits port⟩ : TV)=_
    rw [he]
    rfl
  | table d =>
    let C := S+butterflyGeneralTableLatency (fftStageNButterfly p)
    have ha' : ∀ u, C ≤ u → u≤T → fsdTableOperandA p x y rst u=fsdTableOperandA p xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsdInit_table_operands_history p d q o x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).1
    have hb' : ∀ u, C ≤ u → u≤T → fsdTableOperandB p q o x y rst u=fsdTableOperandB p q o xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsdInit_table_operands_history p d q o x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
    have h1 : p.FFTStage≠1 := by have := d.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := d.stage_lower; omega
    have hc' : C+butterflySyncLatency (fftStageNButterfly p)≤t := by
      simpa [C,S,fsnSyncLatency,h1,h2,butterflyGeneralTableTotalLatency,Nat.add_assoc] using hc
    have he := fsbInit_arithmetic_history p q o shift
      (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst)
      (fsdTableOperandA p xr yr (syncImpulse t0)) (fsdTableOperandB p q o xr yr (syncImpulse t0)) C T t ha' hb' ht hc'
    simp only [fsnOutput,h1,h2,d.distributed,Bool.false_eq_true,↓reduceIte]
    change (⟨{w:=fsdTableOutputWidth p},Casper.field [fsdTableOutputWidth p,fsdTableOutputWidth p]
      (fsbInitHistoryArithmetic p q o shift (fsdTableOperandA p x y rst) (fsdTableOperandB p q o x y rst) t).bits port⟩ : TV)=_
    rw [he]
    rfl

end Casper.Blocks
