/- The source-selected stage output after genuinely different startup histories. -/
import CasperLean.Blocks.FftStageNSyncBramInitArithmeticHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Pure source output equality after the real selected twiddle and butterfly
pipelines. Data and reset histories may differ before their separate cutoffs. -/
theorem fsbInit_bram_output_history (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (q : BusConvertQuant) (o : Ovf)
    (x y xr yr shift : ℕ → ℕ) (rst : ℕ → Bool) (Cdata Creset T t0 t port : ℕ)
    (hx : ∀ u, Cdata ≤ u → u≤T → x u=xr u)
    (hy : ∀ u, Cdata ≤ u → u≤T → y u=yr u)
    (hr : ∀ u, Creset ≤ u → u≤T → rst u=syncImpulse t0 u)
    (hreset : Creset≤t0) (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : t≤T) (hc : fsbFrameStart p t0+fsnSyncLatency p≤t) :
    fsnOutput p q o x y shift rst t port=fsnOutput p q o xr yr shift (syncImpulse t0) t port := by
  let S := fsbFrameStart p t0
  have ha : ∀ u, S ≤ u → u≤T → fsbDataA p x y rst u=fsbDataA p xr yr (syncImpulse t0) u := by
    intro u hu hut
    exact (fsbInit_bram_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).1
  have hb : ∀ u, S ≤ u → u≤T → fsbDataB p x y rst u=fsbDataB p xr yr (syncImpulse t0) u := by
    intro u hu hut
    exact (fsbInit_bram_pair_history p x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
  cases d with
  | pass d =>
    have hc' : S+butterflySyncLatency (fftStageNButterfly p)≤t := by
      simpa [S,fsnSyncLatency,d.stage_one] using hc
    have he := fsbInit_arithmetic_history p q o shift
      (fsbDataA p x y rst) (fsbDataB p x y rst)
      (fsbDataA p xr yr (syncImpulse t0)) (fsbDataB p xr yr (syncImpulse t0)) S T t ha hb ht hc'
    have he' := congrArg (fun z : TV => (⟨{w:=fsbTableOutputWidth p},
      Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p] z.bits port⟩ : TV)) he
    simpa only [fsnOutput,d.stage_one,d.use_bram,ite_true,fsbPassOutput,fsbPassData,fsbInitHistoryArithmetic] using he'
  | two d =>
    let C := S+butterflyStageTwoLatency (fftStageNButterfly p)
    have ha' : ∀ u, C ≤ u → u≤T → fsbTwoOperandA p x y rst u=fsbTwoOperandA p xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsbInit_bram_two_operands_history p word d x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).1
    have hb' : ∀ u, C ≤ u → u≤T → fsbTwoOperandB p x y rst u=fsbTwoOperandB p xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsbInit_bram_two_operands_history p word d x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
    have hc' : C+butterflySyncLatency (fftStageNButterfly p)≤t := by
      simpa [C,S,fsnSyncLatency,d.stage_two,Nat.add_assoc] using hc
    have he := fsbInit_arithmetic_history p q o shift
      (fsbTwoOperandA p x y rst) (fsbTwoOperandB p x y rst)
      (fsbTwoOperandA p xr yr (syncImpulse t0)) (fsbTwoOperandB p xr yr (syncImpulse t0)) C T t ha' hb' ht hc'
    have he' := congrArg (fun z : TV => (⟨{w:=fsbTableOutputWidth p},
      Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p] z.bits port⟩ : TV)) he
    simpa only [fsnOutput,d.stage_two,d.use_bram,show (2:ℕ)≠1 by decide,ite_false,ite_true,
      fsbTwoOutput,fsbTwoData,fsbInitHistoryArithmetic] using he'
  | table d =>
    let C := S+butterflyGeneralTableLatency (fftStageNButterfly p)
    have ha' : ∀ u, C ≤ u → u≤T → fsbTableA p x y rst u=fsbTableA p xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsbInit_bram_table_operands_history p word d q o x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).1
    have hb' : ∀ u, C ≤ u → u≤T → fsbTableB p q o x y rst u=fsbTableB p q o xr yr (syncImpulse t0) u := by
      intro u hu hut
      exact (fsbInit_bram_table_operands_history p word d q o x y xr yr rst Cdata Creset T t0 u hx hy hr hreset hdata hut hu).2
    have h1 : p.FFTStage≠1 := by have := d.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := d.stage_lower; omega
    have hc' : C+butterflySyncLatency (fftStageNButterfly p)≤t := by
      simpa [C,S,fsnSyncLatency,h1,h2,butterflyGeneralTableTotalLatency,Nat.add_assoc] using hc
    have he := fsbInit_arithmetic_history p q o shift
      (fsbTableA p x y rst) (fsbTableB p q o x y rst)
      (fsbTableA p xr yr (syncImpulse t0)) (fsbTableB p q o xr yr (syncImpulse t0)) C T t ha' hb' ht hc'
    have he' := congrArg (fun z : TV => (⟨{w:=fsbTableOutputWidth p},
      Casper.field [fsbTableOutputWidth p,fsbTableOutputWidth p] z.bits port⟩ : TV)) he
    simpa only [fsnOutput,h1,h2,d.use_bram,ite_false,ite_true,
      fsbTableOutput,fsbTableData,fsbInitHistoryArithmetic] using he'

end Casper.Blocks
