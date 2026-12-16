/- Execute the original biplex parent with explicitly resolved stage drawings. -/
import CasperLean.Blocks.BiplexCoreInitSourceGenerator
import CasperLean.Blocks.BiplexCoreRunProofs
import CasperLean.Blocks.FftBiplexCoreSourceRun

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem resolved_mapM {α β : Type} (xs : List α)
    (f : α → Except String β) (g : α → β)
    (h : ∀ x∈xs, f x=.ok (g x)) : xs.mapM f=.ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,List.map_cons,h x (by simp)]
    rw [ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- The source's ordered fallible stage initialization returns the same bound
parent drawing for any successfully resolved stage graphs. No stage behavior
is assumed, and the original source guards and cleanup are retained. -/
theorem biplexCoreStageSource_generate (p : BiplexCoreP)
    (stage : ℕ → Except String (Netlist FSN)) (children : ℕ → Netlist FSN)
    (hn : 0<p.nInputs) (hf : 2≤p.FFTSize)
    (hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize)=false)
    (hmult : (List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1)≤2)=true)
    (hbram : biplexCoreBramTextValid p=true)
    (hchild : ∀ k, 1≤k → k≤p.FFTSize → stage k=.ok (children k)) :
    biplexCoreStageSource p stage=
      .ok (biplexCoreRaw p (biplexCoreBoundStages p children)) := by
  have hmap := resolved_mapM (List.range p.FFTSize)
    (fun j => do
      let child ← stage (j+1)
      pure (BiplexNode.stage (j+1),Prim.lib "casper_library_ffts/fft_stage_n"
        (biplexCoreStageMask p (j+1)) (if p.async then 6 else 5) (if p.async then 5 else 4)
        (fun ins T => child.run ins T)))
    (fun j => (BiplexNode.stage (j+1),Prim.lib "casper_library_ffts/fft_stage_n"
      (biplexCoreStageMask p (j+1)) (if p.async then 6 else 5) (if p.async then 5 else 4)
      (fun ins T => (children (j+1)).run ins T))) (by
        intro j hj
        have hj' := List.mem_range.mp hj
        simp only [hchild (j+1) (by omega) (by omega),bind,Except.bind,pure,Except.pure])
  have he : ¬(p.FFTSize=0 ∨ p.nInputs=0) := by omega
  have hf' : ¬p.FFTSize<2 := by omega
  unfold biplexCoreStageSource
  simp only [he,↓reduceIte,hf',hshift,hmult,hbram,Bool.not_true,Bool.false_eq_true]
  rw [hmap]
  change (Except.ok (biplexCoreRaw p (biplexCoreBoundStages p children)).clean :
    Except String (Netlist BiplexNode)) = _
  rw [biplexCore_bound_clean]

/-- Actual source parent execution composes the resolved stage runners in
source order and collects sync, both data polarizations and overflow. This
holds even for absent samples, changing types and startup cycles. -/
theorem biplexCoreStageSource_sem (p : BiplexCoreP)
    (stage : ℕ → Except String (Netlist FSN)) (children : ℕ → Netlist FSN)
    (hn : 0<p.nInputs) (hf : 2≤p.FFTSize) (ha : p.async=false)
    (hshift : (p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize)=false)
    (hmult : (List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1)≤2)=true)
    (hbram : biplexCoreBramTextValid p=true)
    (hchild : ∀ k, 1≤k → k≤p.FFTSize → stage k=.ok (children k))
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) :
    Netlist.sem fuel (biplexCoreStageSource p stage) ins T=
      #[bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 3,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 0,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 1,
        bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 2] := by
  rw [biplexCoreStageSource_generate p stage children hn hf hshift hmult hbram hchild]
  exact biplexCore_bound_run p children ha (by omega) ins T

/-- Successful resolved stages suffice for the enclosing original wrapper's
run domain. Its unscrambler remains the source-generated child. -/
theorem fftBiplexStageSource_runDomain (p : FftBiplexP) (d : FftBiplexRunDomain p)
    (stage : ℕ → Except String (Netlist FSN)) (children : ℕ → Netlist FSN)
    (hc : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hchild : ∀ k, 1≤k → k≤p.FFTSize → stage k=.ok (children k)) :
    FftBiplexCoreSourceRunDomain p (biplexCoreStageSource (fftBiplexCoreParams p) stage) := by
  refine ⟨d.fft_pos,d.inputs_pos,d.streams_pos,d.names_unique,?_,d.unscr_ok⟩
  refine ⟨_,biplexCoreStageSource_generate _ stage children hc.inputs_pos hc.fft_min ?_ ?_ hc.bram_text hchild⟩
  · cases hh : (fftBiplexCoreParams p).hardcodeShifts
    · simp
    · have hs := hc.shift_schedule hh
      simp [show ¬(fftBiplexCoreParams p).shiftSchedule.length < (fftBiplexCoreParams p).FFTSize by omega]
  · simp only [List.all_eq_true,decide_eq_true_eq]
    intro j hj
    exact hc.multiplier_codes j (List.mem_range.mp hj)

end Casper.Blocks
