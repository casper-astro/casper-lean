/- Physical BRAM-stage pairs after a late isolated marker with arbitrary prior history. -/
import CasperLean.Blocks.FftStageNSyncBramInitDataHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual initialized butterfly inputs match the reference A/A pair even
when prior data and resets differed. The two separate history cutoffs and the
memory warmup bound are explicit. -/
theorem fsbInitFrame_history_A (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t0 : ℕ) (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool)
    (hinx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hiny : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hinr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (Cdata Creset : ℕ)
    (hx : ∀ s, Cdata ≤ s → s≤T → x s=xr s) (hy : ∀ s, Cdata ≤ s → s≤T → y s=yr s)
    (hr : ∀ s, Creset ≤ s → s≤T → rst s=syncImpulse t0 s) (hreset : Creset≤t0)
    (hdata : Cdata+fftStageNDepth p≤t0+1)
    (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsbFrameStart p t0+2*fftStageNDepth p*b+j≤T)
    (hc : fsbInitCutoff p≤fsbFrameStart p t0+2*fftStageNDepth p*b+j) :
    let t := fsbFrameStart p t0+2*fftStageNDepth p*b+j
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},xr (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},xr (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)⟩ := by
  have hp : rst t0=true := by
    rw [hr t0 hreset (by unfold fsbFrameStart at ht; omega)]
    simp [syncImpulse]
  have hv := fsbFrame_pair_A p t0 b j hj xr yr
  have hs := fsbInitButterflyInputs_history p word d init ins T x y xr yr rst (syncImpulse t0)
    Cdata Creset t0 _ hinx hiny hinr hx hy hr hp hreset hdata ht (by omega) hc
  simpa [hv.1,hv.2] using hs

/-- The following B/B half-window has the exact source masking and remains
independent of arbitrary earlier data and reset history. -/
theorem fsbInitFrame_history_B (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t0 : ℕ) (x y xr yr : ℕ → ℕ) (rst : ℕ → Bool)
    (hinx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hiny : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hinr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (Cdata Creset : ℕ)
    (hx : ∀ s, Cdata ≤ s → s≤T → x s=xr s) (hy : ∀ s, Cdata ≤ s → s≤T → y s=yr s)
    (hr : ∀ s, Creset ≤ s → s≤T → rst s=syncImpulse t0 s) (hreset : Creset≤t0)
    (hdata : Cdata+fftStageNDepth p≤t0+1)
    (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j≤T)
    (hc : fsbInitCutoff p≤fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j) :
    let t := fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},yr (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},yr (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)%2^(fsdPackedWidth p)⟩ := by
  have hp : rst t0=true := by
    rw [hr t0 hreset (by unfold fsbFrameStart at ht; omega)]
    simp [syncImpulse]
  have hv := fsbFrame_pair_B p t0 b j hj xr yr
  have hs := fsbInitButterflyInputs_history p word d init ins T x y xr yr rst (syncImpulse t0)
    Cdata Creset t0 _ hinx hiny hinr hx hy hr hp hreset hdata ht (by omega) hc
  simpa [hv.1,hv.2] using hs

end Casper.Blocks
