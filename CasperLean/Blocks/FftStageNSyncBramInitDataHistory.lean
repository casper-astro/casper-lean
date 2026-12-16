/- Actual BRAM commutator comparison with different earlier data/reset histories. -/
import CasperLean.Blocks.FftStageNSyncBramInitControlRom

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- After the common reset has reached both selectors and both data histories
have traversed the real RAM delays, the two pure source commutators agree.
Old reset and data samples before their respective cutoffs are unrestricted. -/
theorem fsbInit_bram_data_history (p : FftStageNP)
    (x₁ y₁ x₂ y₂ : ℕ → ℕ) (r₁ r₂ : ℕ → Bool) (Cdata Creset T t0 t : ℕ)
    (hx : ∀ s, Cdata ≤ s → s≤T → x₁ s=x₂ s)
    (hy : ∀ s, Cdata ≤ s → s≤T → y₁ s=y₂ s)
    (hr : ∀ s, Creset ≤ s → s≤T → r₁ s=r₂ s)
    (hp : r₁ t0=true) (hreset : Creset≤t0)
    (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : t≤T) (hf : fsbFrameStart p t0≤t) :
    fsbDataA p x₁ y₁ r₁ t=fsbDataA p x₂ y₂ r₂ t ∧
    fsbDataB p x₁ y₁ r₁ t=fsbDataB p x₂ y₂ r₂ t := by
  let K := fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency+fftStageNDepth p
  let Kb := fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency
  let sa := t-K
  let sb := t-Kb
  have hsa : t0+fftStageNFanLatency p+p.bramLatency+1≤ sa := by
    dsimp [sa,K,fsbFrameStart] at *; omega
  have hsb : t0+fftStageNFanLatency p+p.bramLatency+1≤ sb := by
    dsimp [sb,Kb,fsbFrameStart] at *; omega
  have hsaT : sa ≤ T := by dsimp [sa]; omega
  have hsbT : sb ≤ T := by dsimp [sb]; omega
  have hselA := fsbInit_bram_select_after_reset p r₁ r₂ Creset T t0 sa hr hp hreset hsaT hsa
  have hselB := fsbInit_bram_select_after_reset p r₁ r₂ Creset T t0 sb hr hp hreset hsbT hsb
  have hy' : ∀ s, Cdata ≤ s → s≤T →
      y₁ s%2^(fsdPackedWidth p)=y₂ s%2^(fsdPackedWidth p) := by
    intro s hs hst; rw [hy s hs hst]
  have hfa : fsbFront p x₁ sa=fsbFront p x₂ sa := by
    exact fsbInit_delayed_suffix (fftStageNFanLatency p+p.bramLatency) Cdata T sa 0 x₁ x₂ hx hsaT (by omega)
  have hra : fsbRamDelay p y₁ sa=fsbRamDelay p y₂ sa := by
    exact fsbInit_delayed_suffix (fftStageNDepth p+fftStageNFanLatency p+p.bramLatency)
      Cdata T sa 0 (fun s => y₁ s%2^(fsdPackedWidth p)) (fun s => y₂ s%2^(fsdPackedWidth p))
      hy' hsaT (by omega)
  have hfb : fsbFront p x₁ sb=fsbFront p x₂ sb := by
    exact fsbInit_delayed_suffix (fftStageNFanLatency p+p.bramLatency) Cdata T sb 0 x₁ x₂ hx hsbT (by omega)
  have hrb : fsbRamDelay p y₁ sb=fsbRamDelay p y₂ sb := by
    exact fsbInit_delayed_suffix (fftStageNDepth p+fftStageNFanLatency p+p.bramLatency)
      Cdata T sb 0 (fun s => y₁ s%2^(fsdPackedWidth p)) (fun s => y₂ s%2^(fsdPackedWidth p))
      hy' hsbT (by dsimp [sb,Kb,fsbFrameStart] at *; omega)
  constructor
  · rw [show t=sa+fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency+fftStageNDepth p by
      dsimp [sa,K,fsbFrameStart] at *; omega,fsbDataA_retime,fsbDataA_retime]
    simp [hselA,hfa,hra]
  · rw [show t=sb+fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency by
      dsimp [sb,Kb,fsbFrameStart] at *; omega,fsbDataB_retime,fsbDataB_retime]
    simp [hselB,hfb,hrb]

/-- After the late marker, the alternate actual butterfly input ports match
those of a reference run with possibly different earlier data/reset history. -/
theorem fsbInitButterflyInputs_history (p : FftStageNP) (word : ℕ)
    (h : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x₁ y₁ x₂ y₂ : ℕ → ℕ) (r₁ r₂ : ℕ → Bool)
    (Cdata Creset t0 t : ℕ)
    (hinx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x₁ s⟩)
    (hiny : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y₁ s⟩)
    (hinr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (r₁ s)))
    (hx : ∀ s, Cdata ≤ s → s≤T → x₁ s=x₂ s)
    (hy : ∀ s, Cdata ≤ s → s≤T → y₁ s=y₂ s)
    (hr : ∀ s, Creset ≤ s → s≤T → r₁ s=r₂ s)
    (hp : r₁ t0=true) (hreset : Creset≤t0)
    (hdata : Cdata+fftStageNDepth p≤t0+1)
    (ht : t≤T) (hf : fsbFrameStart p t0≤t) (hc : fsbInitCutoff p≤t) :
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataA p x₂ y₂ r₂ t⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataB p x₂ y₂ r₂ t⟩ := by
  have hs := fsbInitButterflyInputs_after p word h init ins T x₁ y₁ r₁ hinx hiny hinr t ht hc
  have he := fsbInit_bram_data_history p x₁ y₁ x₂ y₂ r₁ r₂ Cdata Creset T t0 t
    hx hy hr hp hreset hdata ht hf
  simpa [he.1,he.2] using hs

end Casper.Blocks
