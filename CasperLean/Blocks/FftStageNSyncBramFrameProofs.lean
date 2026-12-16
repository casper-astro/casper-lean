/- Finite-prefix linkage of indexed BRAM commutation to the actual butterfly inputs. -/
import CasperLean.Blocks.FftStageNSyncBramFrameData
import CasperLean.Blocks.FftStageNSyncDistFrameProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Every nonnegative offset belongs to one of the two complete pairing windows. -/
theorem fsbFrame_offset_cases (p : FftStageNP) (k : ℕ) :
    ∃ b j, j<fftStageNDepth p ∧
      (k=2*fftStageNDepth p*b+j ∨ k=2*fftStageNDepth p*b+fftStageNDepth p+j) :=
  fsdFrame_offset_cases p k

/-- The source sync pulse marks the cycle immediately before the first pair. -/
theorem fsbFrame_sync_before_start (p : FftStageNP) (t0 : ℕ) :
    fsbSync p (syncImpulse t0) (fsbFrameStart p t0-1)=true := by
  rw [fsbSync_impulse]
  simp [fsbFrameStart]

/-- A single source pulse emits no second marker inside the subsequent windows. -/
theorem fsbFrame_sync_after_start (p : FftStageNP) (t0 k : ℕ) :
    fsbSync p (syncImpulse t0) (fsbFrameStart p t0+k)=false := by
  rw [fsbSync_impulse]
  simp [fsbFrameStart,show t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+
    2*p.bramLatency+fftStageNDepth p+1+k≠t0+fftStageNMuxLatency p+
      2*fftStageNFanLatency p+2*p.bramLatency+fftStageNDepth p by omega]

section Actual
variable (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
  (ins : Array FSBStream) (T t0 : ℕ) (x y : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
  (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
  (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
include h hx hy hr

/-- Actual first pairing window, using the original two RAM children and mux.
A is masked by the second RAM; B is the unrestricted physical A bypass. -/
theorem fsbFrame_inputs_A (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsbFrameStart p t0+2*fftStageNDepth p*b+j≤T) :
    ((fsbButterflyInputs p ins T)[0]?.bind (·[fsbFrameStart p t0+2*fftStageNDepth p*b+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},x (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsbButterflyInputs p ins T)[1]?.bind (·[fsbFrameStart p t0+2*fftStageNDepth p*b+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},x (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)⟩ := by
  have hv := fsbFrame_pair_A p t0 b j hj x y
  constructor
  · simpa [fsbButterflyInputs,hv.1] using
      fsbDelay1_value p word h ins T x y (syncImpulse t0) hx hy hr _ ht
  · simpa [fsbButterflyInputs,hv.2] using
      fsbDmux0_value p word h ins T x y (syncImpulse t0) hx hy hr _ ht

/-- Actual second pairing window; both physical B samples traverse a RAM mask. -/
theorem fsbFrame_inputs_B (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j≤T) :
    ((fsbButterflyInputs p ins T)[0]?.bind
      (·[fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},y (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsbButterflyInputs p ins T)[1]?.bind
      (·[fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},y (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)%2^(fsdPackedWidth p)⟩ := by
  have hv := fsbFrame_pair_B p t0 b j hj x y
  constructor
  · simpa [fsbButterflyInputs,hv.1] using
      fsbDelay1_value p word h ins T x y (syncImpulse t0) hx hy hr _ ht
  · simpa [fsbButterflyInputs,hv.2] using
      fsbDmux0_value p word h ins T x y (syncImpulse t0) hx hy hr _ ht

end Actual

/-- Actual physical butterfly sync from the cyclic child, with the leading marker. -/
theorem fsbFrame_inputs_sync (p : FftStageNP) (ins : Array FSBStream) (T t0 t : ℕ)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s))) (ht : t≤T) :
    ((fsbButterflyInputs p ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (decide (t+1=fsbFrameStart p t0))) := by
  rw [fsbButterflyInputs_sync p ins T (syncImpulse t0) hr t ht,fsbSync_impulse]
  have he : (t=t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency+fftStageNDepth p) ↔
      (t+1=fsbFrameStart p t0) := by unfold fsbFrameStart; omega
  simp only [he]

end Casper.Blocks
