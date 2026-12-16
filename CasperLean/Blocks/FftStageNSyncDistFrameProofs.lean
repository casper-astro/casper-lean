/- Finite-prefix linkage of indexed commutation to the real child input streams. -/
import CasperLean.Blocks.FftStageNSyncDistFrameData

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Every post-reset output offset belongs to one of the two pairing
windows described below. This decomposition does not assume a power-of-two
approximation to the source fanout latency. -/
theorem fsdFrame_offset_cases (p : FftStageNP) (k : ℕ) :
    ∃ b j, j<fftStageNDepth p ∧
      (k=2*fftStageNDepth p*b+j ∨ k=2*fftStageNDepth p*b+fftStageNDepth p+j) := by
  let D := fftStageNDepth p
  change ∃ b j, j<D ∧ (k=2*D*b+j ∨ k=2*D*b+D+j)
  have hd : 0<D := pow_pos (by omega) _
  have hm := Nat.mod_lt k (show 0<2*D by omega)
  have he := Nat.mod_add_div k (2*D)
  by_cases h : k%(2*D)<D
  · exact ⟨k/(2*D),k%(2*D),h,Or.inl (by omega)⟩
  · exact ⟨k/(2*D),k%(2*D)-D,by omega,Or.inr (by omega)⟩

/-- The isolated source sync marks the cycle immediately preceding the complete
post-reset pairing windows. It is not identified with their first sample. -/
theorem fsdFrame_sync_before_start (p : FftStageNP) (t0 : ℕ) :
    fsdSync p (syncImpulse t0) (fsdFrameStart p t0-1)=true := by
  rw [fsdSync_impulse]
  simp [fsdFrameStart]

/-- There is no second sync pulse inside the following indexed data windows. -/
theorem fsdFrame_sync_after_start (p : FftStageNP) (t0 k : ℕ) :
    fsdSync p (syncImpulse t0) (fsdFrameStart p t0+k)=false := by
  rw [fsdSync_impulse]
  simp [fsdFrameStart,show t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+
    fftStageNDepth p+1+k≠t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+fftStageNDepth p by omega]

section Actual
variable (p : FftStageNP) (ha : p.async=false) (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth)
  (ins : Array FSDStream) (T t0 : ℕ) (x y : ℕ → ℕ)
  (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
  (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
  (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
include ha hn hw hx hy hr

/-- The actual first pairing window. The current and earlier controls/data
remain present; no unproved ideal commutator replaces either delay child. -/
theorem fsdFrame_inputs_A (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsdFrameStart p t0+2*fftStageNDepth p*b+j≤T) :
    ((fsdButterflyInputs p ins T)[0]?.bind (·[fsdFrameStart p t0+2*fftStageNDepth p*b+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},x (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsdButterflyInputs p ins T)[1]?.bind (·[fsdFrameStart p t0+2*fftStageNDepth p*b+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},x (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)⟩ := by
  have h := fsdFrame_pair_A p t0 b j hj x y
  constructor
  · simpa [fsdButterflyInputs,h.1] using
      fsdDelay1_value p ha hn hw ins T x y (syncImpulse t0) hx hy hr _ ht
  · simpa [fsdButterflyInputs,h.2] using
      fsdDmux0_value p ha hn hw ins T x y (syncImpulse t0) hx hy hr _ ht

/-- The actual second pairing window, retaining both packed-word masks. -/
theorem fsdFrame_inputs_B (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j≤T) :
    ((fsdButterflyInputs p ins T)[0]?.bind
      (·[fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},y (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsdButterflyInputs p ins T)[1]?.bind
      (·[fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},y (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)%2^(fsdPackedWidth p)⟩ := by
  have h := fsdFrame_pair_B p t0 b j hj x y
  constructor
  · simpa [fsdButterflyInputs,h.1] using
      fsdDelay1_value p ha hn hw ins T x y (syncImpulse t0) hx hy hr _ ht
  · simpa [fsdButterflyInputs,h.2] using
      fsdDmux0_value p ha hn hw ins T x y (syncImpulse t0) hx hy hr _ ht

end Actual

/-- Exact physical butterfly sync sample, from the real cyclic child runner. -/
theorem fsdFrame_inputs_sync (p : FftStageNP) (ins : Array FSDStream) (T t0 t : ℕ)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s))) (ht : t≤T) :
    ((fsdButterflyInputs p ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (decide (t+1=fsdFrameStart p t0))) := by
  rw [fsdButterflyInputs_sync p ins T (syncImpulse t0) hr t ht,fsdSync_impulse]
  have he : (t=t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+fftStageNDepth p) ↔
      (t+1=fsdFrameStart p t0) := by unfold fsdFrameStart; omega
  simp only [he]

end Casper.Blocks
