/- Typed finite prefixes propagate through every actual generated biplex stage. -/
import CasperLean.Blocks.BiplexCoreSyncTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Only stages that actually select dynamic shifting require a shift width and
the original Float-derived replication-tree domain. -/
structure BiplexCoreSyncShiftDomain (p : BiplexCoreP) (ty : Ty) : Prop where
  width : ∀ k, 1≤k → k≤p.FFTSize → biplexCoreStageGrowth p k=false →
    p.hardcodeShifts=false → k≤ty.w
  tree : ∀ k, 1≤k → k≤p.FFTSize → biplexCoreStageGrowth p k=false →
    p.hardcodeShifts=false →
    (butterflyDynamicReplicate (fftStageNButterfly (biplexCoreStageParams p k))).TreeValid

/-- The parent's physical input order is sync, shift, pol1, pol2. Initial raw
data needs no fitted bound; the first actual butterfly produces fitted words. -/
structure BiplexCoreSyncInputPrefix (p : BiplexCoreP) (ins : Array (Array (Option TV)))
    (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool) : Prop where
  aPresent : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=
    some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p 1)},x s⟩
  bPresent : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=
    some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p 1)},y s⟩
  resetPresent : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some (syncTV (rst s))
  shiftPresent : ∀ k, 1≤k → k≤p.FFTSize → biplexCoreStageGrowth p k=false →
    p.hardcodeShifts=false → ∀ s≤T,
    (ins[1]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩

/-- The shared physical shift input is carried unchanged to every stage. -/
theorem biplexCore_sync_inputs_shift (p : BiplexCoreP) (ins : Array (Array (Option TV)))
    (T k t : ℕ) (ht : t≤T) :
    ((biplexCoreSyncInputs p ins T k)[4]?.bind (·[t]?)).getD none=
      (ins[1]?.bind (·[t]?)).getD none := by
  cases k
  · simpa [biplexCoreSyncInputs,biplexCoreSyncInitialInputs] using fsdInput_sample ins T 1 t ht
  · rw [biplexCoreSyncInputs,fsnCascade_shift,fsdInput_sample ins T 1 t ht]

/-- Base data and sync prefix at the actual first-stage physical inputs. -/
theorem biplexCore_sync_initial_prefix (p : BiplexCoreP) (ins : Array (Array (Option TV)))
    (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst) :
    FftStageNSyncPrefix (biplexCoreStageParams p 1) (biplexCoreSyncInputs p ins T 0) T x y rst where
  aPresent := by
    intro t ht
    simpa [biplexCoreSyncInputs,biplexCoreSyncInitialInputs,fsdInput_sample ins T 2 t ht] using H.aPresent t ht
  bPresent := by
    intro t ht
    simpa [biplexCoreSyncInputs,biplexCoreSyncInitialInputs,fsdInput_sample ins T 3 t ht] using H.bPresent t ht
  resetPresent := by
    intro t ht
    simpa [biplexCoreSyncInputs,biplexCoreSyncInitialInputs,fsdInput_sample ins T 0 t ht] using H.resetPresent t ht
  aFit := by intro h; change 3≤1 at h; omega

/-- The parent's actual constant starts the overflow chain at zero. -/
theorem biplexCore_sync_initial_flags (p : BiplexCoreP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t≤T) :
    ((biplexCoreSyncInputs p ins T 0)[2]?.bind (·[t]?)).getD none=some ⟨{w:=p.nInputs},0⟩ := by
  simp [biplexCoreSyncInputs,biplexCoreSyncInitialInputs,biplexCoreSyncZero,show t<T+1 by omega]

/-- Every actual child output supplies the following child's complete data,
Boolean reset and overflow prefix. No intermediate value or fit is assumed. -/
theorem biplexCore_sync_inputs_prefix (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array (Array (Option TV))) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) (k : ℕ) (hk : k≤p.FFTSize) :
    FftStageNSyncPrefix (biplexCoreStageParams p (k+1)) (biplexCoreSyncInputs p ins T k) T
      (biplexCoreSyncTrace p q o x y shift rst k).a (biplexCoreSyncTrace p q o x y shift rst k).b
      (biplexCoreSyncTrace p q o x y shift rst k).sync ∧
    (∀ s≤T, ((biplexCoreSyncInputs p ins T k)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nInputs},(biplexCoreSyncTrace p q o x y shift rst k).flags s⟩) := by
  induction k with
  | zero => exact ⟨biplexCore_sync_initial_prefix p ins T tyShift x y shift rst H,
      biplexCore_sync_initial_flags p ins T⟩
  | succ k ih =>
    obtain ⟨HI,HF⟩ := ih (by omega)
    have hpos : 1≤k+1 := by omega
    have hd := biplexCore_sync_stage_domain p d (k+1) hpos hk
    have hshift : (biplexCoreStageParams p (k+1)).bitgrowth=false →
        (biplexCoreStageParams p (k+1)).hardcodeShifts=false → ∀ s≤T,
        ((biplexCoreSyncInputs p ins T k)[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩ := by
      intro hg hh s hs
      rw [biplexCore_sync_inputs_shift p ins T k s hs]
      exact H.shiftPresent (k+1) hpos hk hg hh s hs
    constructor
    · exact fftStageN_sync_cascade_prefix (biplexCoreStageParams p (k+1))
        (biplexCoreStageParams p (k+1+1)) hd q o hq ho 64 T (biplexCoreSyncInputs p ins T k)
        _ _ shift _ HI tyShift (G.width (k+1) hpos hk) hshift (G.tree (k+1) hpos hk)
        (biplexCore_sync_output_width p (k+1) hpos) (fsdInput ins T 1)
    · exact fftStageN_sync_cascade_flags (biplexCoreStageParams p (k+1))
        (biplexCoreStageParams p (k+1+1)) hd q o hq ho 64 T (biplexCoreSyncInputs p ins T k)
        _ _ shift _ _ HI tyShift (G.width (k+1) hpos hk) hshift (G.tree (k+1) hpos hk)
        HF rfl (fsdInput ins T 1)

end Casper.Blocks
