/- Complete typed values of the actual source-stage cascade. -/
import CasperLean.Blocks.BiplexCoreSyncInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Every active stage's actual data, overflow and Boolean sync samples equal
the bit-accurate source recurrence. Intermediate typed prefixes are all derived. -/
theorem biplexCore_sync_stage_values (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array (Array (Option TV))) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) (k t : ℕ)
    (hk : 1≤k) (hN : k≤p.FFTSize) (ht : t≤T) :
    ((biplexCoreSyncStageOutputs p ins T k)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (k+1))},
        (biplexCoreSyncTrace p q o x y shift rst k).a t⟩ ∧
    ((biplexCoreSyncStageOutputs p ins T k)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (k+1))},
        (biplexCoreSyncTrace p q o x y shift rst k).b t⟩ ∧
    ((biplexCoreSyncStageOutputs p ins T k)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},(biplexCoreSyncTrace p q o x y shift rst k).flags t⟩ ∧
    ((biplexCoreSyncStageOutputs p ins T k)[3]?.bind (·[t]?)).getD none=
      some (syncTV ((biplexCoreSyncTrace p q o x y shift rst k).sync t)) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨HI,HF⟩ := biplexCore_sync_inputs_prefix p d q o hq ho ins T tyShift x y shift rst H G k (by omega)
    have hd := biplexCore_sync_stage_domain p d (k+1) hk hN
    have hshift : (biplexCoreStageParams p (k+1)).bitgrowth=false →
        (biplexCoreStageParams p (k+1)).hardcodeShifts=false → ∀ s≤T,
        ((biplexCoreSyncInputs p ins T k)[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩ := by
      intro hg hh s hs
      rw [biplexCore_sync_inputs_shift p ins T k s hs]
      exact H.shiftPresent (k+1) hk hN hg hh s hs
    have hv (port : ℕ) (hp : port<2) := fftStageN_sync_sem_data (biplexCoreStageParams p (k+1))
      hd q o hq ho 64 T t port (biplexCoreSyncInputs p ins T k) _ _ shift _ HI tyShift
      (G.width (k+1) hk hN) hshift (G.tree (k+1) hk hN) ht hp
    have hf := fftStageN_sync_sem_flags (biplexCoreStageParams p (k+1))
      hd q o hq ho 64 T t (biplexCoreSyncInputs p ins T k) _ _ shift _ _ HI tyShift
      (G.width (k+1) hk hN) hshift (G.tree (k+1) hk hN) HF ht
    have hs := fftStageN_sync_sem_sync (biplexCoreStageParams p (k+1))
      hd q o hq ho 64 T t (biplexCoreSyncInputs p ins T k) _ _ _ HI ht
    simp only [biplexCoreSyncStageOutputs,Nat.add_sub_cancel_right]
    refine ⟨?_,?_,hf,hs⟩
    · rw [hv 0 (by omega),fsnOutput_eq,biplexCore_sync_output_width p (k+1) hk]
      rfl
    · rw [hv 1 (by omega),fsnOutput_eq,biplexCore_sync_output_width p (k+1) hk]
      rfl

/-- In particular, the last generated child's four outputs have the complete
source recurrence after FFTSize stages. Parent graph execution is a separate bridge. -/
theorem biplexCore_sync_final_values (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array (Array (Option TV))) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) (t : ℕ) (ht : t≤T) :
    ((biplexCoreSyncStageOutputs p ins T p.FFTSize)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        (biplexCoreSyncTrace p q o x y shift rst p.FFTSize).a t⟩ ∧
    ((biplexCoreSyncStageOutputs p ins T p.FFTSize)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        (biplexCoreSyncTrace p q o x y shift rst p.FFTSize).b t⟩ ∧
    ((biplexCoreSyncStageOutputs p ins T p.FFTSize)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},(biplexCoreSyncTrace p q o x y shift rst p.FFTSize).flags t⟩ ∧
    ((biplexCoreSyncStageOutputs p ins T p.FFTSize)[3]?.bind (·[t]?)).getD none=
      some (syncTV ((biplexCoreSyncTrace p q o x y shift rst p.FFTSize).sync t)) :=
  biplexCore_sync_stage_values p d q o hq ho ins T tyShift x y shift rst H G p.FFTSize t
    (by have := d.fft_min; omega) (Nat.le_refl _) ht

end Casper.Blocks
