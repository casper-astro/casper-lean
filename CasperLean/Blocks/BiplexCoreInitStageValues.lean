/- All-cycle typed values at each actual initialized cascade stage. -/
import CasperLean.Blocks.BiplexCoreInitInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Both actual initialized child data streams carry exactly the extracted
stage words, with the width required by the next source stage. -/
theorem bciStageOutputs_data_values (p : BiplexCoreP) (words : ℕ → ℕ)
    (inits : ℕ → ℕ → Ty → List ℕ) (d : BiplexCoreInitDomain p words)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift)
    (k t : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) (ht : t≤T) :
    let outs := bciStageOutputs p words inits ins T k
    let sig := bciSignals p words inits ins T x y rst k
    ((outs[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (k+1))},sig.a t⟩) ∧
    ((outs[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (k+1))},sig.b t⟩) := by
  cases k with
  | zero => omega
  | succ j =>
      let sp := biplexCoreStageParams p (j+1)
      let inp := bciInputs p words inits ins T j
      let sig := bciSignals p words inits ins T x y rst j
      have Hp : FftStageNSyncPrefix sp inp T sig.a sig.b sig.sync := by
        simpa [sp,inp,sig] using
          bciInputs_prefix p words inits d q o hq ho ins T tyShift x y shift rst H G j (by omega)
      have hs : sp.bitgrowth=false → sp.hardcodeShifts=false → ∀ s≤T,
          (inp[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩ := by
        intro hg hh s hs
        rw [bciInputs_shift p words inits ins T j s hs]
        exact H.shiftPresent (j+1) (by omega) hN hg hh s hs
      have hwidth := biplexCore_sync_output_width p (j+1) (by omega)
      have h0 := (bciStage_data sp (words (j+1)) (d.stage (j+1) (by omega) hN)
        (inits (j+1)) q o hq ho inp T t 0 sig.a sig.b shift sig.sync Hp tyShift
        (G.width (j+1) (by omega) hN) hs (G.tree (j+1) (by omega) hN) ht (by omega)).1
      have h1 := (bciStage_data sp (words (j+1)) (d.stage (j+1) (by omega) hN)
        (inits (j+1)) q o hq ho inp T t 1 sig.a sig.b shift sig.sync Hp tyShift
        (G.width (j+1) (by omega) hN) hs (G.tree (j+1) (by omega) hN) ht (by omega)).1
      dsimp only [bciStageOutputs, bciSignals] at h0 h1 ⊢
      simp only [Nat.add_sub_cancel_right] at h0 h1 ⊢
      simpa only [sp, inp, sig, hwidth] using And.intro h0 h1

/-- The actual initialized child sync stream carries the extracted Boolean
value on every clock, including any table startup carry. -/
theorem bciStageOutputs_sync_value (p : BiplexCoreP) (words : ℕ → ℕ)
    (inits : ℕ → ℕ → Ty → List ℕ) (d : BiplexCoreInitDomain p words)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift)
    (k t : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) (ht : t≤T) :
    let outs := bciStageOutputs p words inits ins T k
    let sig := bciSignals p words inits ins T x y rst k
    (outs[3]?.bind (·[t]?)).getD none=some (syncTV (sig.sync t)) := by
  cases k with
  | zero => omega
  | succ j =>
      let sp := biplexCoreStageParams p (j+1)
      let inp := bciInputs p words inits ins T j
      let sig := bciSignals p words inits ins T x y rst j
      have Hp : FftStageNSyncPrefix sp inp T sig.a sig.b sig.sync := by
        simpa [sp,inp,sig] using
          bciInputs_prefix p words inits d q o hq ho ins T tyShift x y shift rst H G j (by omega)
      have h := bciStage_sync sp (words (j+1)) (d.stage (j+1) (by omega) hN)
        (inits (j+1)) q o hq ho inp T t sig.a sig.b sig.sync Hp ht
      simpa [bciStageOutputs,bciSignals,sp,inp,sig] using h

end Casper.Blocks
