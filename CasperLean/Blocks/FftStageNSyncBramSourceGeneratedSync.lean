/- Late physical sync for the complete callback-generated initialized child.
The comparison shares its input/reset prefix; it does not assert identical
startup control histories through an entire multi-stage cascade. -/
import CasperLean.Blocks.FftStageNSyncBramSourceGenerated
import CasperLean.Blocks.FftStageNSyncBramInitSyncUnified

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual source-resolved child also has the same physical sync after
washout. Earlier table sync may differ because raw initialization can carry
into the original packed sideband. -/
theorem fftStageNSyncBramSourceGenerated_sync_after (p : FftStageNP)
    (e : FftStageNBramSourceExecution p) (d : FftStageNSyncBramInitDomain p e.final.word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t≤T) (hc : fsbInitSourceCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceGenerated p e)).clean) ins T)[3]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramSourceGenerated_eq]
  have hb : 0<busSpramZeroBits (fftStageNBramParams p) := by
    simp only [busSpramZeroBits,fftStageNBramParams,List.map_replicate,List.sum_replicate]
    exact Nat.mul_pos (Nat.mul_pos (by omega) e.inputsPositive) e.widthPositive
  have hn := (busSpramSourceFinalOutput_spec _ _ _ e.translate hb e.capacity
    e.shape e.final e.success).2.2.2.1
  exact fftStageNSyncBramSourceBound_sem_sync_after p e.final.word d _ _ e.rows hn
    q o hq ho fuel T t ins x y rst H ht hc

end Casper.Blocks
