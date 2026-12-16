/- Finite-prefix input replication for the actual deeper timed cmult tree. -/
import CasperLean.Blocks.CmultTimedValueProofs
import CasperLean.Blocks.BusReplicateTreeRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The exact source Float-stage validity condition for each two-copy input
replication child. It entails positive input latency. -/
def CmultTreeInputValid (I : ℕ) : Prop :=
  (⟨2,I,false,false⟩ : BusReplicateP).TreeValid

private theorem cmt_delayed_packed (I w t : ℕ) (ar ai : ℕ → ℕ) :
    delayed I 0 (fun s => Casper.ComplexBits.packed w (ar s) (ai s)) t =
      Casper.ComplexBits.packed w (delayed I 0 ar t) (delayed I 0 ai t) := by
  by_cases ht : I ≤ t
  · simp [delayed,ht]
  · simp [delayed,ht,Casper.ComplexBits.packed]

/-- The actual deeper two-copy replication child yields four delayed fields.
Only the finite input prefix through `T` is required. -/
theorem cmultTreeRepStream_value (I : ℕ) (hTree : CmultTreeInputValid I)
    (ins : Array (Array (Option TV))) (T k w : ℕ) (ar ai : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some (cmPacked w (ar s) (ai s)))
    (t : ℕ) (ht : t ≤ T) :
    ((cmultTimedRepStream I ins T k)[t]?).getD none =
      some ⟨{w := 4*w},Casper.ComplexBits.dup w
        (delayed I 0 ar t) (delayed I 0 ai t)⟩ := by
  have hin (s : ℕ) (hs : s ≤ T) :
      (#[cmultTimedInputStream ins T k][0]?.bind (·[s]?)).getD none =
        some (cmPacked w (ar s) (ai s)) := by
    simpa [cmultTimedInputStream_value ins T k s hs] using hx s hs
  have hprefix (s : ℕ) (hs : s ≤ T) :
      (#[cmultTimedInputStream ins T k][0]?.bind (·[s]?)).getD none =
        some (⟨{w := 2*w},Casper.ComplexBits.packed w (ar s) (ai s)⟩ : TV) := by
    simpa [cmPacked] using hin s hs
  have h := busReplicate_tree_sem_data_value ⟨2,I,false,false⟩ hTree
    64 T t #[cmultTimedInputStream ins T k] {w := 2*w}
    (fun s => Casper.ComplexBits.packed w (ar s) (ai s)) hprefix ht
  simp only [cmultTimedRepStream,cmultTimedStreamAt,run_sample_default,
    cmultTimedRepOutputs,cmultTimedRep]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  simpa [cmt_delayed_packed I w t ar ai,replicatedBits,Casper.concat,
    Casper.ComplexBits.dup,show 2*(2*w)=4*w by omega] using h

/-- The physical signed splitter selects each delayed real or imaginary field
after the actual deeper replication child. -/
theorem cmultTreeExpandedStream_value (w : ℕ) (bp : ℤ)
    (hw : 0 < w) (hbp : bp ≤ w) (I : ℕ) (hTree : CmultTreeInputValid I)
    (ins : Array (Array (Option TV))) (T k : ℕ) (ar ai : ℕ → ℕ)
    (har : ∀ s ≤ T, ar s < 2^w) (hai : ∀ s ≤ T, ai s < 2^w)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some (cmPacked w (ar s) (ai s)))
    (q : ℕ) (hq : q < 4) (t : ℕ) (ht : t ≤ T) :
    ((cmultTimedStreamAt (cmultTimedExpandedStreams w bp I ins T k) T q)[t]?).getD none =
      some (cmLane w bp (if q%2=0 then delayed I 0 ar t else delayed I 0 ai t)) := by
  have hr := cmult_delayed_fit w I T ar har t ht
  have hi := cmult_delayed_fit w I T ai hai t ht
  have hin : (#[cmultTimedRepStream I ins T k][0]?.bind (·[t]?)).getD none =
      some (⟨{w := 4*w},Casper.ComplexBits.dup w
        (delayed I 0 ar t) (delayed I 0 ai t)⟩ : TV) := by
    simpa using cmultTreeRepStream_value I hTree ins T k w ar ai hx t ht
  have h := busExpand_four_sem_value w bp q 64 T t hw hbp
    #[cmultTimedRepStream I ins T k]
    ⟨{w := 4*w},Casper.ComplexBits.dup w
      (delayed I 0 ar t) (delayed I 0 ai t)⟩ hq ht rfl hin
  simp only [cmultTimedStreamAt,run_sample_default,cmultTimedExpandedStreams,cmultTimedExp]
  rw [run_lib_sample ins T _ _ 1 4 _ _ q t hq]
  simpa [cmLane,Casper.ComplexBits.dup_slice w _ _ hr hi q hq] using h

end Casper.Blocks
