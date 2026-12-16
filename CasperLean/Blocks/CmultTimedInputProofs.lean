/- Actual shallow input replication and signed expansion in timed behavioral cmult. -/
import CasperLean.Blocks.CmultTimedRunProofs
import CasperLean.Blocks.BusReplicateShallowRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Materializing the input prefix preserves every in-horizon sample. -/
theorem cmultTimedInputStream_value (ins : Array (Array (Option TV))) (T k t : ℕ) (ht : t ≤ T) :
    ((cmultTimedInputStream ins T k)[t]?).getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [cmultTimedInputStream,show t < T+1 by omega]

/-- The two-copy actual child runner duplicates the delayed packed pair.
Replication itself imposes no component-fit assumption. -/
theorem cmultTimedRepStream_value (I : ℕ) (hI : I ≤ 1)
    (ins : Array (Array (Option TV))) (T k w : ℕ) (ar ai : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some (cmPacked w (ar s) (ai s)))
    (t : ℕ) (ht : t ≤ T) :
    ((cmultTimedRepStream I ins T k)[t]?).getD none =
      some ⟨{w := 4*w},Casper.ComplexBits.dup w (delayed I 0 ar t) (delayed I 0 ai t)⟩ := by
  have hin (s : ℕ) (hs : s ≤ T) :
      (#[cmultTimedInputStream ins T k][0]?.bind (·[s]?)).getD none =
        some (cmPacked w (ar s) (ai s)) := by
    simpa [cmultTimedInputStream_value ins T k s hs] using hx s hs
  simp only [cmultTimedRepStream,cmultTimedStreamAt,run_sample_default,
    cmultTimedRepOutputs,cmultTimedRep]
  rw [run_lib_sample ins T _ _ 1 1 _ _ 0 t (by omega)]
  interval_cases I
  · have h := busReplicate_two_sem_value false 64 T t #[cmultTimedInputStream ins T k]
      (cmPacked w (ar t) (ai t)) ht (hin t ht)
    simpa [cmPacked,Casper.ComplexBits.dup,delayed,show 2*w+2*w=4*w by omega] using h
  · have hd : busReplicateShallowDelaySample #[cmultTimedInputStream ins T k] 0 t =
        some (cmPacked w (delayed 1 0 ar t) (delayed 1 0 ai t)) := by
      by_cases ht1 : 1 ≤ t
      · have hs : t-1 ≤ T := by omega
        simp [busReplicateShallowDelaySample,cmultTimedInputStream_value ins T k t ht,
          cmultTimedInputStream_value ins T k (t-1) hs,hx t ht,hx (t-1) hs,ht1,delayed]
      · simp [busReplicateShallowDelaySample,cmultTimedInputStream_value ins T k t ht,
          hx t ht,ht1,delayed,cmPacked,Casper.ComplexBits.packed]
    have h := busReplicate_oneStage_data_value 2 (by omega) false false 64 T t
      #[cmultTimedInputStream ins T k]
      (cmPacked w (delayed 1 0 ar t) (delayed 1 0 ai t)) ht hd
    simpa [cmPacked,replicatedBits,Casper.concat,Casper.ComplexBits.dup,
      show 2*(2*w)=4*w by omega] using h

/-- After actual input replication, each signed physical output is its delayed
real or imaginary component. Fit is needed only to recover the packed fields. -/
theorem cmultTimedExpandedStream_value (w : ℕ) (bp : ℤ) (hw : 0 < w) (hbp : bp ≤ w)
    (I : ℕ) (hI : I ≤ 1) (ins : Array (Array (Option TV))) (T k : ℕ) (ar ai : ℕ → ℕ)
    (har : ∀ s ≤ T, ar s < 2^w) (hai : ∀ s ≤ T, ai s < 2^w)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some (cmPacked w (ar s) (ai s)))
    (q : ℕ) (hq : q < 4) (t : ℕ) (ht : t ≤ T) :
    ((cmultTimedStreamAt (cmultTimedExpandedStreams w bp I ins T k) T q)[t]?).getD none =
      some (cmLane w bp (if q%2=0 then delayed I 0 ar t else delayed I 0 ai t)) := by
  have hr : delayed I 0 ar t < 2^w := by
    by_cases h : I ≤ t
    · simpa [delayed,h] using har (t-I) (by omega)
    · simp [delayed,h]
  have hi : delayed I 0 ai t < 2^w := by
    by_cases h : I ≤ t
    · simpa [delayed,h] using hai (t-I) (by omega)
    · simp [delayed,h]
  have hin : (#[cmultTimedRepStream I ins T k][0]?.bind (·[t]?)).getD none =
      some (⟨{w:=4*w},Casper.ComplexBits.dup w (delayed I 0 ar t) (delayed I 0 ai t)⟩ : TV) := by
    simpa using cmultTimedRepStream_value I hI ins T k w ar ai hx t ht
  have h := busExpand_four_sem_value w bp q 64 T t hw hbp #[cmultTimedRepStream I ins T k]
    ⟨{w:=4*w},Casper.ComplexBits.dup w (delayed I 0 ar t) (delayed I 0 ai t)⟩ hq ht rfl hin
  simp only [cmultTimedStreamAt,run_sample_default,cmultTimedExpandedStreams,cmultTimedExp]
  rw [run_lib_sample ins T _ _ 1 4 _ _ q t hq]
  simpa [cmLane,Casper.ComplexBits.dup_slice w _ _ hr hi q hq] using h

end Casper.Blocks
