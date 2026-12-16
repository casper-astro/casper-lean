/- Boolean sync presence on every cycle of the actual initialized stage. -/
import CasperLean.Blocks.FftStageNSyncInitHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem fsnInit_nat_syncTV (n : ℕ) (hn : n < 2) :
    ∃ b : Bool, (⟨{w := 1, bool := true}, n⟩ : TV) = syncTV b := by
  interval_cases n
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem fsnInit_delayed_lt_two (L t : ℕ) (f : ℕ → ℕ)
    (hf : ∀ s, f s < 2) : delayed L 0 f t < 2 := by
  by_cases h : L ≤ t
  · simpa [delayed, h] using hf (t-L)
  · simp [delayed, h]

private theorem fsnInit_table_raw_sync_lt_two (p : TwiddleP) (a b : ℕ → ℕ)
    (rst : ℕ → Bool) (t : ℕ) : fsbTableRawSync p a b rst t < 2 := by
  simpa [fsbTableRawSync, tgSideWidths] using
    (Casper.field_lt (tgSideWidths p) (fsbTableRawSide p a b rst t) 0)

/-- The real initialized stage always emits a one-bit Boolean sync value.
The table branch may carry an arbitrary startup bit from raw RAM payload;
the claim preserves that value instead of identifying it with reset. -/
theorem fsnInit_sem_sync_present (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncInitDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t ≤ T) :
    ∃ b : Bool,
      ((Netlist.sem fuel (fsnInitStage p word init) ins T)[3]?.bind (·[t]?)).getD none =
        some (syncTV b) := by
  cases hb : fftStageNUsesBram p with
  | false =>
      refine ⟨fsnSync p rst t, ?_⟩
      simpa [fsnInitStage, hb] using
        (fftStageN_sync_sem_sync p (fsnInitDomain_sync p word d) q o hq ho
          fuel T t ins x y rst H ht)
  | true =>
      have H' : FftStageNSyncBramPassPrefix p ins T x y rst :=
        ⟨H.aPresent, H.bPresent, H.resetPresent⟩
      cases fsnInitDomain_bram p word d hb with
      | pass dp =>
          let n := delayed (butterflySyncLatency (fftStageNButterfly p)) 0
            (fun s => if fsbSync p rst s then 1 else 0) t
          have hn : n < 2 := fsnInit_delayed_lt_two _ _ _ (by intro s; split <;> omega)
          obtain ⟨b, hv⟩ := fsnInit_nat_syncTV n hn
          refine ⟨b, ?_⟩
          have he := fftStageNSyncBramInitPass_sem_sync p word dp init q o hq ho
            fuel T t ins x y rst H' ht
          simpa [fsnInitStage, hb, n] using he.trans (congrArg some hv)
      | two dp =>
          let n := delayed (butterflySyncLatency (fftStageNButterfly p)) 0
            (butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst)) t
          have hs : ∀ s, butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst) s < 2 := by
            intro s
            exact fsnInit_delayed_lt_two _ _ _ (by intro u; split <;> omega)
          have hn : n < 2 := fsnInit_delayed_lt_two _ _ _ hs
          obtain ⟨b, hv⟩ := fsnInit_nat_syncTV n hn
          refine ⟨b, ?_⟩
          have he := fftStageNSyncBramInitTwo_sem_sync p word dp init q o hq ho
            fuel T t ins x y rst H' ht
          simpa [fsnInitStage, hb, n] using he.trans (congrArg some hv)
      | table dp =>
          let n := delayed (butterflyGeneralTableTotalLatency (fftStageNButterfly p)) 0
            (fsbTableRawSync (butterflyTwiddleParams (fftStageNButterfly p))
              (fsbInitSecond p word init ins T)
              (fsbInitBypass p word init ins T x rst) (fsbSync p rst)) t
          have hn : n < 2 := fsnInit_delayed_lt_two _ _ _ (by
            intro s
            exact fsnInit_table_raw_sync_lt_two _ _ _ _ _)
          obtain ⟨b, hv⟩ := fsnInit_nat_syncTV n hn
          refine ⟨b, ?_⟩
          have he := fftStageNSyncBramInitTable_sem_sync p word dp init q o hq ho
            fuel T t ins x y rst H' ht
          simpa [fsnInitStage, hb, n] using he.trans (congrArg some hv)

end Casper.Blocks
