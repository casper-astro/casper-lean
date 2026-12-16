/- The actual table-stage sync path with arbitrary initialized bank words. -/
import CasperLean.Blocks.FftStageNSyncBramInitSyncRaw

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Sync is routed from the actual alternate butterfly through the original
parent scheduler. -/
theorem fsbInit_sync_sample (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (fuel T t : ℕ) (ins : Array FSBStream) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[3]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem 64 (butterfly (fftStageNButterfly p))
      (fsbInitButterflyInputs p word init ins T) T)[3]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramInitGraph_sem]
  simpa [fftStageNSyncBramStreams] using fsbInitButterfly_sample p word init ins T 3 t (by omega)

/-- Table child inputs are present even when the startup RAM payload is not
fitted. This prefix needs no fit premise on the physical data. -/
theorem fsbInitTable_child_sync_prefix (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) :
    FsbTableRawSyncPrefix (butterflyTwiddleParams (fftStageNButterfly p))
      (fsbInitButterflyInputs p word init ins T) T (fsbInitSecond p word init ins T)
      (fsbInitBypass p word init ins T x rst) (fsbSync p rst) where
  aPresent := by
    intro s hs
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using
      (fsbInitButterflyInputs_all p word d.data init ins T x y rst H.aPresent H.bPresent H.resetPresent s hs).1
  bPresent := by
    intro s hs
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using
      (fsbInitButterflyInputs_all p word d.data init ins T x y rst H.aPresent H.bPresent H.resetPresent s hs).2
  resetPresent := by intro s hs; exact fsbInitButterflyInputs_sync p word init ins T rst H.resetPresent s hs

/-- The real table child's sync output includes any carry from the packed
initialized data; it is not prematurely identified with the reset input. -/
theorem fsbTableRaw_twiddle_sync_prefix (p : ButterflyP) (stage : ℕ)
    (d : ButterflyGeneralTableDomain p stage) (plan : CoeffGenTablePlan)
    (hp : coeffGenTablePlan (coeffGenStageParams (twiddleGeneralCoeffParams (butterflyTwiddleParams p)) stage)=.ok plan)
    (storage : CoeffGenStageDefaultStorage plan) (q : BusConvertQuant) (o : Ovf) (ofl : ℤ)
    (ins : Array TGStream) (T : ℕ) (a b : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FsbTableRawSyncPrefix (butterflyTwiddleParams p) ins T a b rst) :
    ∀ s≤T, ((butterflyRunTwiddle p q.code ofl (butterflyGeneralTableTwSem p stage plan q o) ins T)[2]?.bind
      (·[s]?)).getD none=some ⟨{w:=1,bool:=true},delayed (butterflyGeneralTableLatency p) 0
        (fsbTableRawSync (butterflyTwiddleParams p) a b rst) s⟩ := by
  intro s hs
  rw [butterflyRunTwiddle_sample p _ _ _ ins T 2 s (by omega)]
  have h := fsbTableRaw_syncTV_sync (butterflyTwiddleParams p) (by simpa [butterflyTwiddleParams] using d.synchronous)
    stage d.table plan hp storage q o (butterflyTwiddleInputs ins T) T s a b rst
    (fsbTableRaw_butterfly_inputs p ins T a b rst H) hs
  exact h

/-- All-cycle actual sync of the alternate table stage, preserving data carry. -/
theorem fftStageNSyncBramInitTable_sem_sync (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[3]?.bind
      (·[t]?)).getD none=some ⟨{w:=1,bool:=true},
        delayed (butterflyGeneralTableTotalLatency (fftStageNButterfly p)) 0
          (fsbTableRawSync (butterflyTwiddleParams (fftStageNButterfly p))
            (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst)) t⟩ := by
  rw [fsbInit_sync_sample p word init fuel T t ins]
  let bd := fsbTable_butterfly_domain p word d
  obtain ⟨plan,hp,storage⟩ := butterflyGeneralTable_plan (fftStageNButterfly p) p.FFTStage bd
  have hn := d.data.inputsPositive
  have hf : (fftStageNButterfly p).FFTSize≠0 := by change p.FFTSize≠0; have := d.stage_lower; have := d.stage_upper; omega
  have htype : (fftStageNButterfly p).twiddleType≠"twiddle_coeff_1" := by
    rw [butterflyGeneralTable_type _ _ bd]; decide
  have hsem := butterflyGeneralTable_subSem (fftStageNButterfly p) p.FFTStage bd plan hp q o hq ho
  have h := butterfly_sem_sync_value (fftStageNButterfly p) d.data.sync hn hf htype _ hsem q.code
    (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode (fsbPass_quant p q hq)
    (fsbPass_growth_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T) ht
    {w:=1,bool:=true}
    (delayed (butterflyGeneralTableLatency (fftStageNButterfly p)) 0
      (fsbTableRawSync (butterflyTwiddleParams (fftStageNButterfly p))
        (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst)))
    (fsbTableRaw_twiddle_sync_prefix (fftStageNButterfly p) p.FFTStage bd plan hp storage q o _
      (fsbInitButterflyInputs p word init ins T) T (fsbInitSecond p word init ins T)
      (fsbInitBypass p word init ins T x rst) (fsbSync p rst)
      (fsbInitTable_child_sync_prefix p word d init ins T x y rst H))
  simpa [butterflyGeneralTableTotalLatency,delayed_delayed,Nat.add_comm] using h

/-- After the actual two-RAM washout, the packed sync field is again the
source cyclic-sync bit. Fit is used at this particular settled clock only. -/
theorem fsbInitTable_sync_field_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T s : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) (hs : s≤T) (hc : fsbInitCutoff p ≤ s) :
    fsbTableRawSync (butterflyTwiddleParams (fftStageNButterfly p))
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) s=
        (if fsbSync p rst s then 1 else 0) := by
  have he := fsbInitData_after p word d.data init ins T x y rst
    H.aPresent H.bPresent H.resetPresent s hs hc
  have ha : fsbInitSecond p word init ins T s < 2^(tgDataWidth (butterflyTwiddleParams (fftStageNButterfly p))) := by
    rw [he.1]
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using fsbDataA_fit p x y rst s
  have hb : fsbInitBypass p word init ins T x rst s < 2^(tgDataWidth (butterflyTwiddleParams (fftStageNButterfly p))) := by
    rw [he.2]
    simpa [butterflyTwiddleParams,fftStageNButterfly,tgDataWidth,fsdPackedWidth] using
      fsbDataB_fit p x y rst T s hs H.aFit
  exact fsbTableRaw_sync_fitted (butterflyTwiddleParams (fftStageNButterfly p))
    (by simpa [butterflyTwiddleParams,fftStageNButterfly] using d.data.sync)
    (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst) s ha hb

/-- Sync equivalence begins only after memory washout and the actual table
and butterfly sync latencies. Earlier sync pulses may differ. -/
theorem fftStageNSyncBramInitTable_sem_sync_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPrefix p ins T x y rst) (ht : t≤T)
    (hc : fsbInitCutoff p+butterflyGeneralTableTotalLatency (fftStageNButterfly p)≤t) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[3]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none := by
  let L := butterflyGeneralTableTotalLatency (fftStageNButterfly p)
  have hl : L≤t := by dsimp [L] at *; omega
  have hf := fsbInitTable_sync_field_after p word d init ins T (t-L) x y rst H (by omega) (by dsimp [L] at *; omega)
  have H' : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
  rw [fftStageNSyncBramInitTable_sem_sync p word d init q o hq ho fuel T t ins x y rst H' ht,
    fsbTable_sync p word d q o hq ho fuel T ins x y rst H t ht]
  simp [delayed,show butterflyGeneralTableTotalLatency (fftStageNButterfly p)≤t from hl,hf,L]

end Casper.Blocks
