/- Sync contracts for the three actual initialized BRAM stage branches. -/
import CasperLean.Blocks.FftStageNSyncBramInitSyncTable

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual pass-through twiddle forwards Boolean sync independent of the
initial values in either RAM. -/
theorem fsbInitPass_sync_prefix (p : FftStageNP) (word : ℕ)
    (_d : FftStageNSyncBramPassDomain p word) (init : ℕ → Ty → List ℕ) (q o : ℤ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) :
    ∀ s≤T, ((butterflyRunTwiddle (fftStageNButterfly p) q o butterflyPassTwSem
      (fsbInitButterflyInputs p word init ins T) T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=1,bool:=true},if fsbSync p rst s then 1 else 0⟩ := by
  intro s hs
  rw [butterflyPassTwiddle_sample _ q o _ T s 2 (by omega) hs]
  simpa [syncTV] using fsbInitButterflyInputs_sync p word init ins T rst H.resetPresent s hs

/-- The pass branch's actual physical sync is independent of RAM contents
at every clock. -/
theorem fftStageNSyncBramInitPass_sem_sync (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramPassPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[3]?.bind
      (·[t]?)).getD none=some ⟨{w:=1,bool:=true},delayed (butterflySyncLatency (fftStageNButterfly p)) 0
        (fun s => if fsbSync p rst s then 1 else 0) t⟩ := by
  rw [fsbInit_sync_sample p word init fuel T t ins]
  exact butterfly_sem_sync_value (fftStageNButterfly p) d.data.sync d.data.inputsPositive
    (by change p.FFTSize≠0; have := d.fft_size; omega)
    (fsbPass_not_coeff1 p word d) butterflyPassTwSem (fsbPass_subSem p word d) q.code
    (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode (fsbPass_quant p q hq)
    (fsbPass_growth_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T) ht {w:=1,bool:=true}
    (fun s => if fsbSync p rst s then 1 else 0)
    (fsbInitPass_sync_prefix p word d init q.code _ ins T x y rst H)

/-- Stage-two's real twiddle sync also retains its actual delay independently
of arbitrary initialized payload. -/
theorem fftStageNSyncBramInitTwo_sem_sync (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (ht : t≤T) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[3]?.bind
      (·[t]?)).getD none=some ⟨{w:=1,bool:=true},delayed (butterflySyncLatency (fftStageNButterfly p)) 0
        (butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst)) t⟩ := by
  rw [fsbInit_sync_sample p word init fuel T t ins]
  exact butterfly_sem_sync_value (fftStageNButterfly p) d.data.sync d.data.inputsPositive
    (by change p.FFTSize≠0; have := d.fft_size; omega) (by rw [fsbTwo_type p word d]; decide)
    (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsbTwo_subSem p word d) q.code
    (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode (fsbPass_quant p q hq)
    (fsbPass_growth_overflow p q o ho) 64 T t (fsbInitButterflyInputs p word init ins T) ht {w:=1,bool:=true}
    (butterflyStageTwoSync (fftStageNButterfly p) (fsbSync p rst))
    (butterflyStageTwo_syncTV_sync_prefix (fftStageNButterfly p)
      (fsbInitButterflyInputs p word init ins T) T {w:=fsdPackedWidth p} {w:=fsdPackedWidth p}
      (fsbInitSecond p word init ins T) (fsbInitBypass p word init ins T x rst) (fsbSync p rst)
      (fsbInitTwo_child_prefix p word d init ins T x y rst H) q.code _)

/-- The branch-selected data cutoff is at least the complete table sync
cutoff. It retains the exact dynamic mux cycle. -/
theorem fsbInitTable_sync_cutoff (p : FftStageNP) :
    fsbInitCutoff p+butterflyGeneralTableTotalLatency (fftStageNButterfly p)=fsbInitTableCutoff p := by
  cases hg : p.bitgrowth <;> cases hh : p.hardcodeShifts <;>
    simp [fsbInitTableCutoff,fsbInitPassCutoff,butterflyGeneralTableTotalLatency,
      butterflySyncLatency,butterflyPassAddL,fftStageNButterfly,hg,hh,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Actual physical sync agrees with the original generated stage after the
branch cutoff. Pass/two branches in fact agree on all cycles; table startup
is kept separate because raw initial payload can alter the packed sync bit. -/
theorem fftStageNSyncBramInit_sem_sync_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (init : ℕ → Ty → List ℕ)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t≤T) (hc : fsbInitSourceCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T)[3]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none := by
  cases d with
  | pass d =>
    have H' : FftStageNSyncBramPassPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    rw [fftStageNSyncBramInitPass_sem_sync p word d init q o hq ho fuel T t ins x y rst H' ht,
      fftStageN_sync_bram_pass_sem_sync p word d q o hq ho fuel T t ins x y rst H' ht]
  | two d =>
    have H' : FftStageNSyncBramTwoPrefix p ins T x y rst := ⟨H.aPresent,H.bPresent,H.resetPresent⟩
    rw [fftStageNSyncBramInitTwo_sem_sync p word d init q o hq ho fuel T t ins x y rst H' ht,
      fftStageN_sync_bram_two_sem_sync p word d q o hq ho fuel T t ins x y rst H' ht]
  | table d =>
    have H' : FftStageNSyncBramPrefix p ins T x y rst :=
      ⟨H.aPresent,H.bPresent,H.resetPresent,H.aFit d.stage_lower⟩
    apply fftStageNSyncBramInitTable_sem_sync_after p word d init q o hq ho fuel T t ins x y rst H' ht
    have h1 : p.FFTStage≠1 := by have := d.stage_lower; omega
    have h2 : p.FFTStage≠2 := by have := d.stage_lower; omega
    simpa [fsbInitSourceCutoff,h1,h2,fsbInitTable_sync_cutoff] using hc

/-- The real matrix-bound source suffix has the same late sync guarantee,
without inferring any prior sync-history equality. -/
theorem fftStageNSyncBramSourceBound_sem_sync_after (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramInitDomain p word) (out : BusSpramTranslationOutput)
    (hcols : out.columns=busSpramZeroCount (fftStageNBramParams p) word)
    (hrows : out.rows=fftStageNDepth p) (hn : 0<out.columns)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t≤T) (hc : fsbInitSourceCutoff p≤t) :
    ((Netlist.sem fuel (.ok (fsbRaw (fftStageNSyncBramSourceBound p word out hcols)).clean) ins T)[3]?.bind
      (·[t]?)).getD none=
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none := by
  rw [fftStageNSyncBramSourceBound_eq p word out hcols hrows hn]
  exact fftStageNSyncBramInit_sem_sync_after p word d (fsbSourceInit p word out hcols)
    q o hq ho fuel T t ins x y rst H ht hc

end Casper.Blocks
