/- Actual optional-stream runner for the synchronous distributed FFT stage. -/
import CasperLean.Blocks.FftStageNSyncDistCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem fsd_collect (c : FftStageNSyncDistContext) (T : ℕ) (st : RunState) :
    runCollect (fsdRaw c) T st =
      #[(st[21]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[22]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[23]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[24]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,fsdRaw,fsdNodes,fsdPrim,List.findIdx?_cons,List.range_succ]

/-- Four real source-order scans compute the exact optional/type-varying streams. -/
theorem fsdRaw_run (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ) :
    (fsdRaw c).run ins T=fftStageNSyncDistStreams c ins T := by
  rw [run_eq_schedule,fsdSchedule,fsd_collect]
  simp [fsdTable,fsdNodes,fsdValue,fftStageNSyncDistStreams,fsdAt,fsdNone]

/-- Exact enclosing run of the original cleaned graph, for arbitrary child streams. -/
theorem fftStageNRaw_sync_dist_run (c : FftStageNSyncDistContext)
    (ha : c.p.async=false) (hb : fftStageNUsesBram c.p=false) (ram : FftStageSem)
    (ins : Array FSDStream) (T : ℕ) :
    (fftStageNRaw c.p c.delay ram c.sync c.butterfly).run ins T =
      fftStageNSyncDistStreams c ins T := by
  rw [fftStageNRaw_sync_dist c ha hb ram,fsdRaw_run]

/-- The context binds the three library nodes to the actual existing child generators. -/
def fftStageNSyncDistResolved (p : FftStageNP) : FftStageNSyncDistContext :=
  { p:=p,
    delay:=Netlist.sem 64 (busDelay (fftStageNDelayParams p)),
    sync:=Netlist.sem 64 (syncDelay "sync_delay" (fftStageNDepth p)),
    butterfly:=Netlist.sem 64 (butterfly (fftStageNButterfly p)) }

/-- Successful child initialization binds the actual drawing; these equations
are about initializer results and do not assume any child correctness contract. -/
theorem fftStageN_sync_dist_generate (p : FftStageNP)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=false) (hfloat : p.floatingPoint=false)
    (dn : Netlist BusDelayV) (sn : Netlist SyncV) (bn : Netlist BF)
    (hd : busDelay (fftStageNDelayParams p)=.ok dn)
    (hsy : syncDelay "sync_delay" (fftStageNDepth p)=.ok sn)
    (hbf : butterfly (fftStageNButterfly p)=.ok bn) :
    fftStageN p=.ok (fsdRaw (fftStageNSyncDistResolved p)) := by
  have hbad : ¬p.FFTSize<p.FFTStage := by omega
  simp only [fftStageN,hf,hn,or_self,Bool.false_eq_true,ha,hb,hfloat,hs,hbad,
    ↓reduceIte,hd,hsy,hbf,bind,Except.bind,pure,Except.pure]
  apply congrArg Except.ok
  have he := fftStageNRaw_sync_dist (fftStageNSyncDistResolved p) ha hb (fun _ _ => #[])
  simp only [fftStageNSyncDistResolved,hd,hsy,hbf] at he ⊢
  exact he

/-- `sem` executes the original successful initializer and its real library nodes. -/
theorem fftStageN_sync_dist_sem (p : FftStageNP)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=false) (hfloat : p.floatingPoint=false)
    (dn : Netlist BusDelayV) (sn : Netlist SyncV) (bn : Netlist BF)
    (hd : busDelay (fftStageNDelayParams p)=.ok dn)
    (hsy : syncDelay "sync_delay" (fftStageNDepth p)=.ok sn)
    (hbf : butterfly (fftStageNButterfly p)=.ok bn)
    (fuel : ℕ) (ins : Array FSDStream) (T : ℕ) :
    Netlist.sem fuel (fftStageN p) ins T = fftStageNSyncDistStreams (fftStageNSyncDistResolved p) ins T := by
  rw [fftStageN_sync_dist_generate p hn hf hs hstage ha hb hfloat dn sn bn hd hsy hbf]
  exact fsdRaw_run _ ins T

end Casper.Blocks
