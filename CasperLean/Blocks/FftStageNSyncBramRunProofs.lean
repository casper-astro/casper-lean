/- Actual optional-stream runner for the synchronous BRAM FFT stage. -/
import CasperLean.Blocks.FftStageNSyncBramCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem fsb_collect (c : FftStageNSyncBramContext) (T : ℕ) (st : RunState) :
    runCollect (fsbRaw c) T st =
      #[(st[25]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[26]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[27]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[28]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,fsbRaw,fsbNodes,fsbPrim,List.findIdx?_cons,List.range_succ]

/-- Three real source-order scans compute the exact optional/type-varying streams. -/
theorem fsbRaw_run (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ) :
    (fsbRaw c).run ins T=fftStageNSyncBramStreams c ins T := by
  rw [run_eq_schedule,fsbSchedule,fsb_collect]
  simp [fsbTable,fsbNodes,fsbValue,fftStageNSyncBramStreams,fsbAt,fsbNone]

/-- Exact enclosing run of the original cleaned graph, for arbitrary child streams. -/
theorem fftStageNRaw_sync_bram_run (c : FftStageNSyncBramContext)
    (ha : c.p.async=false) (hb : fftStageNUsesBram c.p=true) (delay : FftStageSem)
    (ins : Array FSBStream) (T : ℕ) :
    (fftStageNRaw c.p delay c.ram c.sync c.butterfly).run ins T =
      fftStageNSyncBramStreams c ins T := by
  rw [fftStageNRaw_sync_bram c ha hb delay,fsbRaw_run]

/-- The RAM node uses the existing source-translated zero-initialized generator. -/
def fftStageNSyncBramResolved (p : FftStageNP) : FftStageNSyncBramContext :=
  { p:=p,
    ram:=Netlist.sem 64 (busSinglePortRamZero (fftStageNBramParams p)),
    sync:=Netlist.sem 64 (syncDelay "sync_delay" (fftStageNDepth p)),
    butterfly:=Netlist.sem 64 (butterfly (fftStageNButterfly p)) }

/-- Successful child initialization binds the actual drawing; these equations
are about initializer results and do not assume any child correctness contract. -/
theorem fftStageN_sync_bram_generate (p : FftStageNP)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (hfloat : p.floatingPoint=false)
    (rn : Netlist BSR) (sn : Netlist SyncV) (bn : Netlist BF)
    (hr : busSinglePortRamZero (fftStageNBramParams p)=.ok rn)
    (hsy : syncDelay "sync_delay" (fftStageNDepth p)=.ok sn)
    (hbf : butterfly (fftStageNButterfly p)=.ok bn) :
    fftStageN p=.ok (fsbRaw (fftStageNSyncBramResolved p)) := by
  have hbad : ¬p.FFTSize<p.FFTStage := by omega
  simp only [fftStageN,hf,hn,or_self,Bool.false_eq_true,ha,hb,hfloat,hs,hbad,
    ↓reduceIte,hr,hsy,hbf,bind,Except.bind,pure,Except.pure]
  apply congrArg Except.ok
  have he := fftStageNRaw_sync_bram (fftStageNSyncBramResolved p) ha hb (fun _ _ => #[])
  simp only [fftStageNSyncBramResolved,hr,hsy,hbf] at he ⊢
  exact he

/-- `sem` executes the original successful initializer and its real library nodes. -/
theorem fftStageN_sync_bram_sem (p : FftStageNP)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (hfloat : p.floatingPoint=false)
    (rn : Netlist BSR) (sn : Netlist SyncV) (bn : Netlist BF)
    (hr : busSinglePortRamZero (fftStageNBramParams p)=.ok rn)
    (hsy : syncDelay "sync_delay" (fftStageNDepth p)=.ok sn)
    (hbf : butterfly (fftStageNButterfly p)=.ok bn)
    (fuel : ℕ) (ins : Array FSBStream) (T : ℕ) :
    Netlist.sem fuel (fftStageN p) ins T = fftStageNSyncBramStreams (fftStageNSyncBramResolved p) ins T := by
  rw [fftStageN_sync_bram_generate p hn hf hs hstage ha hb hfloat rn sn bn hr hsy hbf]
  exact fsbRaw_run _ ins T

end Casper.Blocks
