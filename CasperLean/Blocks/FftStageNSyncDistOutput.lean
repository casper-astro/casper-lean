/- Successful initializer, physical outports and exact source-order stage runner. -/
import CasperLean.Blocks.FftStageNSyncDistRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def fsdOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array FSDStream :=
  (List.range 5).toArray.map fun k => (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem fsd_input_ports (c : FftStageNSyncDistContext) :
    (fsdRaw c).blocks.filterMap (fun x => match x.2 with | .inport n => some n | _ => none) = [1,2,3,4,5] := by
  simp [fsdRaw,fsdNodes,fsdPrim]

/-- The four physical outports sample the actual runner's input prefixes. -/
theorem fsdRaw_out (c : FftStageNSyncDistContext) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    (fsdRaw c).out inp fuel q t =
      ((fftStageNSyncDistStreams c (fsdOutInputs inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  have h : (fsdRaw c).out inp fuel q t =
      (((fsdRaw c).run (fsdOutInputs inp t) t)[q-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((fsdRaw c).run source t)[q-1]?.bind (·[t]?)).getD none)
    change (List.range (((fsdRaw c).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [fsd_input_ports]
    simp [fsdOutInputs]
  rw [h,fsdRaw_run]

/-- A successful original initializer necessarily yields the actual resolved graph;
no library-output correctness premise is needed. -/
theorem fftStageN_sync_dist_success (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=false) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) : nl=fsdRaw (fftStageNSyncDistResolved p) := by
  have hbad : ¬p.FFTSize<p.FFTStage := by omega
  cases hd : busDelay (fftStageNDelayParams p) with
  | error e => simp [fftStageN,hf,hn,hs,hbad,hb,hd,pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hg
  | ok dn =>
    cases hsy : syncDelay "sync_delay" (fftStageNDepth p) with
    | error e => simp [fftStageN,hf,hn,hs,hbad,ha,hb,hd,hsy,pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hg
    | ok sn =>
      cases hbf : butterfly (fftStageNButterfly p) with
      | error e => simp [fftStageN,hf,hn,hs,hbad,ha,hb,hfloat,hd,hsy,hbf,pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hg
      | ok bn =>
        have he := fftStageN_sync_dist_generate p hn hf hs hstage ha hb hfloat dn sn bn hd hsy hbf
        exact Except.ok.inj (hg.symm.trans he)

/-- Full original stage runner for arbitrary optional samples and changing types. -/
theorem fftStageN_sync_dist_run (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=false) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) (ins : Array FSDStream) (T : ℕ) :
    nl.run ins T=fftStageNSyncDistStreams (fftStageNSyncDistResolved p) ins T := by
  rw [fftStageN_sync_dist_success p nl hn hf hs hstage ha hb hfloat hg,fsdRaw_run]

/-- Physical `sem` output without assumed child semantics. -/
theorem fftStageN_sync_dist_sem_of_success (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=false) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) (fuel : ℕ) (ins : Array FSDStream) (T : ℕ) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncDistStreams (fftStageNSyncDistResolved p) ins T := by
  rw [hg]
  exact fftStageN_sync_dist_run p nl hn hf hs hstage ha hb hfloat hg ins T

/-- Physical `out` at any port and cycle, including out-of-range ports. -/
theorem fftStageN_sync_dist_out (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=false) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    nl.out inp fuel q t =
      ((fftStageNSyncDistStreams (fftStageNSyncDistResolved p) (fsdOutInputs inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  rw [fftStageN_sync_dist_success p nl hn hf hs hstage ha hb hfloat hg,fsdRaw_out]

end Casper.Blocks
