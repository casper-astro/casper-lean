/- Successful initializer, physical outports and exact source-order stage runner. -/
import CasperLean.Blocks.FftStageNSyncBramRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def fsbOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array FSBStream :=
  (List.range 5).toArray.map fun k => (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem fsb_input_ports (c : FftStageNSyncBramContext) :
    (fsbRaw c).blocks.filterMap (fun x => match x.2 with | .inport n => some n | _ => none) = [1,2,3,4,5] := by
  simp [fsbRaw,fsbNodes,fsbPrim]

/-- The four physical outports sample the actual runner's input prefixes. -/
theorem fsbRaw_out (c : FftStageNSyncBramContext) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    (fsbRaw c).out inp fuel q t =
      ((fftStageNSyncBramStreams c (fsbOutInputs inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  have h : (fsbRaw c).out inp fuel q t =
      (((fsbRaw c).run (fsbOutInputs inp t) t)[q-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((fsbRaw c).run source t)[q-1]?.bind (·[t]?)).getD none)
    change (List.range (((fsbRaw c).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [fsb_input_ports]
    simp [fsbOutInputs]
  rw [h,fsbRaw_run]

/-- A successful original initializer necessarily yields the actual resolved graph;
no library-output correctness premise is needed. -/
theorem fftStageN_sync_bram_success (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) : nl=fsbRaw (fftStageNSyncBramResolved p) := by
  have hbad : ¬p.FFTSize<p.FFTStage := by omega
  cases hr : busSinglePortRamZero (fftStageNBramParams p) with
  | error e => simp [fftStageN,hf,hn,hs,hbad,hb,hr,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hg
  | ok rn =>
    cases hsy : syncDelay "sync_delay" (fftStageNDepth p) with
    | error e => simp [fftStageN,hf,hn,hs,hbad,ha,hb,hr,hsy,pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hg
    | ok sn =>
      cases hbf : butterfly (fftStageNButterfly p) with
      | error e => simp [fftStageN,hf,hn,hs,hbad,ha,hb,hfloat,hr,hsy,hbf,pure,Except.pure,throw,MonadExcept.throw,throwThe,MonadExceptOf.throw,bind,Except.bind] at hg
      | ok bn =>
        have he := fftStageN_sync_bram_generate p hn hf hs hstage ha hb hfloat rn sn bn hr hsy hbf
        exact Except.ok.inj (hg.symm.trans he)

/-- Full original stage runner for arbitrary optional samples and changing types. -/
theorem fftStageN_sync_bram_run (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) (ins : Array FSBStream) (T : ℕ) :
    nl.run ins T=fftStageNSyncBramStreams (fftStageNSyncBramResolved p) ins T := by
  rw [fftStageN_sync_bram_success p nl hn hf hs hstage ha hb hfloat hg,fsbRaw_run]

/-- Physical `sem` output without assumed child semantics. -/
theorem fftStageN_sync_bram_sem_of_success (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) (fuel : ℕ) (ins : Array FSBStream) (T : ℕ) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncBramStreams (fftStageNSyncBramResolved p) ins T := by
  rw [hg]
  exact fftStageN_sync_bram_run p nl hn hf hs hstage ha hb hfloat hg ins T

/-- Physical `out` at any port and cycle, including out-of-range ports. -/
theorem fftStageN_sync_bram_out (p : FftStageNP) (nl : Netlist FSN)
    (hn : p.nInputs≠0) (hf : p.FFTSize≠0) (hs : p.FFTStage≠0) (hstage : p.FFTStage≤p.FFTSize)
    (ha : p.async=false) (hb : fftStageNUsesBram p=true) (hfloat : p.floatingPoint=false)
    (hg : fftStageN p=.ok nl) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    nl.out inp fuel q t =
      ((fftStageNSyncBramStreams (fftStageNSyncBramResolved p) (fsbOutInputs inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_success p nl hn hf hs hstage ha hb hfloat hg,fsbRaw_out]

end Casper.Blocks
