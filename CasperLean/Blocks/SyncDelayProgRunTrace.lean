/- Optional execution trace of the original programmable counter feedback. -/
import CasperLean.Blocks.SyncDelayProgRunFeedback
import CasperLean.Blocks.SyncDelayRunTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdpCounterPrim (w : ℕ) : Prim :=
  .counter {w:=w,up:=false,load:=true,en:=true}

def sdpConst (w k : ℕ) : Option TV := ((sdpPrims w)[k]?.getD (.inport 0)).evalComb []

def sdpRelation (op : String) (a b : Option TV) : Option TV := do
  let x ← a
  let y ← b
  (Prim.relational op 0).evalComb [x,y]

def sdpFeedbackLogical (w : ℕ) (x cnt : Option TV) : Option TV := do
  let a ← x
  let b ← sdpRelation "a!=b" cnt (sdpConst w 3)
  (Prim.logical .or 2 0).evalComb [a,b]

/-- Actual pre-update counter state. Loads come from the second physical input,
including its optional presence and decoded type; no fixed delay is substituted. -/
def sdpCountTrace (w : ℕ) (x d : ℕ → Option TV) : ℕ → Option TV
  | 0 => (sdpCounterPrim w).initState []
  | t+1 =>
    let prev := sdpCountTrace w x d t
    (sdpCounterPrim w).stepState prev [x t,d t,sdpFeedbackLogical w (x t) prev]

def sdpRelTrace (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) : Option TV :=
  sdpRelation "a=b" (sdpConst w 2) (sdpCountTrace w x d t)

def sdpRel1Trace (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) : Option TV :=
  sdpRelation "a!=b" (sdpCountTrace w x d t) (sdpConst w 3)

def sdpLogicalTrace (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) : Option TV :=
  sdpFeedbackLogical w (x t) (sdpCountTrace w x d t)

def sdpStageSync (ins : Array SDRStream) (T t : ℕ) : Option TV :=
  (sdpInput ins T 0)[t]?.getD none

def sdpStageDelay (ins : Array SDRStream) (T t : ℕ) : Option TV :=
  (sdpInput ins T 1)[t]?.getD none

def sdpExpected (w : ℕ) (x d : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[sdrPast T t (sdpCountTrace w x d)],
    #[sdrPast T t (sdpLogicalTrace w x d)],#[sdrPast T t (sdpRelTrace w x d)],
    #[sdrPast T t (sdpRel1Trace w x d)],#[sdrPast T t (sdpRelTrace w x d)]]

/-- First replay scan computes the counter, comparisons and output; only the
OR feeding the next counter step waits for the second scan. -/
def sdpIntermediate (w : ℕ) (x d : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[sdrPast T (t+1) (sdpCountTrace w x d)],
    #[sdrPast T t (sdpLogicalTrace w x d)],#[sdrPast T (t+1) (sdpRelTrace w x d)],
    #[sdrPast T (t+1) (sdpRel1Trace w x d)],#[sdrPast T (t+1) (sdpRelTrace w x d)]]

theorem sdpExpected_initial (w : ℕ) (x d : ℕ → Option TV) (T : ℕ) :
    sdrInitialTrace 9 (runPrim (syncDelayProgDrawing w)) T = sdpExpected w x d T 0 := by
  simp [sdrInitialTrace,sdp_prim,sdpPrims,sdpExpected,Prim.outPorts,List.range_succ]

theorem sdpStart_sample (w : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T)
    (k : ℕ) (hk : k<4) :
    ((((sdpStart w ins T)[k]!).bind (·[0]?)).getD (Array.replicate (T+1) none)).getD t none =
      if k=0 then sdpStageSync ins T t
      else if k=1 then sdpStageDelay ins T t else sdpConst w k := by
  interval_cases k <;>
    simp [sdpStart,sdpPrims,sdpStageSync,sdpStageDelay,sdpInput,sdpConst,
      runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega]

end Casper.Blocks
