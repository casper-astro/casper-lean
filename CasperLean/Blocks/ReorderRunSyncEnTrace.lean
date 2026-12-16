/- Candidate optional trace for the enabled sync-delay feedback cycle. -/
import CasperLean.Blocks.ReorderRunSyncEnFeedback
import CasperLean.Blocks.SyncDelayRunTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rseStageSync (ins : Array SDRStream) (T t : ℕ) : Option TV :=
  (rseInput ins T 0)[t]?.getD none
def rseStageEnable (ins : Array SDRStream) (T t : ℕ) : Option TV :=
  (rseInput ins T 1)[t]?.getD none

def rseConst (D k : ℕ) : Option TV := ((rsePrims D)[k]?.getD (.inport 0)).evalComb []
def rseCounterPrim (D : ℕ) : Prim :=
  .counter {w:=syncBitWidth D,up:=false,load:=true,en:=true}

def rseRelation (op : String) (a b : Option TV) : Option TV := do
  let x ← a
  let y ← b
  (Prim.relational op 0).evalComb [x,y]

def rseFeedbackLogical2 (D : ℕ) (x e cnt : Option TV) : Option TV :=
  let rel1 := rseRelation "a!=b" cnt (rseConst D 3)
  let logical := do
    let a ← x
    let b ← rel1
    (Prim.logical .or 2 0).evalComb [a,b]
  let logical1 := do
    let a ← logical
    let b ← e
    (Prim.logical .and 2 0).evalComb [a,b]
  do
    let a ← x
    let b ← logical1
    (Prim.logical .or 2 0).evalComb [a,b]

def rseCountTrace (D : ℕ) (x e : ℕ → Option TV) : ℕ → Option TV
  | 0 => (rseCounterPrim D).initState []
  | t+1 =>
    let prev := rseCountTrace D x e t
    (rseCounterPrim D).stepState prev [x t,rseConst D 4,
      rseFeedbackLogical2 D (x t) (e t) prev]

def rseRel1Trace (D : ℕ) (x e : ℕ → Option TV) (t : ℕ) : Option TV :=
  rseRelation "a!=b" (rseCountTrace D x e t) (rseConst D 3)
def rseLogicalTrace (D : ℕ) (x e : ℕ → Option TV) (t : ℕ) : Option TV := do
  let a ← x t
  let b ← rseRel1Trace D x e t
  (Prim.logical .or 2 0).evalComb [a,b]
def rseLogical1Trace (D : ℕ) (x e : ℕ → Option TV) (t : ℕ) : Option TV := do
  let a ← rseLogicalTrace D x e t
  let b ← e t
  (Prim.logical .and 2 0).evalComb [a,b]
def rseLogical2Trace (D : ℕ) (x e : ℕ → Option TV) (t : ℕ) : Option TV := do
  let a ← x t
  let b ← rseLogical1Trace D x e t
  (Prim.logical .or 2 0).evalComb [a,b]

def rseRelTrace (D : ℕ) (x e : ℕ → Option TV) (t : ℕ) : Option TV :=
  rseRelation "a=b" (rseConst D 2) (rseCountTrace D x e t)

def rseMuxTrace (D : ℕ) (x e : ℕ → Option TV) (t : ℕ) : Option TV := do
  let sel ← rseConst D 5
  let inp ← x t
  let rel ← rseRelTrace D x e t
  (Prim.mux 2 0).evalComb [sel,inp,rel]

def rseExpected (D : ℕ) (x e : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[z],#[z],
    #[sdrPast T t (rseCountTrace D x e)],
    #[sdrPast T t (rseLogicalTrace D x e)],
    #[sdrPast T t (rseLogical1Trace D x e)],
    #[sdrPast T t (rseLogical2Trace D x e)],
    #[sdrPast T t (rseMuxTrace D x e)],
    #[sdrPast T t (rseRelTrace D x e)],
    #[sdrPast T t (rseRel1Trace D x e)],
    #[sdrPast T t (rseMuxTrace D x e)],#[z],#[z],#[z]]

def rseIntermediate (D : ℕ) (x e : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[z],#[z],
    #[sdrPast T (t+1) (rseCountTrace D x e)],
    #[sdrPast T t (rseLogicalTrace D x e)],
    #[sdrPast T t (rseLogical1Trace D x e)],
    #[sdrPast T t (rseLogical2Trace D x e)],
    #[sdrPast T t (rseMuxTrace D x e)],
    #[sdrPast T (t+1) (rseRelTrace D x e)],
    #[sdrPast T (t+1) (rseRel1Trace D x e)],
    #[sdrPast T t (rseMuxTrace D x e)],#[z],#[z],#[z]]

theorem rseExpected_initial (D : ℕ) (x e : ℕ → Option TV) (T : ℕ) :
    sdrInitialTrace 17 (runPrim (syncDelayEnDrawing D)) T=rseExpected D x e T 0 := by
  simp [sdrInitialTrace,rse_prim,rsePrims,rseExpected,sdrPast_zero,
    Prim.outPorts,List.range_succ]

theorem rseStart_sample (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T)
    (k : ℕ) (hk : k<6) :
    ((((rseStart D ins T)[k]!).bind (·[0]?)).getD (Array.replicate (T+1) none)).getD t none =
      if k=0 then rseStageSync ins T t
      else if k=1 then rseStageEnable ins T t else rseConst D k := by
  interval_cases k <;>
    simp [rseStart,rsePrims,rseStageSync,rseStageEnable,rseInput,rseConst,
      runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega]

end Casper.Blocks
