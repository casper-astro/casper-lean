/- Optional, type-preserving candidate trace for the actual sync-delay feedback. -/
import CasperLean.Blocks.SyncDelayEnCompleteFeedback
import CasperLean.Blocks.SyncDelayRunTrace
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def sdeCounterPrim (D : ℕ) : Prim :=
  .counter {w:=syncBitWidth D,up:=false,load:=true,en:=true}

def sdeConst (D k : ℕ) : Option TV := ((sdePrims D)[k]?.getD (.inport 0)).evalComb []

def sdeRelation (_D : ℕ) (op : String) (a b : Option TV) : Option TV := do
  let x ← a
  let y ← b
  (Prim.relational op 0).evalComb [x,y]

def sdeFeedbackLogical (D : ℕ) (x cnt : Option TV) : Option TV := do
  let a ← x
  let b ← sdeRelation D "a!=b" cnt (sdeConst D 3)
  (Prim.logical .or 2 0).evalComb [a,b]

def sdeAndLogical (D : ℕ) (x en cnt : Option TV) : Option TV := do
  let a ← sdeFeedbackLogical D x cnt
  let b ← en
  (Prim.logical .and 2 0).evalComb [a,b]
def sdeEnableLogical (D : ℕ) (x en cnt : Option TV) : Option TV := do
  let a ← x
  let b ← sdeAndLogical D x en cnt
  (Prim.logical .or 2 0).evalComb [a,b]

def sdeCountTrace (D : ℕ) (x : ℕ → Option TV × Option TV) : ℕ → Option TV
  | 0 => (sdeCounterPrim D).initState []
  | t+1 =>
    let prev := sdeCountTrace D x t
    (sdeCounterPrim D).stepState prev [(x t).1,sdeConst D 4,sdeEnableLogical D (x t).1 (x t).2 prev]

def sdeRelTrace (D : ℕ) (x : ℕ → Option TV × Option TV) (t : ℕ) : Option TV :=
  sdeRelation D "a=b" (sdeConst D 2) (sdeCountTrace D x t)

def sdeRel1Trace (D : ℕ) (x : ℕ → Option TV × Option TV) (t : ℕ) : Option TV :=
  sdeRelation D "a!=b" (sdeCountTrace D x t) (sdeConst D 3)

def sdeLogicalTrace (D : ℕ) (x : ℕ → Option TV × Option TV) (t : ℕ) : Option TV :=
  sdeFeedbackLogical D (x t).1 (sdeCountTrace D x t)

def sdeAndTrace (D : ℕ) (x : ℕ → Option TV × Option TV) (t : ℕ) : Option TV :=
  sdeAndLogical D (x t).1 (x t).2 (sdeCountTrace D x t)
def sdeEnableTrace (D : ℕ) (x : ℕ → Option TV × Option TV) (t : ℕ) : Option TV :=
  sdeEnableLogical D (x t).1 (x t).2 (sdeCountTrace D x t)

def sdeMuxTrace (D : ℕ) (x : ℕ → Option TV × Option TV) (t : ℕ) : Option TV := do
  let sel ← sdeConst D 5
  let inp ← (x t).1
  let rel ← sdeRelTrace D x t
  (Prim.mux 2 0).evalComb [sel,inp,rel]

/-- Feedback storage after precisely t sampled clock cycles. -/
def sdeExpected (D : ℕ) (x : ℕ → Option TV × Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[z],#[z],#[sdrPast T t (sdeCountTrace D x)],
    #[sdrPast T t (sdeLogicalTrace D x)],#[sdrPast T t (sdeAndTrace D x)],
    #[sdrPast T t (sdeEnableTrace D x)],#[sdrPast T t (sdeMuxTrace D x)],
    #[sdrPast T t (sdeRelTrace D x)],#[sdrPast T t (sdeRel1Trace D x)],
    #[sdrPast T t (sdeMuxTrace D x)],#[z],#[z],#[z]]
theorem sdeExpected_initial (D : ℕ) (x : ℕ → Option TV × Option TV) (T : ℕ) :
    sdrInitialTrace 17 (runPrim (SyncEn.syncDelayEnDrawing D)) T = sdeExpected D x T 0 := by
  simp [sdrInitialTrace,sde_prim,sdePrims,sdeExpected,Prim.outPorts,List.range_succ]
end Casper.Blocks
