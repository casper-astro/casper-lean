/- Optional, type-preserving candidate trace for the actual sync-delay feedback. -/
import CasperLean.Blocks.SyncDelayRunReplay
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def sdrCounterPrim (D : ℕ) : Prim :=
  .counter {w:=syncBitWidth D,up:=false,load:=true,en:=true}

def sdrConst (D k : ℕ) : Option TV := ((sdrPrims D)[k]?.getD (.inport 0)).evalComb []

def sdrRelation (_D : ℕ) (op : String) (a b : Option TV) : Option TV := do
  let x ← a
  let y ← b
  (Prim.relational op 0).evalComb [x,y]

def sdrFeedbackLogical (D : ℕ) (x cnt : Option TV) : Option TV := do
  let a ← x
  let b ← sdrRelation D "a!=b" cnt (sdrConst D 2)
  (Prim.logical .or 2 0).evalComb [a,b]

def sdrCountTrace (D : ℕ) (x : ℕ → Option TV) : ℕ → Option TV
  | 0 => (sdrCounterPrim D).initState []
  | t+1 =>
    let prev := sdrCountTrace D x t
    (sdrCounterPrim D).stepState prev [x t,sdrConst D 3,sdrFeedbackLogical D (x t) prev]

def sdrRelTrace (D : ℕ) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  sdrRelation D "a=b" (sdrConst D 1) (sdrCountTrace D x t)

def sdrRel1Trace (D : ℕ) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  sdrRelation D "a!=b" (sdrCountTrace D x t) (sdrConst D 2)

def sdrLogicalTrace (D : ℕ) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  sdrFeedbackLogical D (x t) (sdrCountTrace D x t)

def sdrMuxTrace (D : ℕ) (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let sel ← sdrConst D 4
  let inp ← x t
  let rel ← sdrRelTrace D x t
  (Prim.mux 2 0).evalComb [sel,inp,rel]

/-- The outer `some` records that a cycle was executed, even when the value is missing. -/
def sdrPast (T t : ℕ) (f : ℕ → Option TV) : Array (Option (Option TV)) :=
  (Array.range (T+1)).map fun k => if k<t then some (f k) else none

@[simp] theorem sdrPast_size (T t : ℕ) (f : ℕ → Option TV) : (sdrPast T t f).size=T+1 := by
  simp [sdrPast]

theorem sdrPast_get (T t k : ℕ) (f : ℕ → Option TV) (hk : k≤T) :
    (sdrPast T t f)[k]! = if k<t then some (f k) else none := by
  simp [sdrPast,show k<T+1 by omega]

theorem sdrPast_set (T t : ℕ) (f : ℕ → Option TV) (ht : t≤T) :
    (sdrPast T t f).set! t (some (f t)) = sdrPast T (t+1) f := by
  apply Array.ext
  · simp
  · intro k hk hk'
    rw [← getElem!_pos ((sdrPast T t f).set! t (some (f t))) k hk,
      ← getElem!_pos (sdrPast T (t+1) f) k hk']
    have hk0 : k≤T := by simpa using hk'
    by_cases he : t=k
    · subst k
      rw [Array.getElem!_set!_self _ _ _ (by simp; omega),sdrPast_get T (t+1) t f ht]
      simp
    · rw [Array.getElem!_set!_ne _ _ _ _ he,sdrPast_get T t k f hk0,sdrPast_get T (t+1) k f hk0]
      have hiff : k<t+1 ↔ k<t := by omega
      simp [hiff]

@[simp] theorem sdrPast_zero (T : ℕ) (f : ℕ → Option TV) :
    sdrPast T 0 f = Array.replicate (T+1) none := by
  unfold sdrPast
  simp only [Nat.not_lt_zero,↓reduceIte]
  change (Array.range (T+1)).map (Function.const _ none) = _
  rw [Array.map_const]
  simp

/-- Feedback storage after precisely `t` input cycles have been replayed. -/
def sdrExpected (D : ℕ) (x : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[z],#[sdrPast T t (sdrCountTrace D x)],
    #[sdrPast T t (sdrLogicalTrace D x)],#[sdrPast T t (sdrMuxTrace D x)],
    #[sdrPast T t (sdrRelTrace D x)],#[sdrPast T t (sdrRel1Trace D x)],
    #[sdrPast T t (sdrMuxTrace D x)],#[z],#[z]]

/-- At time zero all original residual slots are uncomputed. -/
theorem sdrExpected_initial (D : ℕ) (x : ℕ → Option TV) (T : ℕ) :
    sdrInitialTrace 13 (runPrim (syncDelayDrawing D)) T = sdrExpected D x T 0 := by
  simp [sdrInitialTrace,sdr_prim,sdrPrims,sdrExpected,Prim.outPorts,List.range_succ]

end Casper.Blocks
