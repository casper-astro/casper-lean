import CasperLean.Blocks.DelaySlrComplete
import CasperLean.Blocks.CToRiComplete
import CasperLean.Blocks.RiToCComplete

namespace Casper.Blocks
open Casper.HW

structure DelayComplexP where
  delay : ℕ
  nBits : ℕ
  binPt : ℤ
  useBram : Bool
  bramLatency : ℕ
  deriving Repr

inductive DelayComplexV | din | split | realDelay | imagDelay | join | dout
  deriving DecidableEq, Repr

/-- Exact resolved child selection; no hypothetical bus_delay implementation. -/
def delayComplexChild (p : DelayComplexP) : Except String (Netlist DelayBramV) ⊕ Netlist DelaySlrV :=
  if p.useBram then .inl (delayBram (delayBramSyncParams p.delay p.bramLatency false))
  else .inr (delaySlrSync p.delay)

def delayComplexChildSem (p : DelayComplexP) :
    Array (Array (Option TV)) → ℕ → Array (Array (Option TV)) :=
  match delayComplexChild p with
  | .inl g => Netlist.sem 64 g
  | .inr g => fun ins T => g.run ins T

def delayComplexChildPrim (p : DelayComplexP) : Prim :=
  .lib (if p.useBram then "casper_library_delays/delay_bram" else "casper_library_delays/delay_slr")
    ([("DelayLen",toString p.delay)] ++
      if p.useBram then [("bram_latency",toString p.bramLatency)] else []) 1 1
    (delayComplexChildSem p)

/-- Six preserved parent nodes and six wires from delays.slx/system_107.xml;
the init callback replaces the two real-storage children, and reconfigures c_to_ri. -/
def delayComplexDrawing (p : DelayComplexP) : Netlist DelayComplexV :=
  Netlist.mk
    [(.din,.inport 1),
     (.split,.lib "casper_library_misc/c_to_ri"
       [("n_bits",toString p.nBits),("bin_pt",toString p.binPt)] 1 2
       (Netlist.sem 64 (.ok (cToRiFull p.nBits p.binPt)))),
     (.realDelay,delayComplexChildPrim p),(.imagDelay,delayComplexChildPrim p),
     (.join,.lib "casper_library_misc/ri_to_c" [] 2 1 (Netlist.sem 64 (.ok riToC))),
     (.dout,.outport 1)]
    [⟨.din,1,.split,1⟩,⟨.split,1,.realDelay,1⟩,⟨.split,2,.imagDelay,1⟩,
     ⟨.realDelay,1,.join,1⟩,⟨.imagDelay,1,.join,2⟩,⟨.join,1,.dout,1⟩]
    (fun v => match v with
      | .din => "In1" | .split => "c_to_ri" | .realDelay => "delay1"
      | .imagDelay => "delay2" | .join => "ri_to_c" | .dout => "Out1")

/-- BRAM's actual init error is preserved. Zero is a successful empty-child state. -/
def delayComplex (p : DelayComplexP) : Except String (Netlist DelayComplexV) :=
  if p.useBram ∧ p.delay ≠ 0 ∧ p.delay ≤ p.bramLatency+1 then
    .error "delay_bram_init: delay value must be greater than BRAM Latency + 1"
  else .ok (delayComplexDrawing p)

def DelayComplexValid (p : DelayComplexP) : Prop :=
  p.useBram = true → p.delay = 0 ∨ p.bramLatency+1 < p.delay

theorem delayComplex_generate (p : DelayComplexP) (hp : DelayComplexValid p) :
    delayComplex p = .ok (delayComplexDrawing p) := by
  simp only [delayComplex]
  split
  · rename_i h
    rcases h with ⟨hb,hn,hle⟩
    rcases hp hb with hz|hgt <;> omega
  · rfl

def dcNone (T : ℕ) : Array (Option TV) := Array.replicate (T+1) none

def dcInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

def dcSplit (p : DelayComplexP) (ins : Array (Array (Option TV))) (T : ℕ) :=
  Netlist.sem 64 (.ok (cToRiFull p.nBits p.binPt)) #[dcInput ins T] T

def dcPart (p : DelayComplexP) (ins : Array (Array (Option TV))) (T k : ℕ) :=
  (dcSplit p ins T)[k]?.getD (dcNone T)

def dcDelay (p : DelayComplexP) (ins : Array (Array (Option TV))) (T k : ℕ) :=
  (delayComplexChildSem p #[dcPart p ins T k] T)[0]?.getD (dcNone T)

def dcJoin (p : DelayComplexP) (ins : Array (Array (Option TV))) (T : ℕ) :=
  Netlist.sem 64 (.ok riToC) #[dcDelay p ins T 0,dcDelay p ins T 1] T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem delayComplex_run (p : DelayComplexP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayComplexDrawing p).run ins T = #[(dcJoin p ins T)[0]?.getD (dcNone T)] := by
  unfold dcJoin dcDelay dcPart dcSplit delayComplexDrawing delayComplexChildPrim
  generalize hs : Netlist.sem 64 (.ok (cToRiFull p.nBits p.binPt)) = splitSem
  generalize hd : delayComplexChildSem p = storeSem
  generalize hj : Netlist.sem 64 (.ok riToC) = joinSem
  have hf : ∀ (i : ℕ) (h : i < 6), [false,false,false,false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,delayComplexDrawing,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,dcJoin,dcDelay,dcPart,dcSplit,
    dcInput,dcNone,delayComplexChildPrim]

end Casper.Blocks
