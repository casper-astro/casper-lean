/- Actual optimized runner for the synchronous BRAM-backed delay drawing. -/
import CasperLean.Blocks.DelayBramProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW

def delayBramInputStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

def delayBramWriteStream (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun _ => some ⟨{w := 1, bool := true},1⟩

def delayBramCounterStream (D L T : ℕ) : Array (Option TV) :=
  ((countLimitedSem (delayBramBitwidth D) (D-L-1) false #[] T)[0]?).getD
    (Array.replicate (T+1) none)

/-- The RAM receives exactly the generated counter, input and constant streams.
This preserves the library's complete optional-sample behavior. -/
def delayBramSyncRunStream (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  ((spramSem (2 ^ delayBramBitwidth D) L false
    #[delayBramCounterStream D L T,delayBramInputStream ins T,delayBramWriteStream T] T)[0]?).getD
      (Array.replicate (T+1) none)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem delayBramSyncDrawing_run (D L : ℕ) (dsp : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayBramSyncDrawing D L dsp).run ins T = #[delayBramSyncRunStream D L ins T] := by
  have hf : ∀ (i : ℕ) (_h : i < 5), [false,false,false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,delayBramSyncDrawing,Netlist.driver,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,Prim.evalComb,
    List.range_succ,List.findIdx?_cons,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    delayBramSyncRunStream,delayBramCounterStream,delayBramInputStream,delayBramWriteStream,
    Fixed.fit,Fixed.lo,Fixed.hi,Fixed.toBits]

/-- Full stream semantics of the actual successful generator for arbitrary inputs. -/
theorem delayBramSync_sem (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (delayBram (delayBramSyncParams D L dsp)) ins T =
      #[delayBramSyncRunStream D L ins T] := by
  rw [delayBramSync_generate D L dsp hD]
  exact delayBramSyncDrawing_run D L dsp ins T

end Casper.Blocks
