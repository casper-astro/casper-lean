/- Actual read-before-write state trace for each source RAM bank. -/
import CasperLean.Blocks.BusSinglePortRamZeroValues
import CasperLean.Blocks.BusSinglePortRamZeroRunProofs
import CasperLean.Blocks.SpramProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The actual bank input array, in address, data, write-enable, optional
read-enable order. The source's modulo control routing is in `busSpramZeroBramInputs`. -/
def busSpramZeroBankInputArray (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i : ℕ) : Array BszStream :=
  (busSpramZeroBramInputs p word ins T i).toArray

/-- The existing scalar RAM recurrence specialized to the actual bank wires.
It starts with all-zero memory, reads before writing, and retains enable stalls. -/
def busSpramZeroBankState (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i n : ℕ) : Array ℕ × Option TV :=
  spramState p.depth p.async (busSpramZeroBankInputArray p word ins T i) n

/-- Exact bank output on every finite cycle, including missing inputs, stalls,
read-before-write, and the primitive's read pipeline. -/
theorem busSpramZeroBank_trace (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T i t : ℕ) (ht : t≤T) :
    (busSpramZeroPort T (busSpramZeroBram p word ins T i) 1)[t]?.getD none =
      servicedOutput p.bramLatency
        (some ⟨spramInitialTy (busSpramZeroBankInputArray p word ins T i),0⟩)
        (fun s => (busSpramZeroBankState p word ins T i (s+1)).2)
        (spramEnabled p.async (busSpramZeroBankInputArray p word ins T i)) t := by
  rw [busSpramZeroPort_sample _ T 0 t]
  change ((runBlockStreams ins T (busSpramZeroRam p)
    (busSpramZeroBramInputs p word ins T i))[0]?.bind (·[t]?)).getD none = _
  simp only [busSpramZeroRam]
  rw [run_lib_sample]
  exact spramSem_trace_value p.depth p.bramLatency T t p.async
      (busSpramZeroBankInputArray p word ins T i) ht
  all_goals omega

end Casper.Blocks
