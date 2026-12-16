/- Exact source half-cycle address translator when each packed function is its own lookup. -/
import CasperLean.Blocks.CosinRunHalfValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Both packed functions have zero function offset, but still use the real quadrant/sign path. -/
theorem cosinRunPackedHalfAddress_generate (p : CosinP) (f : String)
    (hf : f="cos" ∨ f="-sin") (hb : 2≤p.tableBits) :
    addConvert p (p.tableBits+1) p.tableBits p.tableBits f f = .ok (cosinRunHalfRaw p false) := by
  have h1 : p.tableBits+1-p.tableBits=1 := by omega
  have h2 : p.tableBits+1-2=p.tableBits-1 := by omega
  rcases hf with rfl | rfl <;>
    simp [addConvert,quadIdx,h1,h2,cosinRunHalfRaw,cosinRunHalfNodes,
      cosinRunHalfPrims,cosinRunHalfWires,cosinRunAddressLatency,pure,Except.pure] <;> decide

theorem cosinRunPackedHalfAddress_sem (p : CosinP) (f : String)
    (hf : f="cos" ∨ f="-sin") (hb : 2≤p.tableBits)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (addConvert p (p.tableBits+1) p.tableBits p.tableBits f f) ins T =
      cosinRunHalfStreams p false ins T := by
  rw [cosinRunPackedHalfAddress_generate p f hf hb]
  exact cosinRunHalfRaw_run p false ins T

end Casper.Blocks
