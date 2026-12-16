/- The exact all-cycle reorder data streams at recovered frame clocks. -/
import CasperLean.Blocks.BiplexCplxUnscramblerDataPrefix

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Both actual order-two children carry the source first-barrel permutation
at the same output clock for every post-marker frame, even if their early
sync/data and initialized RAM histories are arbitrary. -/
theorem bcuHistoryReorderData_frame (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 3≤p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (marker : ℕ) (hr : ∀ s, marker ≤ s → s ≤ T → rst s=syncImpulse marker s)
    (frame : ℕ) (j : Fin (2^p.FFTSize))
    (ht : bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val≤T) :
    bcuHistoryReorderData p (by omega) second ty rst x y
      (bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val)=
      biplexUnscrambleFirst (p.FFTSize-1) (bcuInputFrame p marker frame x y)
        (biplexReorderIndex (p.FFTSize-1) second j.val) second := by
  have ho : ¬(second=false ∧ p.FFTSize≤2) := by omega
  have hlat : bcuReorderValidDelay p second=bcuReorderValidDelay p false := by
    rw [bcuReorderValidDelay_large p hn second,bcuReorderValidDelay_large p hn false]
  have htime : bcuReorderMarker p marker+1+frame*2^p.FFTSize+j.val=
      (marker+1)+1+((frame+1)*2^p.FFTSize+j.val)+bcuReorderValidDelay p second := by
    rw [hlat]
    simp only [bcuReorderMarker,Nat.add_mul,Nat.one_mul]
    omega
  have hv := bcurReorder_o2_data_prefix p second (by omega) ho ha he ins T ty rst x y hs hx hy _ ht
  rw [htime] at hv
  have hf := bcurReorder_o2_frame_history p second (by omega) ho ha he ins T ty rst x y hs hx hy
    marker hr frame j (by simpa [←htime] using ht)
  have heq := Option.some.inj (hv.symm.trans hf)
  rw [htime]
  exact congrArg TV.bits heq

end Casper.Blocks
