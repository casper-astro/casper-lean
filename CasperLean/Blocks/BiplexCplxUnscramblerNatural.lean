/- Physical natural-bin permutation of the actual generated unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerOrder2Values

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.FFT

/-- Actual generated physical output in the source two-map permutation,
with all reorder data/control refinements discharged from physical inputs. -/
theorem biplexCplxUnscrambler_sem_frame (p : BiplexCplxUnscramblerP)
    (hn : 3 ≤ p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (q : Bool) (ht : bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,biplexUnscramblePure (p.FFTSize-1) (bcuInputFrame p t0 frame x y) j.val q⟩ := by
  exact biplexCplxUnscrambler_sem_frame_of_reorder p hn ha he fuel ins T t0 frame j ty x y hs
    (fun s hst => bcurReorder_o2_data_hw p false (by omega) (by omega) ha he
      ins T t0 ty x y hs hx hy s hst)
    (fun s hst => bcurReorder_o2_data_hw p true (by omega) (by simp) ha he
      ins T t0 ty x y hs hx hy s hst) q ht

/-- Natural frequency-bin/polarization source indexing of the actual generated
unscrambler. The only stream premises are physical input prefixes. -/
theorem biplexCplxUnscrambler_sem_index (p : BiplexCplxUnscramblerP)
    (hn : 3 ≤ p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (ty : Ty) (x y : ℕ → ℕ)
    (hs : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (q : Bool) (ht : bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val ≤ T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[if q then 1 else 0]?.bind
      (·[bcuOutputFrameStart p t0+frame*2^p.FFTSize+j.val]?)).getD none=
      some ⟨ty,bcuInputFrame p t0 frame x y
        (2^(p.FFTSize-1)*(if q then 1 else 0)+reverseBits (p.FFTSize-1)
          (j.val%2^(p.FFTSize-1))) (j.val/2^(p.FFTSize-1))⟩ := by
  rw [biplexCplxUnscrambler_sem_frame p hn ha he fuel ins T t0 frame j ty x y hs hx hy q ht,
    biplexUnscramblePure_index (p.FFTSize-1) _ j.val
      (by simpa only [show p.FFTSize-1+1=p.FFTSize by omega] using j.isLt)]

end Casper.Blocks
