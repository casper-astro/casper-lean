/- Discharge both reorder initializers from the actual source map vectors. -/
import CasperLean.Blocks.BiplexCplxUnscramblerOrder
import CasperLean.Blocks.ReorderSourceOrder1
import CasperLean.Blocks.BiplexCplxUnscramblerRunProofs

namespace Casper.Blocks
open Casper.HW

/-- The real child drawing selected by the original compute_order result. -/
def bcuReorderDrawing (p : BiplexCplxUnscramblerP) (swap : Bool) : Netlist ReorderV :=
  if swap=false ∧ p.FFTSize≤2 then
    reorderSyncO1Raw (bcuMap p swap) (bcuMapLatency p) p.bramLatency 0
  else reorderSyncO2Raw (bcuMap p swap) (bcuMapLatency p) p.bramLatency 0 (bcuBramMap p)

/-- Both original reorder initializers succeed for every positive FFT size.
The identity-map branch is retained rather than assuming every map has order two. -/
theorem bcuReorder_generate (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0 < p.FFTSize) :
    reorder (bcuReorderParams p swap)=.ok (bcuReorderDrawing p swap) := by
  have hN : 2≤(bcuMap p swap).length := by
    rw [bcuMap_length p swap hn]
    exact le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by omega) hn)
  have hpow : 2^(Nat.log2 ((bcuMap p swap).length-1)+1)=(bcuMap p swap).length := by
    rw [bcuMap_address_width p swap hn,bcuMap_length p swap hn]
  have ho := bcuMap_computeOrder p swap hn
  change reorder (reorderSyncParams (bcuMap p swap) (bcuMapLatency p) p.bramLatency 0 (bcuBramMap p))=_
  unfold bcuReorderDrawing
  split_ifs with h
  · exact reorderSyncO1_generate _ _ _ _ _ hN hpow (by simpa only [ite_eq_left h] using ho)
  · exact reorderSyncO2_generate _ _ _ _ _ hN hpow (by simpa only [ite_eq_right h] using ho)

/-- The parent generator succeeds from its source masks, without child-success assumptions. -/
theorem biplexCplxUnscrambler_generate_nonzero (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) :
    biplexCplxUnscrambler p=.ok (biplexCplxUnscramblerRaw p) :=
  biplexCplxUnscrambler_generate p hn _ _
    (bcuReorder_generate p false hn) (bcuReorder_generate p true hn)

/-- Original parent execution with all map/order/generator obligations discharged.
This is still an exact runner theorem, not yet a typed permutation contract. -/
theorem biplexCplxUnscrambler_sem_nonzero (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) :
    Netlist.sem fuel (biplexCplxUnscrambler p) ins T=bcurOutputs p ins T := by
  rw [biplexCplxUnscrambler_generate_nonzero p hn]
  exact biplexCplxUnscramblerRaw_run p ins T

/-- Exact output count, with source initializer success derived internally. -/
theorem biplexCplxUnscrambler_sem_size_nonzero (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (fuel : ℕ) (ins : Array BcuStream) (T : ℕ) :
    (Netlist.sem fuel (biplexCplxUnscrambler p) ins T).size=if p.async then 4 else 3 := by
  rw [biplexCplxUnscrambler_sem_nonzero p hn]
  cases ha : p.async <;> simp [bcurOutputs,ha]

end Casper.Blocks
