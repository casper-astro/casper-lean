/- Exact valid streams at both actual reorder children of the unscrambler. -/
import CasperLean.Blocks.BiplexCplxUnscramblerFinalValues
import CasperLean.Blocks.ReorderRunControlValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The identity-map source branch has one extra input register. -/
def bcuReorderValidDelay (p : BiplexCplxUnscramblerP) (second : Bool) : ℕ :=
  bcuMapLatency p+(if second=false ∧ p.FFTSize ≤ 2 then 2 else 1)+p.bramLatency

def bcuReorderEnableTy (p : BiplexCplxUnscramblerP) (tyE : Ty) : Ty :=
  if p.async then tyE else {w:=1,bool:=true}

/-- The actual first-barrel valid or the effective synchronous source Constant. -/
def bcuReorderEnableBits (p : BiplexCplxUnscramblerP) (en : ℕ → Bool) (t : ℕ) : ℕ :=
  if p.async then delayed 1 0 (fun s => if en s then 1 else 0) t
  else if p.syncEnableDefault then 1 else 0

/-- The unspecified source Constant mask is retained as its effective parameter. -/
theorem bcurEnableConst_value (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurEnableConst p ins T) T 0)[t]?.getD none=
      some ⟨{w:=1,bool:=true},if p.syncEnableDefault then 1 else 0⟩ := by
  cases hd : p.syncEnableDefault <;>
    norm_num [bcurEnableConst,bcurAt,runBlockStreams,bcuEnableConstant,hd,
      Prim.stateful,Prim.latency,Prim.evalComb,fit,lo,hi,toBits,show t < T+1 by omega]

/-- The actual enable input supplied to either reorder child. -/
theorem bcurReorder_enable_value (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (tyE : Ty) (en : ℕ → Bool)
    (he : p.async=true → ∀ s ≤ T,
      (ins[3]?.bind (·[s]?)).getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (t : ℕ) (ht : t ≤ T) :
    (if p.async then bcurAt (bcurBarrel0 p ins T) T 3
      else bcurAt (bcurEnableConst p ins T) T 0)[t]?.getD none=
      some ⟨bcuReorderEnableTy p tyE,bcuReorderEnableBits p en t⟩ := by
  cases ha : p.async
  · simpa [ha,bcuReorderEnableTy,bcuReorderEnableBits] using bcurEnableConst_value p ins T t ht
  · simpa [ha,bcuReorderEnableTy,bcuReorderEnableBits] using
      bcurBarrel0_valid p ha ins T tyE (fun s => if en s then 1 else 0) (he ha) t ht

/-- Both actual reorder initializers report the exact selected valid latency. -/
theorem bcuReorder_sem_valid_value (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0 < p.FFTSize) (fuel : ℕ) (ins : Array BcuStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((Netlist.sem fuel (reorder (bcuReorderParams p second)) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (bcuReorderValidDelay p second) 0 x t⟩ := by
  rw [bcuReorder_sem p second hn]
  unfold bcuReorderOutputs bcuReorderValidDelay
  split_ifs with h
  · simpa [reorderRunAt,reorderO1Outputs] using
      reorderO1_valid_value (bcuMap p second) (bcuMapLatency p) p.bramLatency 0 ins T ty x hx t ht
  · simpa [reorderRunAt,reorderO2Outputs] using
      reorderO2_valid_value (bcuMap p second) (bcuMapLatency p) p.bramLatency 0
        (bcuBramMap p) ins T ty x hx t ht

/-- Exact valid samples of the two real nested reorders, including startup. -/
theorem bcurReorder_valid_value (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0 < p.FFTSize) (ins : Array BcuStream) (T : ℕ) (tyE : Ty) (en : ℕ → Bool)
    (he : p.async=true → ∀ s ≤ T,
      (ins[3]?.bind (·[s]?)).getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurReorder p ins T second) T 1)[t]?.getD none=
      some ⟨bcuReorderEnableTy p tyE,
        delayed (bcuReorderValidDelay p second) 0 (bcuReorderEnableBits p en) t⟩ := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorder_sem_valid_value p second hn 64 _ T (bcuReorderEnableTy p tyE)
    (bcuReorderEnableBits p en) _ t ht
  intro s hs
  simpa using bcurReorder_enable_value p ins T tyE en he s hs

/-- At FFTSize at least three, both actual maps select the order-two latency. -/
theorem bcuReorderValidDelay_large (p : BiplexCplxUnscramblerP) (hn : 3 ≤ p.FFTSize)
    (second : Bool) :
    bcuReorderValidDelay p second=bcuMapLatency p+1+p.bramLatency := by
  simp [bcuReorderValidDelay,show ¬p.FFTSize ≤ 2 by omega]

/-- The small identity-map branch has a genuinely different valid register chain. -/
theorem bcuReorderValidDelay_small (p : BiplexCplxUnscramblerP) (hn : p.FFTSize ≤ 2) :
    bcuReorderValidDelay p false=bcuReorderValidDelay p true+1 := by
  simp [bcuReorderValidDelay,hn]
  omega

/-- Equal valid streams are derived only when both source maps select order two. -/
theorem bcurReorder_valid_eq (p : BiplexCplxUnscramblerP) (hn : 3 ≤ p.FFTSize)
    (ins : Array BcuStream) (T : ℕ) (tyE : Ty) (en : ℕ → Bool)
    (he : p.async=true → ∀ s ≤ T,
      (ins[3]?.bind (·[s]?)).getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurReorder p ins T false) T 1)[t]?.getD none=
      (bcurAt (bcurReorder p ins T true) T 1)[t]?.getD none := by
  rw [bcurReorder_valid_value p false (by omega) ins T tyE en he t ht,
    bcurReorder_valid_value p true (by omega) ins T tyE en he t ht,
    bcuReorderValidDelay_large p hn false,bcuReorderValidDelay_large p hn true]

end Casper.Blocks
