/- Full typed prefixes from the actual order-two reorder children. -/
import CasperLean.Blocks.BiplexCplxUnscramblerReorderDataHistory

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- Exact actual order-two hardware data including arbitrary startup. -/
def bcuHistoryReorderData (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize)
    (second : Bool) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ) : ℕ → ℕ :=
  (bcuReorderCfg p hn second ty (bcuReorderInputReset rst) (fun _=>true)
    (bcuBarrelBits p rst (fun _=>false) x y second)).o2Dout 0

private theorem bcuHistory_reset_bits (rst : ℕ → Bool) (t : ℕ) :
    delayed 1 0 (fun u => if rst u then 1 else 0) t =
      if bcuReorderInputReset rst t then 1 else 0 := by
  by_cases ht : 1≤t <;> simp [delayed,bcuReorderInputReset,ht]

/-- The actual source child's data are present at every clock in the typed
physical prefix. Its real RAM initial state is retained; no startup fit,
permutation, reset-history or image-zero assumption is made. -/
theorem bcurReorder_o2_data_prefix (p : BiplexCplxUnscramblerP) (second : Bool)
    (hn : 0<p.FFTSize) (ho : ¬(second=false ∧ p.FFTSize≤2))
    (ha : p.async=false) (he : p.syncEnableDefault=true)
    (ins : Array BcuStream) (T : ℕ) (ty : Ty) (rst : ℕ → Bool) (x y : ℕ → ℕ)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,y s⟩)
    (t : ℕ) (ht : t≤T) :
    (bcurAt (bcurReorder p ins T second) T 2)[t]?.getD none=
      some ⟨ty,bcuHistoryReorderData p hn second ty rst x y t⟩ := by
  rw [bcurAt_sample]
  unfold bcurReorder bcuReorderPrim bcuHistoryReorderData
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by decide)]
  apply bcuReorderO2_sem_data_hw p second hn ho 64 _ T ty
    (bcuReorderInputReset rst) (fun _=>true) (bcuBarrelBits p rst (fun _=>false) x y second)
    _ _ _ t ht
  · intro s hst
    have h := bcurBarrel0_sync p ins T {w:=1,bool:=true}
      (fun u => if rst u then 1 else 0) (by simpa [syncTV] using hs) s hst
    rw [bcuHistory_reset_bits] at h
    simpa [syncTV] using h
  · intro s hst
    simpa [ha,he,syncTV] using bcurEnableConst_value p ins T s hst
  · intro s hst
    exact bcurBarrel0_data p hn ins T {w:=1,bool:=true} {w:=1,bool:=true} ty
      rst (fun _=>false) x y hs (by simp [ha]) hx hy second s hst

end Casper.Blocks
