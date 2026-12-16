import CasperLean.Reorder.SEU

/-! Corollaries and the axiom audit of the main theorems. -/

namespace Reorder

variable {N : ℕ} {α : Type} [NeZero N]

/-- Stock satisfies C3 on stock-legal inputs (Theorems 3 + 4). -/
theorem stock_inplace_C3_on_legal (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (r : ℕ)
    (hr : map ^ r = 1) (inp : ℕ → Inp α) (hL : StockLegal N r inp)
    (hb : ℕ → Bool) (hspec : HbSpec inp hb) (ram0 cur0 : Fin N → α) :
    ∀ t v, (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some v →
      (run (IP.step .stock map) (IP.init ram0) inp t).out (inp t) = some v := by
  intro t v hv
  rw [stock_eq_patched_inplace map r hr inp hL _ rfl rfl rfl t]
  exact patched_inplace_C3 hN map inp hb hspec ram0 cur0 t v hv

theorem stock_order2_C3_on_legal (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (hinv : map * map = 1) (r : ℕ) (h2r : 2 ∣ r) (inp : ℕ → Inp α) (hL : StockLegal N r inp)
    (hb : ℕ → Bool) (hspec : HbSpec inp hb) (ram0 cur0 : Fin N → α) :
    ∀ t v, (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some v →
      (run (O2.step .stock map) (O2.init ram0) inp t).out map (inp t) = some v := by
  intro t v hv
  rw [stock_eq_patched_order2 map r h2r inp hL ram0 t]
  exact patched_order2_C3 hN map hinv inp hb hspec ram0 cur0 t v hv

/-- The held-cycle oracle hypothesis is never vacuous: every input stream has one. -/
theorem hbSpec_exists (inp : ℕ → Inp α) : ∃ hb : ℕ → Bool, HbSpec inp hb := by
  classical
  exact ⟨fun t => decide (HeldCycle inp t), fun t _ _ => by simp⟩

/-! ### Non-vacuity / mutation check (L6 flavour): the C3 theorem is false for STOCK.
  N = 4, map = [1,2,0,3] (order 3).  First sync on idle cycle 0, then an ALIGNED sync on the
  last sample of frame 2 (cycle 8): 2 frames is not a multiple of the order 3, so it is
  stock-illegal (C2.2) but within the patch's promise.  Sample at cycle t carries value t. -/
def inpS : ℕ → Inp ℕ := fun t =>
  { sync := decide (t = 0) || decide (t = 8), en := !decide (t = 0), din := t }

/-- Cycle 9 is position 0 of frame 3; the contract promises frame 2 (= cycles 5..8) at
  `map 0 = 1`, i.e. value 6.  Patched delivers 6, stock delivers 7. -/
theorem stock_subperiod_violation :
    (crun (fun _ => false) (CS.init (fun _ => 0)) inpS 9).expected mapEx (inpS 9) false
      = some 6 ∧
    (run (IP.step .patched mapEx) (IP.init (fun _ => 0)) inpS 9).out (inpS 9) = some 6 ∧
    (run (IP.step .stock mapEx) (IP.init (fun _ => 0)) inpS 9).out (inpS 9) = some 7 := by
  decide +kernel

end Reorder

#print axioms Reorder.hbSpec_exists
#print axioms Reorder.stock_subperiod_violation
#print axioms Reorder.filter_eq_epochStart
#print axioms Reorder.filter_trace
#print axioms Reorder.filter_heldIdle_trace
#print axioms Reorder.inplace_correct_from_reset
#print axioms Reorder.inplace_correct_from_norm
#print axioms Reorder.order2_correct_from_reset
#print axioms Reorder.patched_inplace_C3
#print axioms Reorder.patched_order2_C3
#print axioms Reorder.stock_reset_noop
#print axioms Reorder.stock_eq_patched_inplace
#print axioms Reorder.stock_eq_patched_order2
#print axioms Reorder.stock_inplace_C3_on_legal
#print axioms Reorder.stock_order2_C3_on_legal
#print axioms Reorder.patched_noninjective_persists
#print axioms Reorder.patched_noncommuting_persists
#print axioms Reorder.stock_sync_scrubs
#print axioms Reorder.mapEx_order3
#print axioms Reorder.seu_outputs
#print axioms Reorder.seu_contract
