/- Cycle values of the generated synchronous BRAM-backed delay. -/
import CasperLean.Blocks.DelayBramRunProofs
import CasperLean.Blocks.CountLimitedProofs
import CasperLean.Blocks.SpramProofs

namespace Casper.Blocks
open Casper.HW

theorem delayBramCounterStream_value (D L T t : ℕ) (hD : L+1 < D) (ht : t ≤ T) :
    (delayBramCounterStream D L T)[t]?.getD none =
      some ⟨{w := delayBramBitwidth D},t % (D-L)⟩ := by
  have hR : D-L-1+1 = D-L := by omega
  simp [delayBramCounterStream,
    countLimitedSem_sync _ _ (delayBramSync_limit_fits D L hD),hR,
    show t < T+1 by omega]

/-- The generated counter uses the ring length, not the larger physical RAM depth. -/
theorem delayBramSync_counter_eval (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    (delayBramSyncDrawing D L dsp).eval inp (f+1) t .counter 1 =
      some ⟨{w := delayBramBitwidth D},t % (D-L)⟩ := by
  apply Netlist.eval_lib_values _ inp
    (ref := "xbsIndex_r4/Counter") (ps := delayBramSyncCounterParams D L dsp)
    (nin := 0) (nout := 1) (sem := countLimitedSem (delayBramBitwidth D) (D-L-1) false)
    (by simp [Netlist.prim,delayBramSyncDrawing]) f t 1
    (fun _ => ⟨{w := 1},0⟩)
  · intro j hj
    omega
  · intro ins _
    have hR : D-L-1+1 = D-L := by omega
    simpa [hR] using countLimitedSem_sync_value (delayBramBitwidth D)
      (D-L-1) t t (delayBramSync_limit_fits D L hD) ins (Nat.le_refl t)

/-- Under a present fixed-type data prefix, the actual RAM output stream is
the requested delay. The storage ring contributes D-L cycles and its registered
read port contributes L cycles. Raw input bits are not truncated. -/
theorem delayBramSyncRunStream_value (D L T t : ℕ) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (ht : t ≤ T) :
    (delayBramSyncRunStream D L ins T)[t]?.getD none = some ⟨ty,delayed D 0 x t⟩ := by
  have hdepth : D-L ≤ 2 ^ delayBramBitwidth D :=
    le_trans (Nat.sub_le D L) (delayBramBitwidth_fits D)
  have h := spramSem_sync_ring (2 ^ delayBramBitwidth D) (D-L) L T (by omega) hdepth
    #[delayBramCounterStream D L T,delayBramInputStream ins T,delayBramWriteStream T]
    ty x {w := delayBramBitwidth D} (fun _ => ⟨{w := 1,bool := true},1⟩)
    (by
      intro s hs
      simpa using delayBramCounterStream_value D L T s hD hs)
    (by
      intro s hs
      simpa [delayBramInputStream,show s < T+1 by omega] using hx s hs)
    (by
      intro s hs
      simp [delayBramWriteStream,show s < T+1 by omega])
    (by intro s hs; decide)
  have htotal : D-L+L = D := by omega
  simp [delayBramSyncRunStream,h,htotal,show t < T+1 by omega]

/-- Exact cycle value from the existing optimized runner, with both counter
implementation settings, all legal delays and all finite horizons. -/
theorem delayBramSync_run_value (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (ht : t ≤ T) :
    (((delayBramSyncDrawing D L dsp).run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed D 0 x t⟩ := by
  rw [delayBramSyncDrawing_run]
  exact delayBramSyncRunStream_value D L T t hD ins ty x hx ht

/-- Actual nested-library semantics, suitable for use by larger generated blocks. -/
theorem delayBramSync_sem_value (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (delayBram (delayBramSyncParams D L dsp)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨ty,delayed D 0 x t⟩ := by
  rw [delayBramSync_sem D L dsp hD]
  exact delayBramSyncRunStream_value D L T t hD ins ty x hx ht

/-- Complete actual output array for a valid finite data prefix. -/
theorem delayBramSync_sem_fixed (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    Netlist.sem fuel (delayBram (delayBramSyncParams D L dsp)) ins T =
      #[(Array.range (T+1)).map fun t => some ⟨ty,delayed D 0 x t⟩] := by
  rw [delayBramSync_sem D L dsp hD]
  apply Array.singleton_inj.mpr
  apply Array.ext_getElem?
  intro t
  have hsize : (delayBramSyncRunStream D L ins T).size = T+1 := by
    simp [delayBramSyncRunStream,spramSem_trace]
  by_cases ht : t ≤ T
  · have ht' : t < (delayBramSyncRunStream D L ins T).size := by omega
    have h := delayBramSyncRunStream_value D L T t hD ins ty x hx ht
    rw [Array.getElem?_eq_getElem ht'] at h ⊢
    simpa [show t < T+1 by omega] using congrArg some h
  · simp [Array.getElem?_eq_none (by omega : (delayBramSyncRunStream D L ins T).size ≤ t),
      show ¬ t < T+1 by omega]

/-- Public output-port interface of the generated synchronous drawing. -/
theorem delayBramSync_out (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩) :
    (delayBramSyncDrawing D L dsp).out inp fuel 1 t = some ⟨ty,delayed D 0 x t⟩ := by
  unfold Netlist.out
  apply delayBramSync_run_value D L dsp hD _ t t ty x _ (Nat.le_refl t)
  intro s hs
  simpa [delayBramSyncDrawing,show s < t+1 by omega] using hx s hs

theorem delayBramSync_sem_startup (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (ht : t ≤ T) (hstart : t < D) :
    ((Netlist.sem fuel (delayBram (delayBramSyncParams D L dsp)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨ty,0⟩ := by
  rw [delayBramSync_sem_value D L dsp hD fuel T t ins ty x hx ht,
    delayed_of_lt 0 x hstart]

theorem delayBramSync_sem_after (D L : ℕ) (dsp : Bool) (hD : L+1 < D)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩)
    (ht : t ≤ T) (hfill : D ≤ t) :
    ((Netlist.sem fuel (delayBram (delayBramSyncParams D L dsp)) ins T)[0]?.bind
      (·[t]?)).getD none = some ⟨ty,x (t-D)⟩ := by
  rw [delayBramSync_sem_value D L dsp hD fuel T t ins ty x hx ht,
    delayed_of_le 0 x hfill]

end Casper.Blocks
