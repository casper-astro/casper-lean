import CasperLean.Reorder.Equiv

/-!
# SEU caveat for reorder map composition

`current_map` is updated as `A_{f+1} = map ∘ A_f` (`current_map[j] <- map_mod(map_mux)`, i.e.
`map (A_f j)`), not `A_f ∘ map`.  Any property of the
effective table that is preserved by `T ↦ map ∘ T` therefore persists for as long as no reset
occurs.  Two such properties:
* non-injective (`map` is injective, so `map ∘ T` is non-injective when `T` is);
* injective but not commuting with `map` (then outputs are `prev ∘ (T⁻¹ ∘ map ∘ T)`, wrong).
Under the patched semantics the only resets after the first sync are misaligned syncs.
-/

namespace Reorder

variable {N : ℕ} {α : Type}

/-- The effective table at a frame boundary is `T`; mid-frame, processed positions already
  hold `map (T j)` (the next frame's table). -/
def CorruptBy (P : (Fin N → Fin N) → Prop) (map : Equiv.Perm (Fin N)) (h : IP N α) : Prop :=
  h.src = true ∧ ∃ T : Fin N → Fin N, P T ∧
    ∀ j : Fin N, h.cm j = if j.val < h.cnt.val then map (T j) else T j

/-- A misaligned sync (the only syncs `address_sync` passes once `sync_seen = 1`). -/
def Misaligned (cnt : Fin N) (i : Inp α) : Prop :=
  i.sync = true ∧ (if i.en then cnt.val ≠ N - 1 else (cnt.val ≠ 0 ∧ cnt.val ≠ N - 1))

theorem filter_seen_iff [NeZero N] (cnt : Fin N) (i : Inp α) :
    patchedFilter true cnt i = true ↔ Misaligned cnt i := by
  unfold patchedFilter Misaligned
  cases i.sync <;> cases i.en <;> simp

section
variable [NeZero N]

theorem corrupt_step (P : (Fin N → Fin N) → Prop) (map : Equiv.Perm (Fin N))
    (hP : ∀ T, P T → P (fun j => map (T j)))
    (h : IP N α) (i : Inp α) (hf : patchedFilter h.seen h.cnt i = false)
    (hc : CorruptBy P map h) : CorruptBy P map (h.step .patched map i) := by
  obtain ⟨cnt, src, cm, ram, seen⟩ := h
  obtain ⟨hsrc, T, hPT, hcm⟩ := hc
  simp only at hsrc hcm hf
  subst hsrc
  have ha : (if true = true then cm cnt else cnt) = T cnt := by simpa using hcm cnt
  cases hen : i.en
  · refine ⟨by simp [IP.step, addrSync, hf, hen], T, hPT, ?_⟩
    intro j; simpa [IP.step, addrSync, hf, hen, cntNext] using hcm j
  · by_cases hlast : cnt.val = N - 1
    · have hz : incr cnt = 0 := Fin.ext (by simpa using (incr_eq_zero_iff cnt).2 hlast)
      refine ⟨by simp [IP.step, addrSync, hf, hen], fun j => map (T j), hP T hPT, ?_⟩
      intro j
      simp only [IP.step, addrSync, hf, hen, cntNext, hz, IP.addr]
      simp only [Bool.false_eq_true, ite_false, ite_true, Fin.val_zero, Nat.not_lt_zero]
      by_cases hj : j = cnt
      · subst hj; simpa using ha
      · rw [Function.update_of_ne hj, hcm j]
        have : j.val < cnt.val := by
          have := j.isLt; have : j.val ≠ cnt.val := fun e => hj (Fin.ext e); omega
        simp [this]
    · have hpos' : (incr cnt).val = cnt.val + 1 := incr_val_of_lt _ hlast
      refine ⟨by simp [IP.step, addrSync, hf, hen], T, hPT, ?_⟩
      intro j
      simp only [IP.step, addrSync, hf, hen, cntNext, IP.addr]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hpos']
      by_cases hj : j = cnt
      · subst hj; simpa using ha
      · rw [Function.update_of_ne hj, hcm j]
        have : j.val ≠ cnt.val := fun e => hj (Fin.ext e)
        by_cases hlt : j.val < cnt.val
        · simp [hlt, show j.val < cnt.val + 1 by omega]
        · simp [hlt, show ¬ j.val < cnt.val + 1 by omega]

/-- Persistence: corruption survives every cycle on which `address_sync` stays low. -/
theorem corrupt_persists (P : (Fin N → Fin N) → Prop) (map : Equiv.Perm (Fin N))
    (hP : ∀ T, P T → P (fun j => map (T j)))
    (inp : ℕ → Inp α) (h0 : IP N α) (hc : CorruptBy P map h0) (n : ℕ)
    (hq : ∀ t, t < n → patchedFilter (run (IP.step .patched map) h0 inp t).seen
                                    (run (IP.step .patched map) h0 inp t).cnt (inp t) = false) :
    CorruptBy P map (run (IP.step .patched map) h0 inp n) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    exact corrupt_step P map hP _ _ (hq n (by omega)) (ih (fun t ht => hq t (by omega)))

theorem run_seen_mono (v : Variant) (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α) (h0 : IP N α)
    (hs : h0.seen = true) : ∀ t, (run (IP.step v map) h0 inp t).seen = true := by
  intro t; induction t with
  | zero => exact hs
  | succ t ih => simp [run, IP.step, ih]

/-- **Theorem 5a (SEU caveat, non-injective table).**  Once `sync_seen = 1`, a non-injective
  `current_map` state persists under the patched semantics for as long as no misaligned sync
  arrives (aligned syncs, periodic or not, do not clear it). -/
theorem patched_noninjective_persists (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (h0 : IP N α) (hseen : h0.seen = true)
    (hc : CorruptBy (fun T => ¬ Function.Injective T) map h0) (n : ℕ)
    (hnm : ∀ t, t < n → ¬ Misaligned (run (IP.step .patched map) h0 inp t).cnt (inp t)) :
    CorruptBy (fun T => ¬ Function.Injective T) map (run (IP.step .patched map) h0 inp n) := by
  apply corrupt_persists _ map _ inp h0 hc n
  · intro t ht
    have := hnm t ht
    rw [run_seen_mono .patched map inp h0 hseen t]
    cases hf : patchedFilter true (run (IP.step .patched map) h0 inp t).cnt (inp t)
    · rfl
    · exact absurd ((filter_seen_iff _ _).1 hf) this
  · intro T hT hinj
    exact hT (fun a b e => hinj (by simp only [e]))

/-- **Theorem 5b (the contract's "self-healing" class is not self-healing).**  An injective
  table that does not commute with `map` (e.g. two `current_map` entries swapped) also persists
  under the patched semantics until a misaligned sync. -/
theorem patched_noncommuting_persists (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (h0 : IP N α) (hseen : h0.seen = true)
    (hc : CorruptBy (fun T => Function.Injective T ∧ ¬ ∀ j, T (map j) = map (T j)) map h0)
    (n : ℕ)
    (hnm : ∀ t, t < n → ¬ Misaligned (run (IP.step .patched map) h0 inp t).cnt (inp t)) :
    CorruptBy (fun T => Function.Injective T ∧ ¬ ∀ j, T (map j) = map (T j)) map
      (run (IP.step .patched map) h0 inp n) := by
  apply corrupt_persists _ map _ inp h0 hc n
  · intro t ht
    have := hnm t ht
    rw [run_seen_mono .patched map inp h0 hseen t]
    cases hf : patchedFilter true (run (IP.step .patched map) h0 inp t).cnt (inp t)
    · rfl
    · exact absurd ((filter_seen_iff _ _).1 hf) this
  · rintro T ⟨hinj, hnc⟩
    refine ⟨fun a b e => hinj (map.injective e), fun hall => hnc ?_⟩
    intro j
    exact map.injective (hall j)

/-- **Theorem 5c (stock scrubs on every sync).**  In the stock variant any sync resets
  `map_src`, so the next frame's effective table is the identity whatever `current_map` holds. -/
theorem stock_sync_scrubs (map : Equiv.Perm (Fin N)) (h : IP N α) (i : Inp α)
    (hs : i.sync = true) :
    (h.step .stock map i).src = false ∧ (h.step .stock map i).cnt = 0 := by
  simp [IP.step, addrSync, hs, cntNext]

end

/-! ## Concrete counterexample (N = 4, map of order 3), checked by `decide` -/

/-- `map = [1,2,0,3]`, order 3, so reorder_init uses the in-place path. -/
def mapEx : Equiv.Perm (Fin 4) :=
  { toFun := ![1, 2, 0, 3], invFun := ![2, 0, 1, 3],
    left_inv := by decide, right_inv := by decide }

theorem mapEx_order3 : mapEx ^ 3 = 1 ∧ mapEx ≠ 1 ∧ mapEx ^ 2 ≠ 1 := by decide

/-- After `3k` frames the table is `mapEx^3 = id`; swap `current_map` entries 2 and 3. -/
def seuState : IP 4 ℕ :=
  { cnt := 0, src := true, cm := ![0, 1, 3, 2], ram := fun _ => 0, seen := true }

/-- No syncs; sample `t` carries the value `10 + t`. -/
def inpEx : ℕ → Inp ℕ := fun t => { sync := false, en := true, din := 10 + t }

/-- Patched (and stock: no sync at all) outputs for cycles 4..15 (frames 1-3). -/
theorem seu_outputs :
    (List.range 12).map (fun k =>
      (run (IP.step .patched mapEx) seuState inpEx (k + 4)).out (inpEx (k + 4))) =
    [some 11, some 13, some 12, some 10, some 15, some 17, some 16, some 14,
     some 19, some 21, some 20, some 18] := by decide +kernel

/-- What C3.1 demands: `out[j] = prev[map j]`. -/
theorem seu_contract :
    (List.range 12).map (fun k => some (10 + 4 * ((k + 4) / 4 - 1) + (mapEx ⟨(k + 4) % 4, Nat.mod_lt _ (by decide)⟩).val)) =
    [some 11, some 12, some 10, some 13, some 15, some 16, some 14, some 17,
     some 19, some 20, some 18, some 21] := by decide +kernel

end Reorder
