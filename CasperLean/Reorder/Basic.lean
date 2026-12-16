import CasperLean.Reorder.Defs

namespace Reorder

variable {N : ℕ} {α : Type}

theorem incr_val [NeZero N] (c : Fin N) :
    (incr c).val = if c.val + 1 < N then c.val + 1 else 0 := by
  unfold incr; split_ifs <;> simp

theorem incr_eq_zero_iff [NeZero N] (c : Fin N) : (incr c).val = 0 ↔ c.val = N - 1 := by
  have := c.isLt
  unfold incr
  split_ifs with h
  · simp; omega
  · simp; omega

theorem incr_val_of_lt [NeZero N] (c : Fin N) (h : c.val ≠ N - 1) : (incr c).val = c.val + 1 := by
  have := c.isLt
  unfold incr
  split_ifs with h
  · simp
  · omega

/-! ## Filter lemma, local form (Theorem 1, the per-cycle core) -/

/-- **Filter lemma (local).**  When the hardware counter equals the contract position and
  `sync_seen` equals the contract's `seen_sync`, the patched filter fires on a cycle exactly
  when the contract reads that cycle's sync as an epoch start (first sync or misaligned),
  for every placement that is not an idle cycle of a held run (valid-cycle C1.2,
  gap-cycle C1.2, gap-before-last C1.2c, end of a held run C1.2b).  Holds for all `N ≥ 1`. -/
theorem filter_eq_epochStart [NeZero N] (c : CS N α) (i : Inp α) (hb : Bool)
    (hk : c.kind i hb ≠ .heldIdle) :
    patchedFilter c.seen c.pos i = decide (c.kind i hb = .epochStart) := by
  have hpos := c.pos.isLt
  have h1 := incr_eq_zero_iff c.pos
  unfold CS.kind CS.posA at *
  cases hs : i.sync <;> cases he : i.en <;> cases hsn : c.seen <;> cases hb <;>
    simp_all [patchedFilter] <;> split_ifs at * <;> simp_all

/-- On an idle cycle of a held run, a firing filter means the contract will start an epoch
  at the enabled cycle that ends the run (its position and `seen` are unchanged until then). -/
theorem filter_heldIdle_cond [NeZero N] (c : CS N α) (i : Inp α)
    (hf : patchedFilter c.seen c.pos i = true) (he : i.en = false) :
    c.pos.val ≠ N - 1 ∨ c.seen = false := by
  unfold patchedFilter at hf
  cases hsn : c.seen <;> simp_all

/-- The enabled cycle that ends a held run is an epoch start iff not (seen ∧ pos = N-1). -/
theorem kind_end_epochStart [NeZero N] (c : CS N α) (i : Inp α) (hb : Bool)
    (hs : i.sync = true) (he : i.en = true) (hc : c.pos.val ≠ N - 1 ∨ c.seen = false) :
    c.kind i hb = .epochStart := by
  have h1 := incr_eq_zero_iff c.pos
  unfold CS.kind CS.posA
  cases hsn : c.seen <;> simp_all

/-! ## The generic data-RAM invariant

  `T` is the address table in effect for the current frame: position `j` of the frame is
  read and written at RAM address `T j`.  Below `pos` the RAM holds this frame's samples;
  at and above `pos` it still holds the previous frame, already permuted by `map`. -/
def DI (map : Equiv.Perm (Fin N)) (T : Fin N → Fin N) (ram : Fin N → α) (pos : Fin N)
    (cur : Fin N → α) (prev : Option (Fin N → α)) : Prop :=
  Function.Injective T ∧
  (∀ j : Fin N, j.val < pos.val → ram (T j) = cur j) ∧
  (∀ P, prev = some P → ∀ j : Fin N, pos.val ≤ j.val → ram (T j) = P (map j))

theorem DI_fresh (map : Equiv.Perm (Fin N)) (T : Fin N → Fin N) (hT : Function.Injective T)
    (ram : Fin N → α) (pos : Fin N) (hp : pos.val = 0) (cur : Fin N → α) :
    DI map T ram pos cur none := by
  refine ⟨hT, ?_, ?_⟩
  · intro j hj; omega
  · intro P hP; cases hP

/-- Reading position `pos` returns the previous frame permuted by `map` (C3.1). -/
theorem DI_read {map : Equiv.Perm (Fin N)} {T : Fin N → Fin N} {ram : Fin N → α} {pos : Fin N}
    {cur : Fin N → α} {prev : Option (Fin N → α)} (h : DI map T ram pos cur prev)
    {P : Fin N → α} (hP : prev = some P) : ram (T pos) = P (map pos) :=
  h.2.2 P hP pos le_rfl

/-- Read-before-write at `T pos`: the invariant advances by one position. -/
theorem DI_write {map : Equiv.Perm (Fin N)} {T : Fin N → Fin N} {ram : Fin N → α} {pos : Fin N}
    {cur : Fin N → α} {prev : Option (Fin N → α)} (h : DI map T ram pos cur prev) (d : α) :
    (∀ j : Fin N, j.val ≤ pos.val →
        Function.update ram (T pos) d (T j) = Function.update cur pos d j) ∧
    (∀ P, prev = some P → ∀ j : Fin N, pos.val < j.val →
        Function.update ram (T pos) d (T j) = P (map j)) := by
  obtain ⟨hT, hc, hp⟩ := h
  constructor
  · intro j hj
    by_cases hjp : j = pos
    · subst hjp; simp
    · have hne : T j ≠ T pos := fun e => hjp (hT e)
      have hlt : j.val < pos.val := by
        rcases Nat.lt_or_ge j.val pos.val with h' | h'
        · exact h'
        · exact absurd (Fin.ext (by omega)) hjp
      rw [Function.update_of_ne hne, Function.update_of_ne hjp]
      exact hc j hlt
  · intro P hP j hj
    have hjp : j ≠ pos := fun e => by subst e; omega
    have hne : T j ≠ T pos := fun e => hjp (hT e)
    rw [Function.update_of_ne hne]
    exact hp P hP j (le_of_lt hj)

/-- Non-wrapping enabled step. -/
theorem DI_step {map : Equiv.Perm (Fin N)} {T : Fin N → Fin N} {ram : Fin N → α} {pos pos' : Fin N}
    {cur : Fin N → α} {prev : Option (Fin N → α)} (h : DI map T ram pos cur prev) (d : α)
    (hpos' : pos'.val = pos.val + 1) :
    DI map T (Function.update ram (T pos) d) pos' (Function.update cur pos d) prev := by
  obtain ⟨h1, h2⟩ := DI_write h d
  refine ⟨h.1, ?_, ?_⟩
  · intro j hj; exact h1 j (by omega)
  · intro P hP j hj; exact h2 P hP j (by omega)

/-- Wrapping enabled step: the next frame's table is `T' = T ∘ map` (as functions:
  `T' j = T (map j)`); the completed frame becomes `prev`. -/
theorem DI_wrap [NeZero N] {map : Equiv.Perm (Fin N)} {T T' : Fin N → Fin N} {ram : Fin N → α}
    {pos pos' : Fin N}
    {cur : Fin N → α} {prev : Option (Fin N → α)} (h : DI map T ram pos cur prev) (d : α)
    (hlast : pos.val = N - 1) (hpos' : pos'.val = 0)
    (hT' : Function.Injective T') (hTT : ∀ j, T' j = T (map j)) :
    DI map T' (Function.update ram (T pos) d) pos'
      (Function.update cur pos d) (some (Function.update cur pos d)) := by
  obtain ⟨h1, _⟩ := DI_write h d
  refine ⟨hT', ?_, ?_⟩
  · intro j hj; omega
  · intro P hP j _
    cases hP
    rw [hTT]
    exact h1 (map j) (by have := (map j).isLt; omega)

end Reorder
