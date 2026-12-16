import CasperLean.Reorder.Order2

/-!
# Trace-level theorems 1-3 (filter lemma, in-place / order-2 correctness, contract C3)
-/

namespace Reorder

variable {N : ℕ} {α : Type}

theorem nextOK_of_spec (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb) (t : ℕ) :
    NextOK (inp t) (hb t) (inp (t + 1)) (hb (t + 1)) := by
  rintro ⟨hs, he, hh⟩
  obtain ⟨u, htu, heu, hsu, hall⟩ := (hspec t hs he).1 hh
  have hne : u ≠ t := by rintro rfl; simp [he] at heu
  rcases Nat.lt_or_ge (t + 1) u with h1 | h1
  · obtain ⟨he1, hs1⟩ := hall (t + 1) (by omega) h1
    refine ⟨hs1, Or.inr ((hspec (t + 1) hs1 he1).2 ⟨u, by omega, heu, hsu, ?_⟩)⟩
    intro v hv1 hv2; exact hall v (by omega) hv2
  · have : u = t + 1 := by omega
    subst this
    exact ⟨hsu, Or.inl heu⟩

/-- Each cycle of a held run's idle part (before its enabled end `u`) is a held cycle. -/
theorem held_of_run (inp : ℕ → Inp α) (t u : ℕ) (htu : t ≤ u)
    (hidle : ∀ v, t ≤ v → v < u → (inp v).en = false ∧ (inp v).sync = true)
    (hend : (inp u).en = true ∧ (inp u).sync = true) (v : ℕ) (hv1 : t ≤ v) (hv2 : v ≤ u) :
    HeldCycle inp v :=
  ⟨u, hv2, hend.1, hend.2, fun w hw1 hw2 => hidle w (by omega) hw2⟩

section
variable [NeZero N]

/-- The patched in-place hardware run and the contract run stay related (all inputs). -/
theorem relIP_run (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α) (hb : ℕ → Bool)
    (hspec : HbSpec inp hb) (h0 : IP N α) (c0 : CS N α) (h0rel : NormIP map h0 c0) :
    ∀ t, RelIP map (run (IP.step .patched map) h0 inp t) (crun hb c0 inp t) (inp t) (hb t) := by
  intro t
  induction t with
  | zero => exact Or.inl h0rel
  | succ t ih =>
    exact relIP_step hN map _ _ _ _ _ _ ih (nextOK_of_spec inp hb hspec t)

theorem relO2_run (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hinv : map * map = 1)
    (inp : ℕ → Inp α) (hb : ℕ → Bool)
    (hspec : HbSpec inp hb) (h0 : O2 N α) (c0 : CS N α) (h0rel : NormO2 map h0 c0) :
    ∀ t, RelO2 map (run (O2.step .patched map) h0 inp t) (crun hb c0 inp t) (inp t) (hb t) := by
  intro t
  induction t with
  | zero => exact Or.inl h0rel
  | succ t ih =>
    exact relO2_step hN map hinv _ _ _ _ _ _ ih (nextOK_of_spec inp hb hspec t)

/-- The contract's `pos` and `seen` are untouched by an idle held cycle. -/
theorem crun_heldIdle (hb : ℕ → Bool) (c0 : CS N α) (inp : ℕ → Inp α) (t : ℕ)
    (hk : (crun hb c0 inp t).kind (inp t) (hb t) = .heldIdle) :
    (crun hb c0 inp (t + 1)).pos = (crun hb c0 inp t).pos ∧
    (crun hb c0 inp (t + 1)).seen = (crun hb c0 inp t).seen := by
  obtain ⟨_, he, _⟩ := (kind_heldIdle_iff _ _ _).1 hk
  simp only [crun]
  rw [CS.step_of_not_epoch _ _ _ (by rw [hk]; decide)]
  simp [CS.posA, he]

/-! ## Theorem 1 (filter lemma, trace form) -/

/-- **Theorem 1a.** On every cycle that is not an idle cycle of a held run, the patched
  `address_sync` fires iff the contract reads the cycle's sync as an epoch start (the first
  sync, or a misaligned one).  Placements covered: sync on an enabled sample (C1.2), on the
  idle cycle before the first sample (C1.2), on the idle cycle before the last sample (C1.2c),
  the enabled end of a held run (C1.2b), and deep-gap syncs (C1.6).  All inputs. -/
theorem filter_trace (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (hb : ℕ → Bool) (hspec : HbSpec inp hb) (h0 : IP N α) (c0 : CS N α)
    (h0rel : NormIP map h0 c0) (t : ℕ)
    (hk : (crun hb c0 inp t).kind (inp t) (hb t) ≠ .heldIdle) :
    patchedFilter (run (IP.step .patched map) h0 inp t).seen
        (run (IP.step .patched map) h0 inp t).cnt (inp t) = true ↔
      (crun hb c0 inp t).kind (inp t) (hb t) = .epochStart := by
  rcases relIP_run hN map inp hb hspec h0 c0 h0rel t with
    ⟨hcnt, hseen, _⟩ | ⟨hc0, _, hse, hcond, _, hsy, hen⟩
  · rw [hcnt, hseen, filter_eq_epochStart _ _ _ hk]; simp
  · have hen' : (inp t).en = true := by
      rcases hen with h | h
      · exact h
      · cases he : (inp t).en
        · exact absurd ((kind_heldIdle_iff _ _ _).2 ⟨hsy, he, h⟩) hk
        · rfl
    rw [kind_end_epochStart _ _ _ hsy hen' hcond]
    simp [patchedFilter, hse, hen', hsy]; omega

/-- **Theorem 1b.** If `address_sync` fires on an idle cycle of a held run (C1.2b), then the
  enabled cycle that ends the run is an epoch start for the contract.  So the extra reset on
  the idle cycles is subsumed by the reset the contract demands at the end of the run, whose
  sample the contract leaves undefined (C3.5 / revision note 2). -/
theorem filter_heldIdle_trace (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (hb : ℕ → Bool) (hspec : HbSpec inp hb) (h0 : IP N α) (c0 : CS N α)
    (h0rel : NormIP map h0 c0) (t u : ℕ) (htu : t ≤ u)
    (hidle : ∀ v, t ≤ v → v < u → (inp v).en = false ∧ (inp v).sync = true)
    (hend : (inp u).en = true ∧ (inp u).sync = true)
    (hk : (crun hb c0 inp t).kind (inp t) (hb t) = .heldIdle)
    (hf : patchedFilter (run (IP.step .patched map) h0 inp t).seen
        (run (IP.step .patched map) h0 inp t).cnt (inp t) = true) :
    (crun hb c0 inp u).kind (inp u) (hb u) = .epochStart := by
  obtain ⟨hsyt, hent, _⟩ := (kind_heldIdle_iff _ _ _).1 hk
  -- at t the relation is Normal (Pending would keep the filter quiet)
  have hcond : (crun hb c0 inp t).pos.val ≠ N - 1 ∨ (crun hb c0 inp t).seen = false := by
    rcases relIP_run hN map inp hb hspec h0 c0 h0rel t with
      ⟨hcnt, hseen, _⟩ | ⟨hc0, _, hse, _, _, _, _⟩
    · rw [hcnt, hseen] at hf; exact filter_heldIdle_cond _ _ hf hent
    · exfalso
      have : (run (IP.step .patched map) h0 inp t).cnt = 0 := Fin.ext (by simpa using hc0)
      simp [patchedFilter, hse, hent, this] at hf
  -- pos and seen are frozen on [t, u]
  have hfrozen : ∀ v, t ≤ v → v ≤ u →
      (crun hb c0 inp v).pos = (crun hb c0 inp t).pos ∧
      (crun hb c0 inp v).seen = (crun hb c0 inp t).seen := by
    intro v hv1 hv2
    induction v, hv1 using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ w hw ih =>
      have ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨hew, hsw⟩ := hidle w hw (by omega)
      have hbw : hb w = true :=
        (hspec w hsw hew).2 (held_of_run inp t u htu hidle hend w hw (by omega))
      have hkw : (crun hb c0 inp w).kind (inp w) (hb w) = .heldIdle :=
        (kind_heldIdle_iff _ _ _).2 ⟨hsw, hew, hbw⟩
      have ⟨h3, h4⟩ := crun_heldIdle hb c0 inp w hkw
      exact ⟨h3.trans h1, h4.trans h2⟩
  obtain ⟨hp, hs⟩ := hfrozen u htu le_rfl
  apply kind_end_epochStart _ _ _ hend.2 hend.1
  rw [hp, hs]; exact hcond

/-! ## Theorem 2 (in-place correctness from any reset, unbounded time) -/

/-- **Theorem 2 (in-place path, order > 2).**  Start from any reset state: counter 0 and
  `map_src` 0, with *arbitrary* `current_map` contents and arbitrary data RAM (and either value
  of `sync_seen`).  Then for all time and every input sequence, every output that the contract
  defines (the previous frame is complete and in the same epoch) equals the previous frame
  permuted by `map`: `out[j] = prev[map j]`.  Every permutation `map`, every `N ≥ 2`. -/
theorem inplace_correct_from_reset (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb)
    (h0 : IP N α) (c0 : CS N α)
    (hcnt : h0.cnt = 0) (hsrc : h0.src = false)
    (hpos : c0.pos = 0) (hprev : c0.prev = none) (hseen : h0.seen = c0.seen) :
    ∀ t v, (crun hb c0 inp t).expected map (inp t) (hb t) = some v →
      (run (IP.step .patched map) h0 inp t).out (inp t) = some v := by
  intro t v hv
  have h0rel : NormIP map h0 c0 := by
    refine ⟨by rw [hcnt, hpos], hseen, id, ?_, fun _ => rfl, fun _ => ⟨rfl, hprev⟩, ?_, ?_⟩
    · rw [hprev]; exact DI_fresh map id Function.injective_id _ _ (by simp [hpos]) _
    · intro j _; simp [IP.addr, hsrc]
    · intro j hj; simp [hpos] at hj
  exact relIP_out map _ _ _ _ (relIP_run hN map inp hb hspec h0 c0 h0rel t) v hv

/-- **Theorem 2' (in-place, any table commuting with `map`).**  The same conclusion from any
  mid-run state whose effective address table `T` is injective and commutes with `map`
  (`NormIP`).  Every table reachable from a reset is a power of `map`, hence commutes. -/
theorem inplace_correct_from_norm (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb)
    (h0 : IP N α) (c0 : CS N α) (h0rel : NormIP map h0 c0) :
    ∀ t v, (crun hb c0 inp t).expected map (inp t) (hb t) = some v →
      (run (IP.step .patched map) h0 inp t).out (inp t) = some v :=
  fun t v hv => relIP_out map _ _ _ _ (relIP_run hN map inp hb hspec h0 c0 h0rel t) v hv

/-- **Theorem 2 (order-2 path).**  Same statement for the order-2 datapath (`map * map = 1`),
  from any reset state (counter 0, i.e. upper bit 0 and lower bits 0) with arbitrary RAM. -/
theorem order2_correct_from_reset (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hinv : map * map = 1)
    (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb)
    (h0 : O2 N α) (c0 : CS N α)
    (hcnt : h0.cnt = 0) (hpos : c0.pos = 0) (hprev : c0.prev = none) (hseen : h0.seen = c0.seen) :
    ∀ t v, (crun hb c0 inp t).expected map (inp t) (hb t) = some v →
      (run (O2.step .patched map) h0 inp t).out map (inp t) = some v := by
  intro t v hv
  have h0rel : NormO2 map h0 c0 := by
    refine ⟨by rw [hcnt, hpos], hseen, ?_⟩
    rw [hprev]; exact DI_fresh map _ (O2.addr_injective map h0) _ _ (by simp [hpos]) _
  exact relO2_out map _ _ _ _ (relO2_run hN map hinv inp hb hspec h0 c0 h0rel t) v hv

/-! ## Theorem 3 (contract C3 for ALL input sequences, from power-up) -/

/-- Power-up state of the in-place path: Counter 0, map_src 0, current_map = init_vector
  `[0:2^map_bits-1]` (identity), sync_seen 0, RAM arbitrary. -/
def IP.init (ram0 : Fin N → α) : IP N α :=
  { cnt := 0, src := false, cm := id, ram := ram0, seen := false }

def O2.init (ram0 : Fin N → α) : O2 N α :=
  { sel := false, cnt := 0, ram := ram0, seen := false }

/-- **Theorem 3 (patched in-place reorder satisfies C3 for all inputs).** -/
theorem patched_inplace_C3 (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb) (ram0 cur0 : Fin N → α) :
    ∀ t v, (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some v →
      (run (IP.step .patched map) (IP.init ram0) inp t).out (inp t) = some v :=
  inplace_correct_from_reset hN map inp hb hspec _ _ rfl rfl rfl rfl rfl

/-- **Theorem 3 (patched order-2 reorder satisfies C3 for all inputs).** -/
theorem patched_order2_C3 (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hinv : map * map = 1)
    (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb) (ram0 cur0 : Fin N → α) :
    ∀ t v, (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some v →
      (run (O2.step .patched map) (O2.init ram0) inp t).out map (inp t) = some v :=
  order2_correct_from_reset hN map hinv inp hb hspec _ _ rfl rfl rfl rfl

/-- `valid` (C3.2): an output is produced exactly on enabled cycles (both paths, both
  variants); with the pipeline restored this is `valid = en` delayed by D. -/
theorem IP.out_isSome (s : IP N α) (i : Inp α) : (s.out i).isSome = i.en := by
  unfold IP.out; cases i.en <;> simp

theorem O2.out_isSome (map : Equiv.Perm (Fin N)) (s : O2 N α) (i : Inp α) :
    (s.out map i).isSome = i.en := by
  unfold O2.out; cases i.en <;> simp

end

end Reorder
