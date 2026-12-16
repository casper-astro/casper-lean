/-
  Algorithm-level double-buffered path (double_buffer = 1, and software_controlled = on,
  which forces it).  Two banks; the frame being written goes to bank `sel` in natural order,
  the previous frame is read from bank `¬sel` at the address the map memory returns.
  The address read may change cycle by cycle (`m t`): software-controlled maps.
-/
import CasperLean.Reorder.Main

namespace Reorder

variable {N : ℕ} {α : Type}

structure DBm (N : ℕ) (α : Type) where
  sel  : Bool          -- Counter upper bit (rw_mode)
  cnt  : Fin N         -- Counter low bits (wr_addr, map address)
  b0   : Fin N → α     -- bram0
  b1   : Fin N → α     -- bram1
  seen : Bool          -- sync_seen

namespace DBm

/-- Bank being written (`rw_mode = 1` writes bram1). -/
def wbank (s : DBm N α) : Fin N → α := if s.sel then s.b1 else s.b0
/-- Bank being read. -/
def rbank (s : DBm N α) : Fin N → α := if s.sel then s.b0 else s.b1

/-- Output for this cycle, reading address `m cnt` (`m` = map memory contents seen by the
  read of this cycle). -/
def out (m : Fin N → Fin N) (s : DBm N α) (i : Inp α) : Option α :=
  if i.en then some (s.rbank (m s.cnt)) else none

def step [NeZero N] (v : Variant) (s : DBm N α) (i : Inp α) : DBm N α :=
  let rst := addrSync v s.seen s.cnt i
  { sel  := if rst then false
            else if i.en && decide (s.cnt.val = N - 1) then !s.sel else s.sel
    cnt  := cntNext rst i.en s.cnt
    b0   := if i.en && !s.sel then Function.update s.b0 s.cnt i.din else s.b0
    b1   := if i.en && s.sel then Function.update s.b1 s.cnt i.din else s.b1
    seen := s.seen || i.sync }

def init [NeZero N] (z : Fin N → α) : DBm N α := { sel := false, cnt := 0, b0 := z, b1 := z, seen := false }

end DBm

/-- The source frame the contract assigns to this cycle's output (C3.1, C3.5): `none` =
  undefined. -/
def CS.srcFrame [NeZero N] (c : CS N α) (i : Inp α) (hb : Bool) : Option (Fin N → α) :=
  if i.en then (if c.idleSync && decide (c.kind i hb = .epochStart) then none else c.prev)
  else none

theorem CS.expected_eq [NeZero N] (map : Equiv.Perm (Fin N)) (c : CS N α) (i : Inp α)
    (hb : Bool) : c.expected map i hb = (c.srcFrame i hb).map (fun P => P (map c.pos)) := by
  unfold CS.expected CS.srcFrame; split_ifs <;> rfl

section
variable [NeZero N]

def NormDB (h : DBm N α) (c : CS N α) : Prop :=
  h.cnt = c.pos ∧ h.seen = c.seen ∧ (∀ j : Fin N, j.val < c.pos.val → h.wbank j = c.cur j) ∧
    (∀ P, c.prev = some P → h.rbank = P)

def PendDB (h : DBm N α) (c : CS N α) (i : Inp α) (hb : Bool) : Prop :=
  h.cnt.val = 0 ∧ h.sel = false ∧ h.seen = true ∧ (c.pos.val ≠ N - 1 ∨ c.seen = false) ∧
  c.idleSync = true ∧ i.sync = true ∧ (i.en = true ∨ hb = true)

def RelDB (h : DBm N α) (c : CS N α) (i : Inp α) (hb : Bool) : Prop :=
  NormDB h c ∨ PendDB h c i hb

theorem normDB_reset (h : DBm N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hf : patchedFilter h.seen h.cnt i = true) (hk : c.kind i hb = .epochStart) :
    NormDB (h.step .patched i) (c.step i hb) := by
  have hs : i.sync = true := by unfold patchedFilter at hf; cases hs : i.sync <;> simp_all
  rw [CS.step_of_epoch c i hb hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [DBm.step, addrSync, hf, cntNext]
  · simp [DBm.step, hs]
  · intro j hj; simp at hj
  · intro P hP; cases hP

/-- Non-reset step, written out. -/
theorem DBm.step_noreset (v : Variant) (h : DBm N α) (i : Inp α)
    (hr : addrSync v h.seen h.cnt i = false) :
    h.step v i =
      { sel := if i.en && decide (h.cnt.val = N - 1) then !h.sel else h.sel
        cnt := cntNext false i.en h.cnt
        b0 := if i.en && !h.sel then Function.update h.b0 h.cnt i.din else h.b0
        b1 := if i.en && h.sel then Function.update h.b1 h.cnt i.din else h.b1
        seen := h.seen || i.sync } := by
  simp [DBm.step, hr]

/-- Norm is preserved by a non-reset step that the contract reads as non-epoch. -/
theorem normDB_noreset (h : DBm N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hcnt : h.cnt = c.pos) (hcur : ∀ j : Fin N, j.val < c.pos.val → h.wbank j = c.cur j)
    (hprev : ∀ P, c.prev = some P → h.rbank = P)
    (hr : patchedFilter h.seen h.cnt i = false) (hne : c.kind i hb ≠ .epochStart)
    (hseenStep : (h.seen || i.sync) = c.seen) :
    NormDB (h.step .patched i) (c.step i hb) := by
  rw [CS.step_of_not_epoch c i hb hne, DBm.step_noreset .patched h i (by simpa [addrSync] using hr)]
  cases hen : i.en
  · refine ⟨?_, hseenStep, ?_, ?_⟩
    · simp [cntNext, CS.posA, hen, hcnt]
    · intro j hj; simpa [DBm.wbank, CS.posA, hen] using hcur j (by simpa [CS.posA, hen] using hj)
    · intro P hP; simpa [DBm.rbank] using hprev P (by simpa [hen] using hP)
  · by_cases hlast : c.pos.val = N - 1
    · have hz : incr c.pos = 0 := Fin.ext (by simpa using (incr_eq_zero_iff c.pos).2 hlast)
      refine ⟨?_, hseenStep, ?_, ?_⟩
      · simp [cntNext, CS.posA, hen, hcnt, hz]
      · intro j hj; simp [CS.posA, hen, hz] at hj
      · intro P hP
        simp only [hen, Bool.true_and, hlast, decide_true, ↓reduceIte, Option.some.injEq] at hP
        subst hP
        funext j
        have hjle : j.val ≤ c.pos.val := by have := j.isLt; omega
        by_cases hj : j = c.pos
        · subst hj
          cases hs : h.sel <;> simp [DBm.rbank, hs, hcnt, hlast]
        · have hjl : j.val < c.pos.val := by
            rcases Nat.lt_or_ge j.val c.pos.val with h' | h'
            · exact h'
            · exact absurd (Fin.ext (by omega)) hj
          have := hcur j hjl
          rw [← hcnt] at hj
          cases hs : h.sel <;>
            simp_all [DBm.rbank, DBm.wbank, Function.update_of_ne hj, hcnt]
    · have hpos' : (incr c.pos).val = c.pos.val + 1 := incr_val_of_lt _ hlast
      refine ⟨?_, hseenStep, ?_, ?_⟩
      · simp [cntNext, CS.posA, hen, hcnt]
      · intro j hj
        simp only [CS.posA, hen, ↓reduceIte, hpos'] at hj
        by_cases hjp : j = c.pos
        · subst hjp; cases hs : h.sel <;> simp [DBm.wbank, hs, hcnt, hlast]
        · have hjl : j.val < c.pos.val := by
            rcases Nat.lt_or_ge j.val c.pos.val with h' | h'
            · exact h'
            · exact absurd (Fin.ext (by omega)) hjp
          have := hcur j hjl
          have hjp' : j ≠ h.cnt := by rw [hcnt]; exact hjp
          cases hs : h.sel <;>
            simp_all [DBm.wbank, Function.update_of_ne hjp']
      · intro P hP
        simp only [hen, Bool.true_and, hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
          at hP
        have := hprev P hP
        rw [hcnt] at *
        cases hs : h.sel <;> simp_all [DBm.rbank, hlast]

theorem relDB_step (hN : 2 ≤ N) (h : DBm N α) (c : CS N α) (i : Inp α) (hb : Bool) (i' : Inp α) (hb' : Bool)
    (hR : RelDB h c i hb) (hnext : NextOK i hb i' hb') :
    RelDB (h.step .patched i) (c.step i hb) i' hb' := by
  rcases hR with ⟨hcnt, hseen, hcur, hprev⟩ | ⟨hc0, hs0, hse, hcond, hidle, hsy, hen⟩
  · by_cases hk : c.kind i hb = .heldIdle
    · obtain ⟨hsy, hen, hhb⟩ := (kind_heldIdle_iff c i hb).1 hk
      have hne : c.kind i hb ≠ .epochStart := by rw [hk]; decide
      by_cases hf : patchedFilter h.seen h.cnt i = true
      · right
        rw [CS.step_of_not_epoch c i hb hne]
        have hc := filter_heldIdle_cond c i (by rw [← hseen, ← hcnt]; exact hf) hen
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [DBm.step, addrSync, hf, cntNext]
        · simp [DBm.step, addrSync, hf]
        · simp [DBm.step, hsy]
        · simpa [CS.posA, hen] using hc
        · simp [hsy, hen]
        · exact (hnext ⟨hsy, hen, hhb⟩).1
        · exact (hnext ⟨hsy, hen, hhb⟩).2
      · left
        have hf' : patchedFilter h.seen h.cnt i = false := by simpa using hf
        have hseen1 : c.seen = true := by
          rw [← hseen]; unfold patchedFilter at hf'
          cases hss : h.seen <;> simp_all
        exact normDB_noreset h c i hb hcnt hcur hprev hf' hne (by simp [hseen, hseen1])
    · have hfe := filter_eq_epochStart c i hb hk
      rw [← hseen, ← hcnt] at hfe
      by_cases he : c.kind i hb = .epochStart
      · left
        exact normDB_reset h c i hb (by simp [hfe, he]) he
      · left
        have hf' : patchedFilter h.seen h.cnt i = false := by simp [hfe, he]
        have hseenStep : (h.seen || i.sync) = c.seen := by
          cases hs : i.sync
          · simp [hseen]
          · have : c.seen = true := by
              unfold CS.kind at hk he
              cases hss : c.seen <;> simp_all
            simp [hseen, this]
        exact normDB_noreset h c i hb hcnt hcur hprev hf' he hseenStep
  · have hcnt0 : h.cnt = 0 := Fin.ext (by simpa using hc0)
    cases hen' : i.en
    · have hhb : hb = true := by simpa [hen'] using hen
      have hk : c.kind i hb = .heldIdle := (kind_heldIdle_iff c i hb).2 ⟨hsy, hen', hhb⟩
      have hf : patchedFilter h.seen h.cnt i = false := by
        simp [patchedFilter, hse, hen', hcnt0]
      right
      rw [CS.step_of_not_epoch c i hb (by rw [hk]; decide)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [DBm.step, addrSync, hf, cntNext, hen', hc0]
      · simp [DBm.step, addrSync, hf, hs0, hen']
      · simp [DBm.step, hse]
      · simpa [CS.posA, hen'] using hcond
      · simp [hsy, hen']
      · exact (hnext ⟨hsy, hen', hhb⟩).1
      · exact (hnext ⟨hsy, hen', hhb⟩).2
    · have hk : c.kind i hb = .epochStart := kind_end_epochStart c i hb hsy hen' hcond
      have hf : patchedFilter h.seen h.cnt i = true := by
        simp [patchedFilter, hse, hen', hcnt0, hsy]; omega
      left
      exact normDB_reset h c i hb hf hk

/-- Output under the relation: the defined source frame read at `m pos`. -/
theorem relDB_out (m : Fin N → Fin N) (h : DBm N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hR : RelDB h c i hb) (P : Fin N → α) (hP : c.srcFrame i hb = some P) :
    h.out m i = some (P (m c.pos)) := by
  unfold CS.srcFrame at hP
  rcases hR with ⟨hcnt, _, _, hprev⟩ | ⟨_, _, _, hcond, hidle, hsy, _⟩
  · split_ifs at hP with hen
    simp [DBm.out, hen, hcnt, hprev P hP]
  · split_ifs at hP with hen h2
    have hk := kind_end_epochStart c i hb hsy hen hcond
    simp [hidle, hk] at h2

theorem relDB_run (hN : 2 ≤ N) (inp : ℕ → Inp α) (hb : ℕ → Bool) (hspec : HbSpec inp hb)
    (z cur0 : Fin N → α) :
    ∀ t, RelDB (run (DBm.step .patched) (DBm.init z) inp t) (crun hb (CS.init cur0) inp t)
      (inp t) (hb t) := by
  intro t
  induction t with
  | zero =>
    left
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro j hj; simp [crun, CS.init] at hj
    · intro P hP; cases hP
  | succ t ih => exact relDB_step hN _ _ _ _ _ _ ih (nextOK_of_spec inp hb hspec t)

/-- **C3 for the double-buffered path (patched), any per-cycle map.**  Whenever the contract
  defines the output of cycle `t` from source frame `P`, the block outputs `P (m t pos)`,
  where `m t` is the map memory as read in that cycle. -/
theorem db_correct (hN : 2 ≤ N) (m : ℕ → Fin N → Fin N) (inp : ℕ → Inp α) (hb : ℕ → Bool)
    (hspec : HbSpec inp hb) (z cur0 : Fin N → α) (t : ℕ) (P : Fin N → α)
    (hP : (crun hb (CS.init cur0) inp t).srcFrame (inp t) (hb t) = some P) :
    (run (DBm.step .patched) (DBm.init z) inp t).out (m t) (inp t) =
      some (P (m t (crun hb (CS.init cur0) inp t).pos)) :=
  relDB_out _ _ _ _ _ (relDB_run hN inp hb hspec z cur0 t) P hP

/-- **C3 for double_buffer = 1 with a ROM map (any function, not only permutations).** -/
theorem db_C3 (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α) (hb : ℕ → Bool)
    (hspec : HbSpec inp hb) (z cur0 : Fin N → α) :
    ∀ t v, (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some v →
      (run (DBm.step .patched) (DBm.init z) inp t).out map (inp t) = some v := by
  intro t v hv
  rw [CS.expected_eq] at hv
  cases hP : (crun hb (CS.init cur0) inp t).srcFrame (inp t) (hb t) with
  | none => simp [hP] at hv
  | some P =>
    simp only [hP, Option.map_some, Option.some.injEq] at hv
    rw [← hv]
    exact db_correct hN (fun _ => map) inp hb hspec z cur0 t P hP

/-! ### Stock vs patched (double buffer): identical on stock-legal inputs with `2 ∣ r` -/

/-- The DB control is the order-2 control. -/
theorem db_ctl_eq_o2 (v : Variant) (map : Equiv.Perm (Fin N)) (inp : ℕ → Inp α)
    (z ram0 : Fin N → α) (t : ℕ) :
    (run (DBm.step v) (DBm.init z) inp t).sel = (run (O2.step v map) (O2.init ram0) inp t).sel ∧
    (run (DBm.step v) (DBm.init z) inp t).cnt = (run (O2.step v map) (O2.init ram0) inp t).cnt ∧
    (run (DBm.step v) (DBm.init z) inp t).seen = (run (O2.step v map) (O2.init ram0) inp t).seen := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [run, DBm.step, O2.step, h1, h2, h3, and_self]

theorem stock_eq_patched_db (map : Equiv.Perm (Fin N)) (r : ℕ) (h2r : 2 ∣ r)
    (inp : ℕ → Inp α) (hL : StockLegal N r inp) (z : Fin N → α) :
    ∀ t, run (DBm.step .stock) (DBm.init z) inp t = run (DBm.step .patched) (DBm.init z) inp t := by
  have hctl : ∀ t, (run (DBm.step .stock) (DBm.init z) inp t).sel =
      (run (DBm.step .patched) (DBm.init z) inp t).sel ∧
      (run (DBm.step .stock) (DBm.init z) inp t).cnt =
      (run (DBm.step .patched) (DBm.init z) inp t).cnt ∧
      (run (DBm.step .stock) (DBm.init z) inp t).seen =
      (run (DBm.step .patched) (DBm.init z) inp t).seen := by
    intro t
    have hs := db_ctl_eq_o2 .stock map inp z z t
    have hp := db_ctl_eq_o2 .patched map inp z z t
    have he := stock_eq_patched_order2 map r h2r inp hL z t
    rw [he] at hs
    exact ⟨hs.1.trans hp.1.symm, hs.2.1.trans hp.2.1.symm, hs.2.2.trans hp.2.2.symm⟩
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hc := hctl (t + 1)
    simp only [run] at hc ⊢
    rw [ih] at hc ⊢
    dsimp only [DBm.step] at hc ⊢
    simp only [DBm.mk.injEq]
    exact ⟨hc.1, hc.2.1, trivial, trivial, trivial⟩

/-- Stock DB satisfies C3 on stock-legal inputs with even `r`. -/
theorem stock_db_C3_on_legal (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (r : ℕ) (h2r : 2 ∣ r)
    (inp : ℕ → Inp α) (hL : StockLegal N r inp) (hb : ℕ → Bool) (hspec : HbSpec inp hb)
    (z cur0 : Fin N → α) :
    ∀ t v, (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some v →
      (run (DBm.step .stock) (DBm.init z) inp t).out map (inp t) = some v := by
  intro t v hv
  rw [stock_eq_patched_db map r h2r inp hL z t]
  exact db_C3 hN map inp hb hspec z cur0 t v hv

end

end Reorder
