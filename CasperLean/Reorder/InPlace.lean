import CasperLean.Reorder.Basic

/-!
# In-place path (order > 2): correctness of the patched block for all inputs

Simulation relation between the hardware model `IP` and the contract `CS`.
* `NormIP`: counter = contract position, `sync_seen` = `seen_sync`, and the RAM / address
  table invariant `DI` with an effective table `T` that is injective and commutes with `map`.
* `PendIP`: inside a held run (C1.2b) whose idle cycles already reset the address state;
  the contract will start an epoch at the run's last (enabled) cycle.
-/

namespace Reorder

variable {N : ℕ} {α : Type}

def NormIP (map : Equiv.Perm (Fin N)) (h : IP N α) (c : CS N α) : Prop :=
  h.cnt = c.pos ∧ h.seen = c.seen ∧
  ∃ T : Fin N → Fin N, DI map T h.ram c.pos c.cur c.prev ∧
    (∀ j, T (map j) = map (T j)) ∧
    (h.src = false → T = id ∧ c.prev = none) ∧
    (∀ j : Fin N, c.pos.val ≤ j.val → h.addr j = T j) ∧
    (∀ j : Fin N, j.val < c.pos.val → h.cm j = map (T j))

def PendIP (h : IP N α) (c : CS N α) (i : Inp α) (hb : Bool) : Prop :=
  h.cnt.val = 0 ∧ h.src = false ∧ h.seen = true ∧ (c.pos.val ≠ N - 1 ∨ c.seen = false) ∧
  c.idleSync = true ∧ i.sync = true ∧ (i.en = true ∨ hb = true)

def RelIP (map : Equiv.Perm (Fin N)) (h : IP N α) (c : CS N α) (i : Inp α) (hb : Bool) : Prop :=
  NormIP map h c ∨ PendIP h c i hb

/-- Held-run continuation: an idle held cycle is followed by a sync cycle that is either
  the enabled end of the run or another idle held cycle. -/
def NextOK (i : Inp α) (hb : Bool) (i' : Inp α) (hb' : Bool) : Prop :=
  (i.sync = true ∧ i.en = false ∧ hb = true) → i'.sync = true ∧ (i'.en = true ∨ hb' = true)

section
variable [NeZero N]

theorem CS.step_of_epoch (c : CS N α) (i : Inp α) (hb : Bool) (hk : c.kind i hb = .epochStart) :
    c.step i hb = CS.mk 0 true
      (if i.en then Function.update c.cur c.pos i.din else c.cur)
      none (i.sync && !i.en) := by
  simp [CS.step, hk]

theorem CS.step_of_not_epoch (c : CS N α) (i : Inp α) (hb : Bool)
    (hk : c.kind i hb ≠ .epochStart) :
    c.step i hb = CS.mk (c.posA i) c.seen
      (if i.en then Function.update c.cur c.pos i.din else c.cur)
      (if i.en && decide (c.pos.val = N - 1) then
                some (if i.en then Function.update c.cur c.pos i.din else c.cur) else c.prev)
      (i.sync && !i.en) := by
  simp only [CS.step, hk, ite_false]

theorem kind_heldIdle_iff (c : CS N α) (i : Inp α) (hb : Bool) :
    c.kind i hb = .heldIdle ↔ (i.sync = true ∧ i.en = false ∧ hb = true) := by
  unfold CS.kind
  cases i.sync <;> cases i.en <;> cases hb <;> simp <;> split_ifs <;> simp

theorem kind_sync (c : CS N α) (i : Inp α) (hb : Bool) (hk : c.kind i hb ≠ .none) :
    i.sync = true := by
  unfold CS.kind at hk; cases hs : i.sync <;> simp_all

/-- A reset (filter fires, contract starts an epoch) re-establishes `NormIP` with `T = id`,
  whatever `current_map` and the RAM contain. -/
theorem normIP_reset (map : Equiv.Perm (Fin N)) (h : IP N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hf : patchedFilter h.seen h.cnt i = true) (hk : c.kind i hb = .epochStart) :
    NormIP map (h.step .patched map i) (c.step i hb) := by
  have hs : i.sync = true := by unfold patchedFilter at hf; cases hs : i.sync <;> simp_all
  rw [CS.step_of_epoch c i hb hk]
  refine ⟨?_, ?_, id, ?_, ?_, ?_, ?_, ?_⟩
  · simp [IP.step, addrSync, hf, cntNext]
  · simp [IP.step, hs]
  · exact DI_fresh map id Function.injective_id _ _ (by simp) _
  · intro j; rfl
  · intro _; exact ⟨rfl, rfl⟩
  · intro j _; simp [IP.step, addrSync, hf, IP.addr]
  · intro j hj; simp at hj

theorem relIP_step (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (h : IP N α) (c : CS N α)
    (i : Inp α) (hb : Bool) (i' : Inp α) (hb' : Bool)
    (hR : RelIP map h c i hb) (hnext : NextOK i hb i' hb') :
    RelIP map (h.step .patched map i) (c.step i hb) i' hb' := by
  rcases hR with ⟨hcnt, hseen, T, hDI, hcomm, hsrc, haddr, hcm⟩ |
                 ⟨hc0, hs0, hse, hcond, hidle, hsy, hen⟩
  · -- Normal
    by_cases hk : c.kind i hb = .heldIdle
    · obtain ⟨hsy, hen, hhb⟩ := (kind_heldIdle_iff c i hb).1 hk
      have hne : c.kind i hb ≠ .epochStart := by rw [hk]; decide
      rw [CS.step_of_not_epoch c i hb hne]
      by_cases hf : patchedFilter h.seen h.cnt i = true
      · -- idle cycles of a resetting held run: enter Pending
        right
        have hc := filter_heldIdle_cond c i (by rw [← hseen, ← hcnt]; exact hf) hen
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [IP.step, addrSync, hf, cntNext]
        · simp [IP.step, addrSync, hf]
        · simp [IP.step, hsy]
        · simpa [CS.posA, hen] using hc
        · simp [hsy, hen]
        · exact hnext ⟨hsy, hen, hhb⟩
      · -- filter quiet: `seen` was already set, nothing else changes
        left
        have hf' : patchedFilter h.seen h.cnt i = false := by simpa using hf
        have hseen1 : c.seen = true := by
          rw [← hseen]; unfold patchedFilter at hf'
          cases hss : h.seen <;> simp_all
        refine ⟨?_, ?_, T, ?_, hcomm, ?_, ?_, ?_⟩
        · simp [IP.step, addrSync, hf', cntNext, hen, CS.posA]; exact hcnt
        · simp [IP.step, hsy, hseen1]
        · simpa [IP.step, hen, CS.posA] using hDI
        · intro h1; simpa [hen] using hsrc (by simpa [IP.step, addrSync, hf', hen] using h1)
        · intro j hj
          have := haddr j (by simpa [CS.posA, hen] using hj)
          simpa [IP.step, IP.addr, addrSync, hf', hen] using this
        · intro j hj
          simpa [IP.step, hen] using hcm j (by simpa [CS.posA, hen] using hj)
    · have hfe := filter_eq_epochStart c i hb hk
      rw [← hseen, ← hcnt] at hfe
      by_cases he : c.kind i hb = .epochStart
      · left
        exact normIP_reset map h c i hb (by simp [hfe, he]) he
      · left
        have hf' : patchedFilter h.seen h.cnt i = false := by simp [hfe, he]
        rw [CS.step_of_not_epoch c i hb he]
        have hseenStep : (h.seen || i.sync) = c.seen := by
          cases hs : i.sync
          · simp [hseen]
          · -- an aligned/gap-before-last sync needs `seen`
            have : c.seen = true := by
              unfold CS.kind at hk he
              cases hss : c.seen <;> simp_all
            simp [hseen, this]
        cases hen : i.en
        · -- idle cycle, no reset: nothing moves
          refine ⟨?_, ?_, T, ?_, hcomm, ?_, ?_, ?_⟩
          · simp [IP.step, addrSync, hf', cntNext, hen, CS.posA]; exact hcnt
          · simpa [IP.step] using hseenStep
          · simpa [IP.step, hen, CS.posA] using hDI
          · intro h1; simpa [hen] using hsrc (by simpa [IP.step, addrSync, hf', hen] using h1)
          · intro j hj
            have := haddr j (by simpa [CS.posA, hen] using hj)
            simpa [IP.step, IP.addr, addrSync, hf', hen] using this
          · intro j hj
            simpa [IP.step, hen] using hcm j (by simpa [CS.posA, hen] using hj)
        · -- enabled sample at position pos, no reset
          obtain ⟨cnt, src, cm, ram, seen⟩ := h
          simp only at hcnt hseen hseenStep hf' haddr hcm hsrc hDI
          subst hcnt
          have hstep : (IP.mk c.pos src cm ram seen).step .patched map i =
              IP.mk (incr c.pos) (if c.pos.val = N - 1 then true else src)
                (Function.update cm c.pos (map (if src = true then cm c.pos else c.pos)))
                (Function.update ram (if src = true then cm c.pos else c.pos) i.din) c.seen := by
            simp [IP.step, addrSync, hf', cntNext, hen, IP.addr, hseenStep]
          have haddr' : ∀ j : Fin N, c.pos.val ≤ j.val → (if src = true then cm j else j) = T j :=
            fun j hj => by simpa [IP.addr] using haddr j hj
          have hapos : (if src = true then cm c.pos else c.pos) = T c.pos := haddr' c.pos le_rfl
          rw [hstep, hapos]
          have hposA : c.posA i = incr c.pos := by simp [CS.posA, hen]
          by_cases hlast : c.pos.val = N - 1
          · -- wrap: next table is map ∘ T (= T ∘ map, since T commutes with map)
            have hTinj := hDI.1
            have hz : incr c.pos = 0 := Fin.ext (by simpa using (incr_eq_zero_iff c.pos).2 hlast)
            have hprev : (if (true && decide (c.pos.val = N - 1)) = true then
                some (if true = true then Function.update c.cur c.pos i.din else c.cur) else c.prev)
                = some (Function.update c.cur c.pos i.din) := by simp [hen, hlast]
            rw [hprev, hposA, hz]
            refine ⟨rfl, rfl, fun j => map (T j), ?_, ?_, ?_, ?_, ?_⟩
            · have hw := DI_wrap (T' := fun j => map (T j)) hDI i.din hlast
                (pos' := 0) (by simp)
                (fun a b e => hTinj (map.injective e)) (fun j => (hcomm j).symm)
              simpa [hen] using hw
            · intro j; simp [hcomm]
            · intro h1; simp [hlast] at h1
            · intro j _
              simp only [IP.addr, hlast, if_true]
              by_cases hj : j = c.pos
              · subst hj; simp
              · rw [Function.update_of_ne hj]
                have hjl : j.val < c.pos.val := by
                  have := j.isLt
                  have : j.val ≠ c.pos.val := fun e => hj (Fin.ext e)
                  omega
                exact hcm j hjl
            · intro j hj; simp at hj
          · -- no wrap
            have hpos' : (incr c.pos).val = c.pos.val + 1 := incr_val_of_lt _ hlast
            have hprev : (if (true && decide (c.pos.val = N - 1)) = true then
                some (if true = true then Function.update c.cur c.pos i.din else c.cur) else c.prev)
                = c.prev := by simp [hlast]
            rw [hprev, hposA]
            refine ⟨rfl, rfl, T, ?_, hcomm, ?_, ?_, ?_⟩
            · have hw := DI_step hDI i.din hpos'
              simpa [hen] using hw
            · intro h1
              have h1' : src = false := by simpa [hlast] using h1
              exact hsrc h1'
            · intro j hj
              simp only at hj; rw [hpos'] at hj
              have hjne : j ≠ c.pos := by
                intro e; rw [e] at hj; omega
              have := haddr' j (by omega)
              show (if (if c.pos.val = N - 1 then true else src) = true then
                  Function.update cm c.pos (map (T c.pos)) j else j) = T j
              simp only [hlast, ite_false]
              cases hs : src
              · simpa [hs] using this
              · simp only [ite_true]
                rw [Function.update_of_ne hjne]
                simpa [hs] using this
            · intro j hj
              simp only at hj; rw [hpos'] at hj
              show Function.update cm c.pos (map (T c.pos)) j = map (T j)
              by_cases hjp : j = c.pos
              · rw [hjp, Function.update_self]
              · rw [Function.update_of_ne hjp]
                have : j.val ≠ c.pos.val := fun e => hjp (Fin.ext e)
                exact hcm j (by omega)
  · -- Pending
    have hseenC : c.kind i hb = .epochStart ∨ c.kind i hb = .heldIdle := by
      cases hen' : i.en
      · right; simp only [hen', Bool.false_eq_true, false_or] at hen
        exact (kind_heldIdle_iff c i hb).2 ⟨hsy, hen', hen⟩
      · left; exact kind_end_epochStart c i hb hsy hen' hcond
    have hcnt0 : h.cnt = 0 := Fin.ext (by simpa using hc0)
    cases hen' : i.en
    · -- another idle cycle of the held run
      have hk : c.kind i hb = .heldIdle := by
        rcases hseenC with h1 | h1
        · exfalso; unfold CS.kind at h1; simp [hen', hsy] at h1; split_ifs at h1 <;> simp_all
        · exact h1
      have hhb : hb = true := ((kind_heldIdle_iff c i hb).1 hk).2.2
      have hf : patchedFilter h.seen h.cnt i = false := by
        simp [patchedFilter, hse, hen', hcnt0]
      right
      rw [CS.step_of_not_epoch c i hb (by rw [hk]; decide)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [IP.step, addrSync, hf, cntNext, hen', hc0]
      · simp [IP.step, addrSync, hf, hs0, hen']
      · simp [IP.step, hse]
      · simpa [CS.posA, hen'] using hcond
      · simp [hsy, hen']
      · exact hnext ⟨hsy, hen', hhb⟩
    · -- the enabled cycle that ends the run: both reset
      have hk : c.kind i hb = .epochStart := kind_end_epochStart c i hb hsy hen' hcond
      have hf : patchedFilter h.seen h.cnt i = true := by
        simp [patchedFilter, hse, hen', hcnt0, hsy]; omega
      left
      exact normIP_reset map h c i hb hf hk

/-- Output correctness from the relation (C3.1): a defined expected output is produced. -/
theorem relIP_out (map : Equiv.Perm (Fin N)) (h : IP N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hR : RelIP map h c i hb) (v : α) (hv : c.expected map i hb = some v) :
    h.out i = some v := by
  rcases hR with ⟨hcnt, _, T, hDI, _, _, haddr, _⟩ | ⟨_, _, _, hcond, hidle, hsy, hen⟩
  · unfold CS.expected at hv
    cases hen : i.en
    · simp [hen] at hv
    · simp only [hen, if_true] at hv
      split_ifs at hv
      cases hp : c.prev with
      | none => simp [hp] at hv
      | some P =>
        simp [hp] at hv
        have := DI_read hDI hp
        simp [IP.out, hen, hcnt, haddr c.pos le_rfl, this, hv]
  · unfold CS.expected at hv
    cases hen' : i.en
    · simp [hen'] at hv
    · have hk := kind_end_epochStart c i hb hsy hen' hcond
      simp [hen', hidle, hk] at hv

end

end Reorder
