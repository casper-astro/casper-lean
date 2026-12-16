import CasperLean.Reorder.InPlace

/-!
# Order-2 path: correctness of the patched block for all inputs

The effective address table is `T = O2.addr map s` (= `id` when the counter's upper bit is 0,
`map` when it is 1).  The next frame's table is `T ∘ map` because `map ∘ map = 1`
(`compute_order(map) = 2`).  No commutation hypothesis is needed.
-/

namespace Reorder

variable {N : ℕ} {α : Type}

def NormO2 (map : Equiv.Perm (Fin N)) (h : O2 N α) (c : CS N α) : Prop :=
  h.cnt = c.pos ∧ h.seen = c.seen ∧ DI map (h.addr map) h.ram c.pos c.cur c.prev

def PendO2 (h : O2 N α) (c : CS N α) (i : Inp α) (hb : Bool) : Prop :=
  h.cnt.val = 0 ∧ h.sel = false ∧ h.seen = true ∧ (c.pos.val ≠ N - 1 ∨ c.seen = false) ∧
  c.idleSync = true ∧ i.sync = true ∧ (i.en = true ∨ hb = true)

def RelO2 (map : Equiv.Perm (Fin N)) (h : O2 N α) (c : CS N α) (i : Inp α) (hb : Bool) : Prop :=
  NormO2 map h c ∨ PendO2 h c i hb

theorem O2.addr_def (map : Equiv.Perm (Fin N)) (h : O2 N α) :
    h.addr map = fun j => if h.sel then map j else j := rfl

theorem O2.addr_injective (map : Equiv.Perm (Fin N)) (h : O2 N α) :
    Function.Injective (h.addr map) := by
  unfold O2.addr; cases h.sel
  · exact Function.injective_id
  · exact map.injective

section
variable [NeZero N]

theorem normO2_reset (map : Equiv.Perm (Fin N)) (h : O2 N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hf : patchedFilter h.seen h.cnt i = true) (hk : c.kind i hb = .epochStart) :
    NormO2 map (h.step .patched map i) (c.step i hb) := by
  have hs : i.sync = true := by unfold patchedFilter at hf; cases hs : i.sync <;> simp_all
  rw [CS.step_of_epoch c i hb hk]
  refine ⟨?_, ?_, ?_⟩
  · simp [O2.step, addrSync, hf, cntNext]
  · simp [O2.step, hs]
  · exact DI_fresh map _ (O2.addr_injective map _) _ _ (by simp) _

theorem relO2_step (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hinv : map * map = 1)
    (h : O2 N α) (c : CS N α)
    (i : Inp α) (hb : Bool) (i' : Inp α) (hb' : Bool)
    (hR : RelO2 map h c i hb) (hnext : NextOK i hb i' hb') :
    RelO2 map (h.step .patched map i) (c.step i hb) i' hb' := by
  rcases hR with ⟨hcnt, hseen, hDI⟩ | ⟨hc0, hs0, hse, hcond, hidle, hsy, hen⟩
  · -- Normal
    by_cases hk : c.kind i hb = .heldIdle
    · obtain ⟨hsy, hen, hhb⟩ := (kind_heldIdle_iff c i hb).1 hk
      have hne : c.kind i hb ≠ .epochStart := by rw [hk]; decide
      rw [CS.step_of_not_epoch c i hb hne]
      by_cases hf : patchedFilter h.seen h.cnt i = true
      · right
        have hc := filter_heldIdle_cond c i (by rw [← hseen, ← hcnt]; exact hf) hen
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [O2.step, addrSync, hf, cntNext]
        · simp [O2.step, addrSync, hf]
        · simp [O2.step, hsy]
        · simpa [CS.posA, hen] using hc
        · simp [hsy, hen]
        · exact hnext ⟨hsy, hen, hhb⟩
      · left
        have hf' : patchedFilter h.seen h.cnt i = false := by simpa using hf
        have hseen1 : c.seen = true := by
          rw [← hseen]; unfold patchedFilter at hf'
          cases hss : h.seen <;> simp_all
        refine ⟨?_, ?_, ?_⟩
        · simp [O2.step, addrSync, hf', cntNext, hen, CS.posA]; exact hcnt
        · simp [O2.step, hsy, hseen1]
        · simpa [O2.step, O2.addr_def, addrSync, hf', hen, CS.posA] using hDI
    · have hfe := filter_eq_epochStart c i hb hk
      rw [← hseen, ← hcnt] at hfe
      by_cases he : c.kind i hb = .epochStart
      · left
        exact normO2_reset map h c i hb (by simp [hfe, he]) he
      · left
        have hf' : patchedFilter h.seen h.cnt i = false := by simp [hfe, he]
        rw [CS.step_of_not_epoch c i hb he]
        have hseenStep : (h.seen || i.sync) = c.seen := by
          cases hs : i.sync
          · simp [hseen]
          · have : c.seen = true := by
              unfold CS.kind at hk he
              cases hss : c.seen <;> simp_all
            simp [hseen, this]
        obtain ⟨sel, cnt, ram, seen⟩ := h
        simp only at hcnt hseen hseenStep hf' hDI
        subst hcnt
        cases hen : i.en
        · refine ⟨?_, ?_, ?_⟩
          · simp [O2.step, addrSync, hf', cntNext, hen, CS.posA]
          · simpa [O2.step] using hseenStep
          · simpa [O2.step, O2.addr_def, addrSync, hf', hen, CS.posA] using hDI
        · have hposA : c.posA i = incr c.pos := by simp [CS.posA, hen]
          have hT : (O2.addr map (O2.mk sel c.pos ram seen)) =
              fun j => if sel then map j else j := rfl
          by_cases hlast : c.pos.val = N - 1
          · have hz : incr c.pos = 0 := Fin.ext (by simpa using (incr_eq_zero_iff c.pos).2 hlast)
            have hstep : (O2.mk sel c.pos ram seen).step .patched map i =
                O2.mk (!sel) 0 (Function.update ram (if sel then map c.pos else c.pos) i.din)
                  c.seen := by
              simp [O2.step, addrSync, hf', cntNext, hen, O2.addr, hseenStep, hlast, hz]
            have hprev : (if (true && decide (c.pos.val = N - 1)) = true then
                some (if true = true then Function.update c.cur c.pos i.din else c.cur) else c.prev)
                = some (Function.update c.cur c.pos i.din) := by simp [hlast]
            rw [hstep, hprev, hposA, hz]
            refine ⟨rfl, rfl, ?_⟩
            have hw := DI_wrap (T' := fun j => if (!sel) = true then map j else j) hDI i.din hlast
              (pos' := 0) (by simp) (O2.addr_injective map (O2.mk (!sel) 0 ram seen))
              (by
                intro j
                cases sel
                · simp [O2.addr]
                · have := congrArg (fun f : Equiv.Perm (Fin N) => f j) hinv
                  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
                  simp [O2.addr, this])
            simpa [O2.addr_def] using hw
          · have hpos' : (incr c.pos).val = c.pos.val + 1 := incr_val_of_lt _ hlast
            have hstep : (O2.mk sel c.pos ram seen).step .patched map i =
                O2.mk sel (incr c.pos) (Function.update ram (if sel then map c.pos else c.pos) i.din)
                  c.seen := by
              simp [O2.step, addrSync, hf', cntNext, hen, O2.addr, hseenStep, hlast]
            have hprev : (if (true && decide (c.pos.val = N - 1)) = true then
                some (if true = true then Function.update c.cur c.pos i.din else c.cur) else c.prev)
                = c.prev := by simp [hlast]
            rw [hstep, hprev, hposA]
            refine ⟨rfl, rfl, ?_⟩
            have hw := DI_step hDI i.din hpos'
            simpa [O2.addr_def] using hw
  · -- Pending
    have hcnt0 : h.cnt = 0 := Fin.ext (by simpa using hc0)
    cases hen' : i.en
    · have hhb : hb = true := by simpa [hen'] using hen
      have hk : c.kind i hb = .heldIdle := (kind_heldIdle_iff c i hb).2 ⟨hsy, hen', hhb⟩
      have hf : patchedFilter h.seen h.cnt i = false := by
        simp [patchedFilter, hse, hen', hcnt0]
      right
      rw [CS.step_of_not_epoch c i hb (by rw [hk]; decide)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [O2.step, addrSync, hf, cntNext, hen', hc0]
      · simp [O2.step, addrSync, hf, hs0, hen']
      · simp [O2.step, hse]
      · simpa [CS.posA, hen'] using hcond
      · simp [hsy, hen']
      · exact hnext ⟨hsy, hen', hhb⟩
    · have hk : c.kind i hb = .epochStart := kind_end_epochStart c i hb hsy hen' hcond
      have hf : patchedFilter h.seen h.cnt i = true := by
        simp [patchedFilter, hse, hen', hcnt0, hsy]; omega
      left
      exact normO2_reset map h c i hb hf hk

theorem relO2_out (map : Equiv.Perm (Fin N)) (h : O2 N α) (c : CS N α) (i : Inp α) (hb : Bool)
    (hR : RelO2 map h c i hb) (v : α) (hv : c.expected map i hb = some v) :
    h.out map i = some v := by
  rcases hR with ⟨hcnt, _, hDI⟩ | ⟨_, _, _, hcond, hidle, hsy, hen⟩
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
        simp [O2.out, hen, hcnt, this, hv]
  · unfold CS.expected at hv
    cases hen' : i.en
    · simp [hen'] at hv
    · have hk := kind_end_epochStart c i hb hsy hen' hcond
      simp [hen', hidle, hk] at hv

end

end Reorder
