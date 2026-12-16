import CasperLean.Blocks.BarrelSwitcherSpec

/-!
# Register-by-register refinement of the barrel-switcher model

Closed forms are derived from individual register transitions by induction on
the clock: the selector delay chain, the two `n`-stage sideband delays, and
every mux stage (`mux_history`). The stage-`n` closed form is then shown to be
the independent specification (`outputAt_refines_spec`) for every legal
configuration, every explicit initial state and every unbounded input history.
-/

namespace Casper.Blocks.BarrelSwitcher

theorem run_zero {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α) :
    run c init inputs 0 = init := rfl

theorem run_succ {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : run c init inputs (t + 1) = step c (run c init inputs t) (inputs t) := rfl

theorem step_mux {α : Type} (c : Config) (s : State α) (x : Input α) (j l : Nat) :
    (step c s x).mux j l =
      mux2 (sliceBit c.selWidth j (sliceInput s x j)) (stageInput s x j l)
        (stageInput s x j (d1Lane c.n j l)) := rfl

theorem sliceInput_one {α : Type} (s : State α) (x : Input α) :
    sliceInput s x 1 = x.sel := by
  unfold sliceInput
  rw [ite_eq_left (Nat.le_refl 1)]

theorem stageInput_one {α : Type} (s : State α) (x : Input α) :
    stageInput s x 1 = x.data := by
  unfold stageInput
  rw [ite_eq_left (Nat.le_refl 1)]

theorem sliceInput_succ_succ {α : Type} (s : State α) (x : Input α) (k : Nat) :
    sliceInput s x (k + 2) = s.selDelay (k + 1) := by
  have h : ¬ k + 2 ≤ 1 := by omega
  have e : k + 2 - 1 = k + 1 := by omega
  unfold sliceInput
  rw [ite_eq_right h, e]

theorem stageInput_succ_succ {α : Type} (s : State α) (x : Input α) (k : Nat) :
    stageInput s x (k + 2) = s.mux (k + 1) := by
  have h : ¬ k + 2 ≤ 1 := by omega
  have e : k + 2 - 1 = k + 1 := by omega
  unfold stageInput
  rw [ite_eq_right h, e]

/-- Generic history of a shift register loaded by `shiftIn` at every clock. -/
theorem shift_history {β : Type} (r : Nat → Nat → β) (x : Nat → β)
    (hstep : ∀ t, r (t + 1) = shiftIn (x t) (r t)) (t m : Nat) (hm : 1 ≤ m) :
    r t m = if m ≤ t then x (t - m) else r 0 (m - t) := by
  induction t generalizing m with
  | zero =>
    have h : ¬ m ≤ 0 := by omega
    rw [ite_eq_right h, Nat.sub_zero]
  | succ t ih =>
    rw [hstep t]
    unfold shiftIn
    by_cases h1 : m ≤ 1
    · have h2 : m ≤ t + 1 := by omega
      have h3 : t + 1 - m = t := by omega
      rw [ite_eq_left h1, ite_eq_left h2, h3]
    · have hm1 : 1 ≤ m - 1 := by omega
      rw [ite_eq_right h1, ih (m - 1) hm1]
      by_cases h2 : m - 1 ≤ t
      · have h3 : m ≤ t + 1 := by omega
        have h4 : t - (m - 1) = t + 1 - m := by omega
        rw [ite_eq_left h2, ite_eq_left h3, h4]
      · have h3 : ¬ m ≤ t + 1 := by omega
        have h4 : m - 1 - t = m - (t + 1) := by omega
        rw [ite_eq_right h2, ite_eq_right h3, h4]

/-- `Delay<m>` holds the `sel` word of clock `t - m`, or initial contents. -/
theorem selDelay_history {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t m : Nat) (hm : 1 ≤ m) :
    (run c init inputs t).selDelay m =
      if m ≤ t then (inputs (t - m)).sel else init.selDelay (m - t) :=
  shift_history (fun t => (run c init inputs t).selDelay) (fun t => (inputs t).sel)
    (fun _ => rfl) t m hm

/-- Stage `m` of `Delay_sync` holds `sync_in` of clock `t - m`. -/
theorem syncDelay_history {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t m : Nat) (hm : 1 ≤ m) :
    (run c init inputs t).syncDelay m =
      if m ≤ t then (inputs (t - m)).sync else init.syncDelay (m - t) :=
  shift_history (fun t => (run c init inputs t).syncDelay) (fun t => (inputs t).sync)
    (fun _ => rfl) t m hm

theorem step_denDelay_async {α : Type} (c : Config) (h : c.async = true) (s : State α)
    (x : Input α) : (step c s x).denDelay = shiftIn x.en s.denDelay := by
  simp [step, h]

/-- With `async` on, stage `m` of `den` holds `en` of clock `t - m`. -/
theorem denDelay_history {α : Type} (c : Config) (h : c.async = true) (init : State α)
    (inputs : Nat → Input α) (t m : Nat) (hm : 1 ≤ m) :
    (run c init inputs t).denDelay m =
      if m ≤ t then (inputs (t - m)).en else init.denDelay (m - t) :=
  shift_history (fun t => (run c init inputs t).denDelay) (fun t => (inputs t).en)
    (fun t => step_denDelay_async c h (run c init inputs t) (inputs t)) t m hm

/-- With `async` off there is no `den` block: its represented contents never change. -/
theorem denDelay_sync_mode {α : Type} (c : Config) (h : c.async = false) (init : State α)
    (inputs : Nat → Input α) (t : Nat) :
    (run c init inputs t).denDelay = init.denDelay := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ]
    simp [step, h, ih]

/-- Selector contributions of the mux stages `a+1 .. j` for the word `x`. -/
def offsetsUpTo (c : Config) (x a : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if a ≤ j then
      offsetsUpTo c x a j + selOffset (sliceBit c.selWidth (j + 1) x) (stride c.n (j + 1))
    else 0

theorem offsetsUpTo_succ_of_le (c : Config) (x a j : Nat) (h : a ≤ j) :
    offsetsUpTo c x a (j + 1) =
      offsetsUpTo c x a j + selOffset (sliceBit c.selWidth (j + 1) x) (stride c.n (j + 1)) := by
  simp only [offsetsUpTo, ite_eq_left h]

theorem offsetsUpTo_step (c : Config) (x a k : Nat) (h : a ≤ k + 1) :
    offsetsUpTo c x a (k + 2) =
      offsetsUpTo c x a (k + 1) +
        selOffset (sliceBit c.selWidth (k + 2) x) (stride c.n (k + 2)) :=
  offsetsUpTo_succ_of_le c x a (k + 1) h

theorem offsetsUpTo_one (c : Config) (x : Nat) :
    offsetsUpTo c x 0 1 = 0 + selOffset (sliceBit c.selWidth 1 x) (stride c.n 1) :=
  offsetsUpTo_succ_of_le c x 0 0 (Nat.le_refl 0)

theorem offsetsUpTo_self (c : Config) (x a : Nat) : offsetsUpTo c x a a = 0 := by
  cases a with
  | zero => rfl
  | succ k =>
    have h : ¬ k + 1 ≤ k := by omega
    simp only [offsetsUpTo, ite_eq_right h]

/-- Closed form of stage register `Mux<l+1>_<j>` at clock `t`: once filled
    it holds input frame `t - j` rotated by stages `1 .. j`; before that it
    holds the initial frame of stage `j - t` rotated by stages `j-t+1 .. j`
    under the selector word initially held with it in `Delay<j-t>`. -/
def stageValue {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (j t l : Nat) : α :=
  if j ≤ t then
    (inputs (t - j)).data ((l + offsetsUpTo c (inputs (t - j)).sel 0 j) % 2 ^ c.n)
  else
    init.mux (j - t) ((l + offsetsUpTo c (init.selDelay (j - t)) (j - t) j) % 2 ^ c.n)

theorem mux2_direct {α : Type} (N : Nat) (base : Nat → α) (b : Bool) (s l : Nat)
    (hl : l < N) :
    mux2 b (base l) (base ((l + s) % N)) = base ((l + (0 + selOffset b s)) % N) := by
  cases b with
  | false => rw [mux2_false, selOffset_false, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hl]
  | true => rw [mux2_true, selOffset_true, Nat.zero_add]

theorem mux2_rotated {α : Type} (N : Nat) (base : Nat → α) (b : Bool) (s R l : Nat) :
    mux2 b (base ((l + R) % N)) (base (((l + s) % N + R) % N)) =
      base ((l + (R + selOffset b s)) % N) := by
  cases b with
  | false => rw [mux2_false, selOffset_false, Nat.add_zero]
  | true => rw [mux2_true, selOffset_true, rotate_step]

/-- Every mux stage register, at every clock, for every configuration, initial
    state and input history (stage-by-stage refinement). -/
theorem mux_history {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : ∀ j l, 1 ≤ j → l < 2 ^ c.n →
      (run c init inputs t).mux j l = stageValue c init inputs j t l := by
  induction t with
  | zero =>
    intro j l hj hl
    have h : ¬ j ≤ 0 := by omega
    rw [run_zero]
    unfold stageValue
    rw [ite_eq_right h, Nat.sub_zero, offsetsUpTo_self, Nat.add_zero, Nat.mod_eq_of_lt hl]
  | succ t ih =>
    intro j l hj hl
    have hN : 0 < 2 ^ c.n := Nat.two_pow_pos c.n
    rw [run_succ, step_mux]
    by_cases hj1 : j = 1
    · subst hj1
      rw [sliceInput_one, stageInput_one]
      have h1 : 1 ≤ t + 1 := by omega
      have e : t + 1 - 1 = t := by omega
      unfold stageValue
      rw [ite_eq_left h1, e, offsetsUpTo_one]
      exact mux2_direct (2 ^ c.n) (inputs t).data (sliceBit c.selWidth 1 (inputs t).sel)
        (stride c.n 1) l hl
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have hd : d1Lane c.n (k + 2) l < 2 ^ c.n := Nat.mod_lt _ hN
      rw [sliceInput_succ_succ, stageInput_succ_succ]
      rw [ih (k + 1) l (by omega) hl, ih (k + 1) (d1Lane c.n (k + 2) l) (by omega) hd,
        selDelay_history c init inputs t (k + 1) (by omega)]
      by_cases hr : k + 1 ≤ t
      · have hr' : k + 2 ≤ t + 1 := by omega
        have e : t + 1 - (k + 2) = t - (k + 1) := by omega
        have hs : stageValue c init inputs (k + 2) (t + 1) l =
            (inputs (t - (k + 1))).data
              ((l + offsetsUpTo c (inputs (t - (k + 1))).sel 0 (k + 2)) % 2 ^ c.n) := by
          unfold stageValue
          rw [ite_eq_left hr', e]
        have ha : ∀ l', stageValue c init inputs (k + 1) t l' =
            (inputs (t - (k + 1))).data
              ((l' + offsetsUpTo c (inputs (t - (k + 1))).sel 0 (k + 1)) % 2 ^ c.n) := by
          intro l'
          unfold stageValue
          rw [ite_eq_left hr]
        rw [hs, ha l, ha (d1Lane c.n (k + 2) l), ite_eq_left hr,
          offsetsUpTo_step c _ 0 k (Nat.zero_le _)]
        exact mux2_rotated (2 ^ c.n) (inputs (t - (k + 1))).data
          (sliceBit c.selWidth (k + 2) (inputs (t - (k + 1))).sel) (stride c.n (k + 2))
          (offsetsUpTo c (inputs (t - (k + 1))).sel 0 (k + 1)) l
      · have hr' : ¬ k + 2 ≤ t + 1 := by omega
        have e : k + 2 - (t + 1) = k + 1 - t := by omega
        have hs : stageValue c init inputs (k + 2) (t + 1) l =
            init.mux (k + 1 - t)
              ((l + offsetsUpTo c (init.selDelay (k + 1 - t)) (k + 1 - t) (k + 2)) % 2 ^ c.n) := by
          unfold stageValue
          rw [ite_eq_right hr', e]
        have ha : ∀ l', stageValue c init inputs (k + 1) t l' =
            init.mux (k + 1 - t)
              ((l' + offsetsUpTo c (init.selDelay (k + 1 - t)) (k + 1 - t) (k + 1)) % 2 ^ c.n) := by
          intro l'
          unfold stageValue
          rw [ite_eq_right hr]
        rw [hs, ha l, ha (d1Lane c.n (k + 2) l), ite_eq_right hr,
          offsetsUpTo_step c _ (k + 1 - t) k (by omega)]
        exact mux2_rotated (2 ^ c.n) (init.mux (k + 1 - t))
          (sliceBit c.selWidth (k + 2) (init.selDelay (k + 1 - t))) (stride c.n (k + 2))
          (offsetsUpTo c (init.selDelay (k + 1 - t)) (k + 1 - t) (k + 1)) l

/-- Bit-level meaning of one mux stage: stage `m` contributes bit `n - m` of the
    selector field with weight `2^(n-m)`. -/
theorem selOffset_stage (c : Config) (x m : Nat) (hw : c.n ≤ c.selWidth) (h1 : 1 ≤ m)
    (hm : m ≤ c.n) :
    selOffset (sliceBit c.selWidth m x) (stride c.n m) =
      bitOffset (c.n - m) (selectorField c x) := by
  have hb : x.testBit (c.selWidth - m) =
      (topField c.selWidth c.n x).testBit (c.n - m) := testBit_eq_topField hw h1 hm
  have hs : 2 ^ c.n / 2 ^ m = 2 ^ (c.n - m) := stride_pow hm
  unfold selOffset sliceBit stride bitOffset selectorField
  rw [hb, hs]

theorem offsetsUpTo_field (c : Config) (x a : Nat) (hw : c.n ≤ c.selWidth) (j : Nat) :
    a ≤ j → j ≤ c.n →
      offsetsUpTo c x a j + selectorField c x % 2 ^ (c.n - j) =
        selectorField c x % 2 ^ (c.n - a) := by
  induction j with
  | zero =>
    intro ha _
    have h0 : a = 0 := by omega
    subst h0
    rw [offsetsUpTo_self, Nat.zero_add]
  | succ j ih =>
    intro ha hj
    by_cases h : a ≤ j
    · rw [offsetsUpTo_succ_of_le c x a j h, selOffset_stage c x (j + 1) hw (by omega) hj]
      have hsplit := bitOffset_split (c.n - (j + 1)) (selectorField c x)
      have e : c.n - (j + 1) + 1 = c.n - j := by omega
      rw [e] at hsplit
      have ih' := ih h (by omega)
      omega
    · have h0 : a = j + 1 := by omega
      subst h0
      rw [offsetsUpTo_self, Nat.zero_add]

/-- All `n` stages together rotate by the complete selector field. -/
theorem offsets_full (c : Config) (x : Nat) (hw : c.n ≤ c.selWidth) :
    offsetsUpTo c x 0 c.n = selectorField c x % 2 ^ c.n := by
  have h := offsetsUpTo_field c x 0 hw c.n (Nat.zero_le _) (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.add_zero, Nat.sub_zero] at h
  exact h

/-- The last `t` stages rotate by the low `t` bits of the selector field. -/
theorem offsets_fill (c : Config) (x t : Nat) (hw : c.n ≤ c.selWidth) (ht : t ≤ c.n) :
    offsetsUpTo c x (c.n - t) c.n = selectorField c x % 2 ^ t := by
  have h := offsetsUpTo_field c x (c.n - t) hw c.n (Nat.sub_le _ _) (Nat.le_refl _)
  have e : c.n - (c.n - t) = t := by omega
  rw [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.add_zero, e] at h
  exact h

theorem outputAt_data {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (t l : Nat) (hl : l < 2 ^ c.n) :
    (outputAt c init inputs t).data l = specData c init inputs t l := by
  have h := mux_history c init inputs t c.n l hc.1 hl
  show (run c init inputs t).mux c.n l = specData c init inputs t l
  rw [h]
  unfold stageValue specData rotateIndex
  by_cases ht : c.n ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, offsets_full c _ hc.2, Nat.add_mod_mod]
  · rw [ite_eq_right ht, ite_eq_right ht, offsets_fill c _ t hc.2 (by omega)]

theorem outputAt_sync {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (t : Nat) :
    (outputAt c init inputs t).syncOut = specSync c init inputs t :=
  syncDelay_history c init inputs t c.n hc.1

theorem outputAt_dvalid {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (t : Nat) :
    (outputAt c init inputs t).dvalid = specDvalid c init inputs t := by
  show dvalidOf c.async ((run c init inputs t).denDelay c.n) =
    dvalidOf c.async (specLatched c.n init.denDelay (fun k => (inputs k).en) t)
  cases h : c.async with
  | false => rfl
  | true => exact congrArg (dvalidOf true) (denDelay_history c h init inputs t c.n hc.1)

/-- End-to-end refinement: every public output of the register model equals the
    independent specification, at every clock, for every legal configuration,
    explicit initial state and unbounded input history. -/
theorem outputAt_refines_spec {α : Type} (c : Config) (hc : Legal c) (init : State α)
    (inputs : Nat → Input α) (t : Nat) :
    (outputAt c init inputs t).syncOut = (spec c init inputs t).syncOut ∧
    (outputAt c init inputs t).dvalid = (spec c init inputs t).dvalid ∧
    ∀ l, l < 2 ^ c.n → (outputAt c init inputs t).data l = (spec c init inputs t).data l :=
  ⟨outputAt_sync c hc init inputs t, outputAt_dvalid c hc init inputs t,
    fun l hl => outputAt_data c hc init inputs t l hl⟩

end Casper.Blocks.BarrelSwitcher
