import CasperLean.Mathlib

/-!
# L5 stream composition: fft_wideband_real → fft_unscrambler (sync/en cadence)

Mechanizes the four pen-and-paper steps of `L5_RESULTS.md` §3.2:
  (i)   K ⇒ P            : `K_to_P`, `blockK_on`, `blockK_first_on`, `blockK_off`, `blockK_first_off`
  (ii)  pure delay keeps P: `delay_P`, `link_on`, `link_off`
  (iii) KB1+KB2+KB3 ⇒ P   : `KB_to_P`
  (iv)  chain             : `fft_to_unscrambler_on`, `fft_to_unscrambler_off`, `end_to_end_on`, `end_to_end_off`

Every monitor below is a literal transcription of the SystemVerilog harness monitors used by the SBY jobs
(`tools/gen_c.py`, `gen_k.py`, `gen_bs.py`, `gen_a.py`): one Lean time step = one clock edge, registers start
at their Verilog initial values, `reg [LB-1:0]` arithmetic is `% N` with `N = 2^LB`.
The SBY results are imported as hypotheses (their prefix-form verdicts imply the global forms used here).
-/

namespace L5

/-! ## Streams -/

/-- number of enabled cycles in `[0, t)` -/
def cnt (e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cnt e t + (if e t then 1 else 0)

/-- pure delay by `L` cycles, zero-filled (`reg [L-1:0] sh = 0; sh <= {sh, x}`, read `sh[L-1]`) -/
def dly (L : ℕ) (x : ℕ → Bool) (t : ℕ) : Bool := decide (L ≤ t) && x (t - L)

/-- the same for a word (`reg [LB*L-1:0] ph = 0`) -/
def dlyN (L : ℕ) (x : ℕ → ℕ) (t : ℕ) : ℕ := if L ≤ t then x (t - L) else 0

/-- the constant-1 enable of an async-off FFT (no `en` port) -/
def one : ℕ → Bool := fun _ => true

theorem cnt_succ_true {e : ℕ → Bool} {t : ℕ} (h : e t = true) : cnt e (t + 1) = cnt e t + 1 := by
  simp [cnt, h]

theorem cnt_succ_false {e : ℕ → Bool} {t : ℕ} (h : e t = false) : cnt e (t + 1) = cnt e t := by
  simp [cnt, h]

theorem cnt_dly (L : ℕ) (e : ℕ → Bool) : ∀ t, cnt (dly L e) t = cnt e (t - L)
  | 0 => by simp [cnt]
  | t + 1 => by
    have ih := cnt_dly L e t
    by_cases h : L ≤ t
    · have h1 : t + 1 - L = (t - L) + 1 := by omega
      rw [h1]
      simp [cnt, ih, dly, h]
    · have h1 : t + 1 - L = 0 := by omega
      have h2 : t - L = 0 := by omega
      rw [h1]
      rw [h2] at ih
      simp [cnt, ih, dly, h]

theorem cnt_one : ∀ t, cnt one t = t
  | 0 => rfl
  | t + 1 => by simp [cnt, one, cnt_one t]

/-! ## Inter-block obligation P (the `MON` harness monitor) -/

/-- `i_seen` : set on the first enabled sync -/
def mseen (s e : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => mseen s e t || (e t && s t)

/-- `i_pos` : on en, first sync → 0, else +1 (mod N) -/
def mpos (N : ℕ) (s e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if e t then (if s t && !mseen s e t then 0 else (mpos N s e t + 1) % N) else mpos N s e t

/-- harness `ipw` : input-numbered position of the current input sample (first sync = N-1) -/
def mipw (N : ℕ) (s e : ℕ → Bool) (t : ℕ) : ℕ :=
  if s t && !mseen s e t then N - 1 else mpos N s e t

/-- harness seen-proxy `(i_seen || s_in)` -/
def msp (s e : ℕ → Bool) (t : ℕ) : Bool := mseen s e t || s t

/-- P = the harness assumptions A1 (`!s || e`) and A2 (`!(i_seen && s) || i_pos == N-1`), at every step -/
def P (N : ℕ) (s e : ℕ → Bool) : Prop :=
  ∀ t, (s t = true → e t = true) ∧ (mseen s e t = true → s t = true → mpos N s e t = N - 1)

/-- ghost register (proof only): `cnt e` at the first sync, mod N -/
def mbase (N : ℕ) (s e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if e t && s t && !mseen s e t then cnt e (t + 1) % N else mbase N s e t

section MON
variable {N : ℕ} {s e : ℕ → Bool}

theorem mpos_lt (hN : 0 < N) : ∀ t, mpos N s e t < N
  | 0 => hN
  | t + 1 => by
    have ih : mpos N s e t < N := mpos_lt hN t
    simp only [mpos]
    split_ifs <;> first | exact hN | exact Nat.mod_lt _ hN | exact ih

theorem m_stable {a : ℕ} (h : mseen s e a = true) :
    ∀ b, a ≤ b → mseen s e b = true ∧ mbase N s e b = mbase N s e a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ b _ ih =>
    refine ⟨by simp [mseen, ih.1], ?_⟩
    simp [mbase, ih.1, ih.2]

theorem m_inv : ∀ t, mseen s e t = true → mpos N s e t + mbase N s e t ≡ cnt e t [MOD N]
  | 0 => by simp [mseen]
  | t + 1 => by
    intro h
    cases hs : mseen s e t
    · -- the first sync is at t
      have h' : e t = true ∧ s t = true := by simpa [mseen, hs] using h
      simp only [mpos, mbase, h'.1, h'.2, hs]
      simpa using Nat.mod_modEq (cnt e (t + 1)) N
    · have ih := m_inv t hs
      cases he : e t
      · simp only [mpos, mbase, he, cnt_succ_false he]
        simpa using ih
      · simp only [mpos, mbase, he, hs, cnt_succ_true he]
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and]
        calc (mpos N s e t + 1) % N + mbase N s e t ≡ (mpos N s e t + 1) + mbase N s e t [MOD N] :=
              (Nat.mod_modEq _ _).add_right _
          _ = (mpos N s e t + mbase N s e t) + 1 := by ring
          _ ≡ cnt e t + 1 [MOD N] := ih.add_right 1

theorem m_loc (hN : 0 < N) (u : ℕ) (he : e u = true) (hsp : msp s e u = true) :
    mseen s e (u + 1) = true ∧ mipw N s e u + 1 + mbase N s e (u + 1) ≡ cnt e (u + 1) [MOD N] := by
  cases hs : mseen s e u
  · have hsu : s u = true := by simpa [msp, hs] using hsp
    refine ⟨by simp [mseen, hs, he, hsu], ?_⟩
    simp only [mipw, mbase, hs, he, hsu, Bool.not_false, Bool.and_self, ite_true]
    have : N - 1 + 1 = N := by omega
    rw [this]
    unfold Nat.ModEq
    rw [Nat.add_mod_left, Nat.mod_mod]
  · refine ⟨by simp [mseen, hs], ?_⟩
    have ih := m_inv (N := N) u hs
    simp only [mipw, mbase, hs, he, cnt_succ_true he, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false]
    calc mpos N s e u + 1 + mbase N s e u = (mpos N s e u + mbase N s e u) + 1 := by ring
      _ ≡ cnt e u + 1 [MOD N] := ih.add_right 1

theorem m_exists : ∀ t, mseen s e t = true →
    ∃ u, u < t ∧ e u = true ∧ s u = true ∧ mbase N s e t = cnt e (u + 1) % N
  | 0 => by simp [mseen]
  | t + 1 => by
    intro h
    cases hs : mseen s e t
    · have h' : e t = true ∧ s t = true := by simpa [mseen, hs] using h
      exact ⟨t, Nat.lt_succ_self t, h'.1, h'.2, by simp [mbase, h'.1, h'.2, hs]⟩
    · obtain ⟨u, hu, h1, h2, h3⟩ := m_exists t hs
      exact ⟨u, by omega, h1, h2, by simp [mbase, hs, h3]⟩

end MON

/-- generic form of the position-consistency argument: two enabled, seen samples with the same harness
position have enabled-sample counts congruent mod N -/
theorem cons_of_loc {N : ℕ} {e sp seen : ℕ → Bool} {ipw base : ℕ → ℕ}
    (hst : ∀ a b, a ≤ b → seen a = true → base b = base a)
    (hloc : ∀ u, e u = true → sp u = true →
      seen (u + 1) = true ∧ ipw u + 1 + base (u + 1) ≡ cnt e (u + 1) [MOD N])
    {u v : ℕ} (hu : e u = true) (hsu : sp u = true) (hv : e v = true) (hsv : sp v = true)
    (hi : ipw u = ipw v) : cnt e (u + 1) ≡ cnt e (v + 1) [MOD N] := by
  obtain ⟨su, cu⟩ := hloc u hu hsu
  obtain ⟨sv, cv⟩ := hloc v hv hsv
  have hb : base (u + 1) = base (v + 1) := by
    rcases le_total (u + 1) (v + 1) with h | h
    · exact (hst _ _ h su).symm
    · exact hst _ _ h sv
  rw [hi, hb] at cu
  exact cu.symm.trans cv

theorem mcons {N : ℕ} {s e : ℕ → Bool} (hN : 0 < N) {u v : ℕ}
    (hu : e u = true) (hsu : msp s e u = true) (hv : e v = true) (hsv : msp s e v = true)
    (hi : mipw N s e u = mipw N s e v) : cnt e (u + 1) ≡ cnt e (v + 1) [MOD N] :=
  cons_of_loc (seen := mseen s e) (base := mbase N s e)
    (fun _ b hab h => (m_stable h b hab).2) (fun u he hsp => m_loc hN u he hsp) hu hsu hv hsv hi

/-- P ⇐ syncs enabled and all at one enabled-count residue -/
theorem P_of_count {N c : ℕ} {s e : ℕ → Bool} (hN : 0 < N) (hA1 : ∀ t, s t = true → e t = true)
    (hc : ∀ t, s t = true → cnt e (t + 1) ≡ c [MOD N]) : P N s e := by
  intro t
  refine ⟨hA1 t, ?_⟩
  intro hseen hs
  obtain ⟨u, _, _, hsu, hb⟩ := m_exists (N := N) t hseen
  have hinv := m_inv (N := N) t hseen
  have key : mpos N s e t + 1 + mbase N s e t ≡ 0 + mbase N s e t [MOD N] := by
    calc mpos N s e t + 1 + mbase N s e t = (mpos N s e t + mbase N s e t) + 1 := by ring
      _ ≡ cnt e t + 1 [MOD N] := hinv.add_right 1
      _ = cnt e (t + 1) := (cnt_succ_true (hA1 t hs)).symm
      _ ≡ c [MOD N] := hc t hs
      _ ≡ cnt e (u + 1) [MOD N] := (hc u hsu).symm
      _ ≡ cnt e (u + 1) % N [MOD N] := (Nat.mod_modEq _ _).symm
      _ = 0 + mbase N s e t := by rw [hb]; ring
  have h0 := Nat.ModEq.add_right_cancel' _ key
  have hlt := mpos_lt (s := s) (e := e) hN t
  unfold Nat.ModEq at h0
  rw [Nat.zero_mod] at h0
  have hd := Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- P ⇒ all syncs at one enabled-count residue -/
theorem count_of_P {N : ℕ} {s e : ℕ → Bool} (hN : 0 < N) (hP : P N s e) :
    ∃ c, ∀ t, s t = true → cnt e (t + 1) ≡ c [MOD N] := by
  have key : ∀ t, s t = true → e t = true ∧ msp s e t = true ∧ mipw N s e t = N - 1 := by
    intro t ht
    refine ⟨(hP t).1 ht, by simp [msp, ht], ?_⟩
    cases hs : mseen s e t
    · simp [mipw, hs, ht]
    · simp [mipw, hs, (hP t).2 hs ht]
  by_cases h : ∃ t, s t = true
  · obtain ⟨t0, h0⟩ := h
    refine ⟨cnt e (t0 + 1), fun t ht => ?_⟩
    obtain ⟨a1, a2, a3⟩ := key t ht
    obtain ⟨b1, b2, b3⟩ := key t0 h0
    exact mcons hN a1 a2 b1 b2 (a3.trans b3.symm)
  · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ h⟩

/-! ## Enable relations -/

/-- `dv` is `e` delayed by `L` (async on) or both are constant 1 (async off), as far as counting goes -/
def EnRel (L : ℕ) (e dv : ℕ → Bool) : Prop :=
  (∀ t, L ≤ t → dv t = true → e (t - L) = true) ∧
    ∃ δ, ∀ t, L ≤ t → cnt dv (t + 1) = cnt e (t + 1 - L) + δ

theorem enrel_dly (L : ℕ) (e : ℕ → Bool) : EnRel L e (dly L e) := by
  refine ⟨fun t _ h => by simp [dly] at h; exact h.2, 0, fun t _ => ?_⟩
  rw [cnt_dly]; simp

theorem enrel_one (L : ℕ) : EnRel L one one := by
  refine ⟨fun _ _ _ => rfl, L, fun t hL => ?_⟩
  rw [cnt_one, cnt_one]; omega

theorem P_out {N c L : ℕ} {e so dv : ℕ → Bool} (hN : 0 < N) (hen : EnRel L e dv)
    (hA1 : ∀ t, so t = true → dv t = true)
    (hc : ∀ t, so t = true → L ≤ t ∧ cnt e (t + 1 - L) ≡ c [MOD N]) : P N so dv := by
  obtain ⟨_, δ, hδ⟩ := hen
  refine P_of_count (c := c + δ) hN hA1 fun t ht => ?_
  obtain ⟨hL, hct⟩ := hc t ht
  rw [hδ t hL]
  exact hct.add_right δ

/-! ## (i) K ⇒ P -/

/-- the K guarantee as asserted by the async-on K jobs: `o_A1 && EQ_EN && (!s_out || (seen_d && pos_d == OC))` -/
def KGon (L OC : ℕ) (ipw : ℕ → ℕ) (sp e so dv : ℕ → Bool) : Prop :=
  ∀ t, (so t = true → dv t = true) ∧ dv t = dly L e t ∧
    (so t = true → dly L sp t = true ∧ dlyN L ipw t = OC)

/-- the K guarantee of the async-off K jobs (`e ≡ dv ≡ 1`, so `o_A1`, `EQ_EN` are trivial) -/
def KGoff (L OC : ℕ) (ipw : ℕ → ℕ) (sp so : ℕ → Bool) : Prop :=
  ∀ t, so t = true → dly L sp t = true ∧ dlyN L ipw t = OC

theorem K_to_P {N L OC : ℕ} {ipw : ℕ → ℕ} {sp e so dv : ℕ → Bool} (hN : 0 < N)
    (hcons : ∀ u v, e u = true → sp u = true → e v = true → sp v = true → ipw u = ipw v →
      cnt e (u + 1) ≡ cnt e (v + 1) [MOD N])
    (hen : EnRel L e dv) (hA1 : ∀ t, so t = true → dv t = true)
    (hK : ∀ t, so t = true → dly L sp t = true ∧ dlyN L ipw t = OC) : P N so dv := by
  have key : ∀ t, so t = true → L ≤ t ∧ e (t - L) = true ∧ sp (t - L) = true ∧ ipw (t - L) = OC := by
    intro t ht
    obtain ⟨h1, h2⟩ := hK t ht
    simp only [dly, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [dlyN, h1.1, ite_true] at h2
    exact ⟨h1.1, hen.1 t h1.1 (hA1 t ht), h1.2, h2⟩
  by_cases h : ∃ t, so t = true
  · obtain ⟨t0, h0⟩ := h
    obtain ⟨b0, b1, b2, b3⟩ := key t0 h0
    refine P_out (c := cnt e (t0 - L + 1)) hN hen hA1 fun t ht => ?_
    obtain ⟨a0, a1, a2, a3⟩ := key t ht
    refine ⟨a0, ?_⟩
    rw [show t + 1 - L = t - L + 1 by omega]
    exact hcons _ _ a1 a2 b1 b2 (a3.trans b3.symm)
  · exact P_out (c := 0) hN hen hA1 fun t ht => absurd ⟨t, ht⟩ h

theorem blockK_on {N L OC : ℕ} {si ei so eo : ℕ → Bool} (hN : 0 < N)
    (hK : KGon L OC (mipw N si ei) (msp si ei) ei so eo) : P N so eo := by
  have hdv : eo = dly L ei := funext fun t => (hK t).2.1
  refine K_to_P (sp := msp si ei) (ipw := mipw N si ei) (e := ei) hN
    (fun _ _ a b c d h => mcons hN a b c d h) (hdv ▸ enrel_dly L ei) (fun t => (hK t).1)
    (fun t => (hK t).2.2)

theorem blockK_off {N L OC : ℕ} {si so : ℕ → Bool} (hN : 0 < N)
    (hK : KGoff L OC (mipw N si one) (msp si one) so) : P N so one :=
  K_to_P (sp := msp si one) (ipw := mipw N si one) (e := one) hN
    (fun _ _ a b c d h => mcons hN a b c d h) (enrel_one L) (fun _ _ => rfl) hK

/-! ## (ii) a pure delay of (sync, en) keeps P -/

theorem delay_P {N L : ℕ} {s e so dv : ℕ → Bool} (hN : 0 < N) (hP : P N s e) (hen : EnRel L e dv)
    (hs : ∀ t, so t = dly L s t) (hA1 : ∀ t, so t = true → dv t = true) : P N so dv := by
  obtain ⟨c, hc⟩ := count_of_P hN hP
  refine P_out (c := c) hN hen hA1 fun t ht => ?_
  rw [hs t] at ht
  simp only [dly, Bool.and_eq_true, decide_eq_true_eq] at ht
  refine ⟨ht.1, ?_⟩
  rw [show t + 1 - L = t - L + 1 by omega]
  exact hc _ ht.2

theorem link_on {N : ℕ} (L : ℕ) {s e : ℕ → Bool} (hN : 0 < N) (hP : P N s e) :
    P N (dly L s) (dly L e) :=
  delay_P hN hP (enrel_dly L e) (fun _ => rfl) fun t ht => by
    simp only [dly, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    exact ⟨ht.1, (hP _).1 ht.2⟩

theorem link_off {N : ℕ} (L : ℕ) {s : ℕ → Bool} (hN : 0 < N) (hP : P N s one) :
    P N (dly L s) one :=
  delay_P hN hP (enrel_one L) (fun _ => rfl) fun _ _ => rfl

/-! ## FFT input domain (the `FIN` monitor of `fft_stage_1`'s harness) -/

structure FS where
  seen : Bool
  gp : Bool
  pos : ℕ

/-- one clock edge of `f_seen, gpend, fpos` -/
def fstep (N : ℕ) (s e : Bool) (x : FS) : FS :=
  if e then
    (if x.seen then ⟨true, false, (x.pos + 1) % N⟩
     else if s then ⟨true, false, 0⟩
     else if x.gp then ⟨true, false, 1 % N⟩
     else ⟨false, false, x.pos⟩)
  else ⟨x.seen, x.gp || s, x.pos⟩

def fst (N : ℕ) (s e : ℕ → Bool) : ℕ → FS
  | 0 => ⟨false, false, 0⟩
  | t + 1 => fstep N (s t) (e t) (fst N s e t)

/-- `hold <= f_seen && s_in && !e_in && fpos == N-1` -/
def fhold (N : ℕ) (s e : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => (fst N s e t).seen && s t && !e t && decide ((fst N s e t).pos = N - 1)

/-- FA1 ∧ FA2 ∧ FA3 at every step (the FFT input domain) -/
def FA (N : ℕ) (s e : ℕ → Bool) : Prop :=
  ∀ t, ((fst N s e t).seen = true → s t = true → e t = true → (fst N s e t).pos = N - 1) ∧
    ((fst N s e t).seen = true → s t = true → e t = false →
      (fst N s e t).pos = 0 ∨ (fst N s e t).pos = N - 1) ∧
    (fhold N s e t = true → s t = true)

/-- harness `ipw = !f_seen ? (s_in ? N-1 : 0) : fpos` -/
def fipw (N : ℕ) (s e : ℕ → Bool) (t : ℕ) : ℕ :=
  if (fst N s e t).seen then (fst N s e t).pos else (if s t then N - 1 else 0)

/-- harness seen-proxy `(f_seen || s_in || gpend)` -/
def fsp (N : ℕ) (s e : ℕ → Bool) (t : ℕ) : Bool := (fst N s e t).seen || s t || (fst N s e t).gp

def fbase (N : ℕ) (s e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if e t && !(fst N s e t).seen then
      (if s t then cnt e (t + 1) % N else if (fst N s e t).gp then cnt e t % N else fbase N s e t)
    else fbase N s e t

section FIN
variable {N : ℕ} {s e : ℕ → Bool}

theorem f_stable {a : ℕ} (h : (fst N s e a).seen = true) :
    ∀ b, a ≤ b → (fst N s e b).seen = true ∧ fbase N s e b = fbase N s e a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ b _ ih =>
    constructor
    · simp only [fst, fstep]
      split_ifs <;> simp_all
    · simp [fbase, ih.1, ih.2]

theorem f_inv : ∀ t, (fst N s e t).seen = true →
    (fst N s e t).pos + fbase N s e t ≡ cnt e t [MOD N]
  | 0 => by simp [fst]
  | t + 1 => by
    intro h
    cases he : e t
    · have h' : (fst N s e t).seen = true := by simpa [fst, fstep, he] using h
      have ih := f_inv t h'
      simp only [fst, fstep, fbase, he, cnt_succ_false he, Bool.false_and, Bool.false_eq_true,
        ite_false]
      exact ih
    · cases hs0 : (fst N s e t).seen
      · cases hst : s t
        · cases hg : (fst N s e t).gp
          · simp [fst, fstep, he, hs0, hst, hg] at h
          · simp only [fst, fstep, fbase, he, hs0, hst, hg, cnt_succ_true he, Bool.not_false,
              Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
            calc 1 % N + cnt e t % N ≡ 1 + cnt e t % N [MOD N] := (Nat.mod_modEq _ _).add_right _
              _ ≡ 1 + cnt e t [MOD N] := (Nat.mod_modEq _ _).add_left _
              _ = cnt e t + 1 := by ring
        · simp only [fst, fstep, fbase, he, hs0, hst, cnt_succ_true he, Bool.not_false,
            Bool.and_self, ite_true, Bool.false_eq_true, ite_false, zero_add]
          exact Nat.mod_modEq _ _
      · have ih := f_inv t hs0
        simp only [fst, fstep, fbase, he, hs0, cnt_succ_true he, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ite_false, ite_true]
        calc (( fst N s e t).pos + 1) % N + fbase N s e t
            ≡ ((fst N s e t).pos + 1) + fbase N s e t [MOD N] := (Nat.mod_modEq _ _).add_right _
          _ = ((fst N s e t).pos + fbase N s e t) + 1 := by ring
          _ ≡ cnt e t + 1 [MOD N] := ih.add_right 1

theorem f_loc (hN : 0 < N) (u : ℕ) (he : e u = true) (hsp : fsp N s e u = true) :
    (fst N s e (u + 1)).seen = true ∧ fipw N s e u + 1 + fbase N s e (u + 1) ≡ cnt e (u + 1) [MOD N] := by
  cases hs0 : (fst N s e u).seen
  · cases hst : s u
    · have hg : (fst N s e u).gp = true := by simpa [fsp, hs0, hst] using hsp
      refine ⟨by simp [fst, fstep, he, hs0, hst, hg], ?_⟩
      simp only [fipw, fbase, he, hs0, hst, hg, cnt_succ_true he, Bool.not_false, Bool.and_self,
        ite_true, Bool.false_eq_true, ite_false, zero_add]
      calc 1 + cnt e u % N ≡ 1 + cnt e u [MOD N] := (Nat.mod_modEq _ _).add_left _
        _ = cnt e u + 1 := by ring
    · refine ⟨by simp [fst, fstep, he, hs0, hst], ?_⟩
      simp only [fipw, fbase, he, hs0, hst, Bool.not_false, Bool.and_self, ite_true,
        Bool.false_eq_true, ite_false]
      rw [show N - 1 + 1 = N by omega]
      unfold Nat.ModEq
      rw [Nat.add_mod_left, Nat.mod_mod]
  · refine ⟨(f_stable (N := N) hs0 (u + 1) (Nat.le_succ u)).1, ?_⟩
    have ih := f_inv (N := N) u hs0
    simp only [fipw, fbase, he, hs0, cnt_succ_true he, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, ite_true]
    calc (fst N s e u).pos + 1 + fbase N s e u = ((fst N s e u).pos + fbase N s e u) + 1 := by ring
      _ ≡ cnt e u + 1 [MOD N] := ih.add_right 1

theorem fcons (hN : 0 < N) {u v : ℕ}
    (hu : e u = true) (hsu : fsp N s e u = true) (hv : e v = true) (hsv : fsp N s e v = true)
    (hi : fipw N s e u = fipw N s e v) : cnt e (u + 1) ≡ cnt e (v + 1) [MOD N] :=
  cons_of_loc (seen := fun t => (fst N s e t).seen) (base := fbase N s e)
    (fun _ b hab h => (f_stable h b hab).2) (fun u he hsp => f_loc hN u he hsp) hu hsu hv hsv hi

end FIN

/-- a pure delay of the FFT input (zero-filled prefix) keeps it inside the FFT input domain -/
theorem fst_shift {N L : ℕ} {s e s' e' : ℕ → Bool} (h0 : ∀ t, t < L → s' t = false)
    (h1 : ∀ t, s' (t + L) = s t) (h2 : ∀ t, e' (t + L) = e t) :
    (∀ t, t ≤ L → fst N s' e' t = ⟨false, false, 0⟩) ∧ ∀ t, fst N s' e' (t + L) = fst N s e t := by
  have p1 : ∀ t, t ≤ L → fst N s' e' t = ⟨false, false, 0⟩ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hs : s' t = false := h0 t (by omega)
      simp only [fst, ih (by omega), hs]
      cases e' t <;> simp [fstep]
  refine ⟨p1, ?_⟩
  intro t
  induction t with
  | zero => simpa [fst] using p1 L le_rfl
  | succ t ih =>
    rw [show t + 1 + L = (t + L) + 1 by omega]
    simp only [fst, ih, h1, h2]

theorem FA_shift {N L : ℕ} {s e s' e' : ℕ → Bool} (h0 : ∀ t, t < L → s' t = false)
    (h1 : ∀ t, s' (t + L) = s t) (h2 : ∀ t, e' (t + L) = e t) (hFA : FA N s e) : FA N s' e' := by
  obtain ⟨p1, p2⟩ := fst_shift (N := N) h0 h1 h2
  have hold0 : ∀ t, t ≤ L → fhold N s' e' t = false := by
    intro t ht
    cases t with
    | zero => rfl
    | succ u => simp [fhold, p1 u (by omega)]
  intro t
  by_cases ht : t < L
  · have hz := p1 t (le_of_lt ht)
    refine ⟨fun h => by simp [hz] at h, fun h => by simp [hz] at h, fun h => ?_⟩
    rw [hold0 t (le_of_lt ht)] at h; exact absurd h (by simp)
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + L := ⟨t - L, by omega⟩
    obtain ⟨a1, a2, a3⟩ := hFA u
    rw [p2 u, h1 u, h2 u]
    refine ⟨a1, a2, fun h => ?_⟩
    cases u with
    | zero => rw [zero_add, hold0 L le_rfl] at h; exact absurd h (by simp)
    | succ v =>
      rw [show v + 1 + L = (v + L) + 1 by omega] at h
      simp only [fhold, p2 v, h1 v, h2 v] at h
      exact a3 (by simpa [fhold] using h)

theorem FA_dly_on {N : ℕ} (L : ℕ) {s e : ℕ → Bool} (hFA : FA N s e) : FA N (dly L s) (dly L e) :=
  FA_shift (L := L) (fun t ht => by simp [dly]; omega) (fun t => by simp [dly]) (fun t => by simp [dly]) hFA

theorem FA_dly_off {N : ℕ} (L : ℕ) {s : ℕ → Bool} (hFA : FA N s one) : FA N (dly L s) one :=
  FA_shift (L := L) (fun t ht => by simp [dly]; omega) (fun t => by simp [dly]) (fun _ => rfl) hFA

theorem blockK_first_on {N L OC : ℕ} {si ei so eo : ℕ → Bool} (hN : 0 < N)
    (hK : KGon L OC (fipw N si ei) (fsp N si ei) ei so eo) : P N so eo := by
  have hdv : eo = dly L ei := funext fun t => (hK t).2.1
  exact K_to_P (sp := fsp N si ei) (ipw := fipw N si ei) (e := ei) hN
    (fun _ _ a b c d h => fcons hN a b c d h) (hdv ▸ enrel_dly L ei) (fun t => (hK t).1)
    (fun t => (hK t).2.2)

theorem blockK_first_off {N L OC : ℕ} {si so : ℕ → Bool} (hN : 0 < N)
    (hK : KGoff L OC (fipw N si one) (fsp N si one) so) : P N so one :=
  K_to_P (sp := fsp N si one) (ipw := fipw N si one) (e := one) hN
    (fun _ _ a b c d h => fcons hN a b c d h) (enrel_one L) (fun _ _ => rfl) hK

/-! ## (iii) bi_real_unscr_4x async: KB1 + KB2 + KB3 ⇒ P -/

/-- en-gated shift register of the KB2 harness: `reg [L-1:0] r = 0; if (e) r <= {r, i};` ; `sr e i t k = r[k]` -/
def sr (e i : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | t + 1, 0 => if e t then i t else sr e i t 0
  | t + 1, k + 1 => if e t then sr e i t k else sr e i t (k + 1)

theorem sr_spec {e i : ℕ → Bool} : ∀ t k, sr e i t k = true →
    ∃ w, w < t ∧ e w = true ∧ i w = true ∧ cnt e t = cnt e (w + 1) + k
  | 0, _ => by simp [sr]
  | t + 1, 0 => by
    intro h
    cases he : e t
    · simp only [sr, he, Bool.false_eq_true, ite_false] at h
      obtain ⟨w, hw, h1, h2, h3⟩ := sr_spec t 0 h
      exact ⟨w, by omega, h1, h2, by rw [cnt_succ_false he]; exact h3⟩
    · simp only [sr, he, ite_true] at h
      exact ⟨t, Nat.lt_succ_self t, he, h, rfl⟩
  | t + 1, k + 1 => by
    intro h
    cases he : e t
    · simp only [sr, he, Bool.false_eq_true, ite_false] at h
      obtain ⟨w, hw, h1, h2, h3⟩ := sr_spec t (k + 1) h
      exact ⟨w, by omega, h1, h2, by rw [cnt_succ_false he]; exact h3⟩
    · simp only [sr, he, ite_true] at h
      obtain ⟨w, hw, h1, h2, h3⟩ := sr_spec t k h
      exact ⟨w, by omega, h1, h2, by rw [cnt_succ_true he, h3]; ring⟩

theorem KB_to_P {N D0 C1 Ls M : ℕ} {s e den0 den4 d2 l1 srlo so dv : ℕ → Bool} (hN : 0 < N)
    (KB1 : ∀ t, l1 t = (srlo t && den0 t) ∧ den0 t = dly D0 e t ∧ den4 t = dly D0 e t ∧
      ((d2 t && den0 t) = true → dly D0 (msp s e) t = true ∧ dlyN D0 (mipw N s e) t = C1))
    (hLs : 0 < Ls) (KB2 : ∀ t, srlo t = sr den0 d2 t (Ls - 1))
    (KB3 : ∀ t, so t = dly M l1 t ∧ dv t = dly M den4 t) : P N so dv := by
  have hden : den0 = dly D0 e := funext fun t => (KB1 t).2.1
  have h40 : den4 = den0 := funext fun t => (KB1 t).2.2.1.trans (KB1 t).2.1.symm
  have hl1 : ∀ t, l1 t = true → den0 t = true := fun t h => by
    rw [(KB1 t).1] at h; simp at h; exact h.2
  -- every l1 pulse: the SRL output is a KB1-sampled sync Ls enabled den0 cycles back
  have key : ∀ t, l1 t = true → ∃ u, e u = true ∧ msp s e u = true ∧ mipw N s e u = C1 ∧
      cnt den0 (t + 1) = cnt e (u + 1) + Ls := by
    intro t ht
    have h' := ht
    rw [(KB1 t).1] at h'
    simp only [Bool.and_eq_true] at h'
    rw [KB2 t] at h'
    obtain ⟨w, _, hw0, hw2, hcw⟩ := sr_spec t (Ls - 1) h'.1
    obtain ⟨k1, k2⟩ := (KB1 w).2.2.2 (by simp [hw0, hw2])
    simp only [dly, Bool.and_eq_true, decide_eq_true_eq] at k1
    simp only [dlyN, k1.1, ite_true] at k2
    have hew : e (w - D0) = true := by
      have := hw0; rw [(KB1 w).2.1] at this; simp [dly] at this; exact this.2
    refine ⟨w - D0, hew, k1.2, k2, ?_⟩
    rw [cnt_succ_true h'.2, hcw, hden, cnt_dly, show w + 1 - D0 = w - D0 + 1 by omega]
    omega
  have Pl1 : P N l1 den0 := by
    by_cases h : ∃ t, l1 t = true
    · obtain ⟨t0, h0⟩ := h
      obtain ⟨u0, b1, b2, b3, b4⟩ := key t0 h0
      refine P_of_count (c := cnt e (u0 + 1) + Ls) hN hl1 fun t ht => ?_
      obtain ⟨u, a1, a2, a3, a4⟩ := key t ht
      rw [a4]
      exact (mcons hN a1 a2 b1 b2 (a3.trans b3.symm)).add_right Ls
    · exact P_of_count (c := 0) hN hl1 fun t ht => absurd ⟨t, ht⟩ h
  have hdv : dv = dly M den0 := funext fun t => by rw [(KB3 t).2, h40]
  refine delay_P hN Pl1 (hdv ▸ enrel_dly M den0) (fun t => (KB3 t).1) fun t ht => ?_
  rw [(KB3 t).1] at ht
  rw [hdv]
  simp only [dly, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  exact ⟨ht.1, hl1 _ ht.2⟩

/-! ## Part A's input assumption (the `gen_a` monitor: every sync resets `ipos`) -/

def apos (N : ℕ) (s e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if e t then (if s t then 0 else (apos N s e t + 1) % N) else apos N s e t

/-- Part A's `assume (!sync_i || en_i)` and `assume (!(sync_i && in_seen) || ipos == N-1)` at every step
(`in_seen` is `mseen`: set on the first enabled sync) -/
def PA (N : ℕ) (s e : ℕ → Bool) : Prop :=
  ∀ t, (s t = true → e t = true) ∧ (mseen s e t = true → s t = true → apos N s e t = N - 1)

theorem PA_of_P {N : ℕ} {s e : ℕ → Bool} (hN : 0 < N) (hP : P N s e) : PA N s e := by
  have heq : ∀ t, apos N s e t = mpos N s e t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [apos, mpos, ih]
      cases he : e t <;> cases hs : s t <;> cases hm : mseen s e t <;> simp
      rw [(hP t).2 hm hs, show N - 1 + 1 = N by omega, Nat.mod_self]
  intro t
  exact ⟨(hP t).1, fun h1 h2 => (heq t).trans ((hP t).2 h1 h2)⟩

/-! ## (iv) the chain -/

/-- **Async on.** Blocks `k = 0 … S-1` are `fft_stage_(k+1)`, block `S` is `bi_real_unscr_4x`, block `S+1` is
`fft_direct`; `(si k, ei k)` / `(so k, eo k)` are block `k`'s (sync, en) / (sync_out, dvalid) ports;
`(su, eu)` are `fft_unscrambler`'s (sync, en). `Lin` is the pure delay from the FFT input to `fft_stage_1` and `Lk k` the pure delay on the link leaving block `k`
(all 0 in the default netlists, where C_CONN proves plain equality; `dly 0 x = x`). -/
theorem fft_to_unscrambler_on (N S LS D0 C1 Ls M Lin : ℕ) (LE OC Lk : ℕ → ℕ)
    (sf ef su eu : ℕ → Bool) (si ei so eo : ℕ → ℕ → Bool) (den0 den4 d2 l1 srlo : ℕ → Bool)
    (hN : 0 < N) (hS : 0 < S)
    -- C_CONN (and its delayed form for non-zero inter-block latencies)
    (C0 : si 0 = dly Lin sf ∧ ei 0 = dly Lin ef)
    (C : ∀ k, k ≤ S → si (k + 1) = dly (Lk k) (so k) ∧ ei (k + 1) = dly (Lk k) (eo k))
    (CU : su = dly (Lk (S + 1)) (so (S + 1)) ∧ eu = dly (Lk (S + 1)) (eo (S + 1)))
    -- K_fft_stage_1 (assumes FA1–FA3)
    (K1 : FA N (si 0) (ei 0) → KGon (LE 0) (OC 0) (fipw N (si 0) (ei 0)) (fsp N (si 0) (ei 0)) (ei 0) (so 0) (eo 0))
    -- K_fft_stage_k, k ≥ 2 (assume P)
    (K : ∀ k, 0 < k → k < S → P N (si k) (ei k) →
      KGon (LE k) (OC k) (mipw N (si k) (ei k)) (msp (si k) (ei k)) (ei k) (so k) (eo k))
    -- KB1 (assumes P), KB2 + KB3 composed with the bi_real-internal wiring (C_CONNBI)
    (KB1 : P N (si S) (ei S) → ∀ t, l1 t = (srlo t && den0 t) ∧ den0 t = dly D0 (ei S) t ∧
      den4 t = dly D0 (ei S) t ∧ ((d2 t && den0 t) = true →
        dly D0 (msp (si S) (ei S)) t = true ∧ dlyN D0 (mipw N (si S) (ei S)) t = C1))
    (hLs : 0 < Ls) (KB2 : ∀ t, srlo t = sr den0 d2 t (Ls - 1))
    (KB3 : ∀ t, so S t = dly M l1 t ∧ eo S t = dly M den4 t)
    -- D_fft_direct
    (D : ∀ t, so (S + 1) t = dly LS (si (S + 1)) t ∧ eo (S + 1) t = dly LS (ei (S + 1)) t)
    -- the FFT input domain
    (hFA : FA N sf ef) :
    PA N su eu := by
  have link : ∀ k, k ≤ S + 1 → P N (so k) (eo k) → P N (dly (Lk k) (so k)) (dly (Lk k) (eo k)) :=
    fun k _ h => link_on (Lk k) hN h
  have P0 : P N (so 0) (eo 0) := blockK_first_on hN (K1 (by rw [C0.1, C0.2]; exact FA_dly_on Lin hFA))
  have Pk : ∀ k, 1 ≤ k → k ≤ S → P N (si k) (ei k) := by
    intro k hk1 hkS
    induction k, hk1 using Nat.le_induction with
    | base =>
      rw [(C 0 (Nat.zero_le _)).1, (C 0 (Nat.zero_le _)).2]
      exact link 0 (Nat.zero_le _) P0
    | succ k hk ih =>
      have hPk := ih (by omega)
      have hPo := blockK_on hN (K k (by omega) (by omega) hPk)
      rw [(C k (by omega)).1, (C k (by omega)).2]
      exact link k (by omega) hPo
  have PS := Pk S hS le_rfl
  have PbO : P N (so S) (eo S) := KB_to_P hN (KB1 PS) hLs KB2 KB3
  have PdI : P N (si (S + 1)) (ei (S + 1)) := by
    rw [(C S le_rfl).1, (C S le_rfl).2]; exact link S (by omega) PbO
  have PdO : P N (so (S + 1)) (eo (S + 1)) := by
    have h1 : so (S + 1) = dly LS (si (S + 1)) := funext fun t => (D t).1
    have h2 : eo (S + 1) = dly LS (ei (S + 1)) := funext fun t => (D t).2
    rw [h1, h2]; exact link_on LS hN PdI
  rw [CU.1, CU.2]
  exact PA_of_P hN (link (S + 1) le_rfl PdO)

/-- **Async off.** No `en` ports: every enable is the constant 1 (`one`); block `S` (`bi_real_unscr_4x`)
is an ordinary K job. -/
theorem fft_to_unscrambler_off (N S LS Lin : ℕ) (LE OC Lk : ℕ → ℕ) (sf su : ℕ → Bool) (si so : ℕ → ℕ → Bool)
    (hN : 0 < N) (hS : 0 < S)
    (C0 : si 0 = dly Lin sf) (C : ∀ k, k ≤ S → si (k + 1) = dly (Lk k) (so k))
    (CU : su = dly (Lk (S + 1)) (so (S + 1)))
    (K1 : FA N (si 0) one → KGoff (LE 0) (OC 0) (fipw N (si 0) one) (fsp N (si 0) one) (so 0))
    (K : ∀ k, 0 < k → k ≤ S → P N (si k) one →
      KGoff (LE k) (OC k) (mipw N (si k) one) (msp (si k) one) (so k))
    (D : ∀ t, so (S + 1) t = dly LS (si (S + 1)) t)
    (hFA : FA N sf one) :
    PA N su one := by
  have P0 : P N (so 0) one := blockK_first_off hN (K1 (by rw [C0]; exact FA_dly_off Lin hFA))
  have Pk : ∀ k, 1 ≤ k → k ≤ S + 1 → P N (si k) one := by
    intro k hk1 hkS
    induction k, hk1 using Nat.le_induction with
    | base => rw [C 0 (Nat.zero_le _)]; exact link_off _ hN P0
    | succ k hk ih =>
      have hPo := blockK_off hN (K k (by omega) (by omega) (ih (by omega)))
      rw [C k (by omega)]; exact link_off _ hN hPo
  have PdO : P N (so (S + 1)) one := by
    have h1 : so (S + 1) = dly LS (si (S + 1)) := funext D
    rw [h1]; exact link_off LS hN (Pk (S + 1) (by omega) le_rfl)
  rw [CU]
  exact PA_of_P hN (link_off _ hN PdO)

/-- **End to end (async on).** `PartA` is the Part A SBY verdict on the `fft_unscrambler` netlist
(`assume A1, A2 ⇒ assert all_ok` at every step), `Q` its conclusion. -/
theorem end_to_end_on (N S LS D0 C1 Ls M Lin : ℕ) (LE OC Lk : ℕ → ℕ)
    (sf ef su eu : ℕ → Bool) (si ei so eo : ℕ → ℕ → Bool) (den0 den4 d2 l1 srlo : ℕ → Bool)
    (Q : Prop) (hN : 0 < N) (hS : 0 < S)
    (C0 : si 0 = dly Lin sf ∧ ei 0 = dly Lin ef)
    (C : ∀ k, k ≤ S → si (k + 1) = dly (Lk k) (so k) ∧ ei (k + 1) = dly (Lk k) (eo k))
    (CU : su = dly (Lk (S + 1)) (so (S + 1)) ∧ eu = dly (Lk (S + 1)) (eo (S + 1)))
    (K1 : FA N (si 0) (ei 0) → KGon (LE 0) (OC 0) (fipw N (si 0) (ei 0)) (fsp N (si 0) (ei 0)) (ei 0) (so 0) (eo 0))
    (K : ∀ k, 0 < k → k < S → P N (si k) (ei k) →
      KGon (LE k) (OC k) (mipw N (si k) (ei k)) (msp (si k) (ei k)) (ei k) (so k) (eo k))
    (KB1 : P N (si S) (ei S) → ∀ t, l1 t = (srlo t && den0 t) ∧ den0 t = dly D0 (ei S) t ∧
      den4 t = dly D0 (ei S) t ∧ ((d2 t && den0 t) = true →
        dly D0 (msp (si S) (ei S)) t = true ∧ dlyN D0 (mipw N (si S) (ei S)) t = C1))
    (hLs : 0 < Ls) (KB2 : ∀ t, srlo t = sr den0 d2 t (Ls - 1))
    (KB3 : ∀ t, so S t = dly M l1 t ∧ eo S t = dly M den4 t)
    (D : ∀ t, so (S + 1) t = dly LS (si (S + 1)) t ∧ eo (S + 1) t = dly LS (ei (S + 1)) t)
    (PartA : PA N su eu → Q)
    (hFA : FA N sf ef) : Q :=
  PartA (fft_to_unscrambler_on N S LS D0 C1 Ls M Lin LE OC Lk sf ef su eu si ei so eo den0 den4 d2 l1 srlo
    hN hS C0 C CU K1 K KB1 hLs KB2 KB3 D hFA)

theorem end_to_end_off (N S LS Lin : ℕ) (LE OC Lk : ℕ → ℕ) (sf su : ℕ → Bool) (si so : ℕ → ℕ → Bool)
    (Q : Prop) (hN : 0 < N) (hS : 0 < S)
    (C0 : si 0 = dly Lin sf) (C : ∀ k, k ≤ S → si (k + 1) = dly (Lk k) (so k))
    (CU : su = dly (Lk (S + 1)) (so (S + 1)))
    (K1 : FA N (si 0) one → KGoff (LE 0) (OC 0) (fipw N (si 0) one) (fsp N (si 0) one) (so 0))
    (K : ∀ k, 0 < k → k ≤ S → P N (si k) one →
      KGoff (LE k) (OC k) (mipw N (si k) one) (msp (si k) one) (so k))
    (D : ∀ t, so (S + 1) t = dly LS (si (S + 1)) t)
    (PartA : PA N su one → Q)
    (hFA : FA N sf one) : Q :=
  PartA (fft_to_unscrambler_off N S LS Lin LE OC Lk sf su si so hN hS C0 C CU K1 K D hFA)

end L5

#print axioms L5.end_to_end_on
#print axioms L5.end_to_end_off
#print axioms L5.fft_to_unscrambler_on
#print axioms L5.fft_to_unscrambler_off
