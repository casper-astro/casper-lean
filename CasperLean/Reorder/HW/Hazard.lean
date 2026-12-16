/-
  The in-place hazard: `N ≤ 2·map_latency + 2` breaks C3 (both variants), for every N.

  Stimulus: power-up, `en` always high, no sync, `din(t) = t`.  The frame-1 sample at
  position `j` reads `current_map[j]` in cycle `N+j+1`, but the frame-0 write of that entry
  lands at the edge ending cycle `j+2·ml+3 ≥ N+j+1`.  The read returns the power-up value
  `cm0 j` (for `N = 2·ml+2` the write is in the same cycle: a cross-port collision, old data
  per UG573 READ_FIRST), so the block reads the wrong address wherever `cm0 j ≠ map j`.
-/
import CasperLean.Reorder.HW.InPlaceC3

namespace Reorder
namespace HW

variable {N : ℕ} [NeZero N]

/-- The stimulus. -/
def hzInp : ℕ → Inp (Fin 1 → ℕ) := fun t => { sync := false, en := true, din := fun _ => t }

/-! ### The contract on a sync-free, always-enabled stream -/

section contract
variable {α : Type} (d : ℕ → α)

def freeInp : ℕ → Inp α := fun t => { sync := false, en := true, din := d t }

def freeCS (cur0 : Fin N → α) (t : ℕ) : CS N α :=
  crun (fun _ => false) (CS.init cur0) (freeInp d) t

theorem freeCS_step (cur0 : Fin N → α) (t : ℕ) :
    freeCS d cur0 (t + 1) =
      { pos := incr (freeCS d cur0 t).pos, seen := (freeCS d cur0 t).seen,
        cur := Function.update (freeCS d cur0 t).cur (freeCS d cur0 t).pos (d t),
        prev := if (freeCS d cur0 t).pos.val = N - 1 then
            some (Function.update (freeCS d cur0 t).cur (freeCS d cur0 t).pos (d t))
          else (freeCS d cur0 t).prev,
        idleSync := false } := by
  have hk : (freeCS d cur0 t).kind (freeInp d t) false = .none := by
    simp [CS.kind, freeInp]
  show (freeCS d cur0 t).step (freeInp d t) false = _
  unfold CS.step
  rw [hk]
  simp [CS.posA, freeInp]

theorem crun_free (cur0 : Fin N → α) (t : ℕ) :
    (freeCS d cur0 t).pos.val = t % N ∧
      (∀ k : Fin N, k.val < t % N → (freeCS d cur0 t).cur k = d (t - t % N + k)) ∧
      (freeCS d cur0 t).prev =
        (if N ≤ t then some (fun k : Fin N => d (t - t % N - N + k)) else none) ∧
      (freeCS d cur0 t).idleSync = false := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction t with
  | zero =>
    refine ⟨rfl, fun k hk => by simp at hk, ?_, rfl⟩
    simp only [Nat.le_zero, NeZero.ne N, ↓reduceIte]; rfl
  | succ t ih =>
    obtain ⟨hp, hc, hpr, -⟩ := ih
    rw [freeCS_step]
    set cs := freeCS d cur0 t with hcs
    have hmod := Nat.mod_lt t hN0
    have hle := Nat.mod_le t N
    by_cases hw : t % N = N - 1
    · have h1 : (t + 1) % N = 0 := by
        rcases Nat.lt_or_ge 1 N with h | h
        · rw [Nat.add_mod, hw, Nat.mod_eq_of_lt h, show N - 1 + 1 = N by omega, Nat.mod_self]
        · obtain rfl : N = 1 := by omega
          simp [Nat.mod_one]
      have hpos : cs.pos.val = N - 1 := by rw [hp, hw]
      refine ⟨?_, ?_, ?_, rfl⟩
      · show (incr cs.pos).val = _
        rw [(incr_eq_zero_iff _).2 hpos, h1]
      · intro k hk; rw [h1] at hk; omega
      · show (if cs.pos.val = N - 1 then _ else _) = _
        rw [if_pos hpos, if_pos (show N ≤ t + 1 by omega)]
        congr 1; funext k
        by_cases hkp : k = cs.pos
        · subst hkp; rw [Function.update_self, hpos, h1]; congr 1; omega
        · have hkv : k.val ≠ N - 1 := fun e => hkp (Fin.ext (by rw [e, hpos]))
          have hkN := k.isLt
          rw [Function.update_of_ne hkp, hc k (by omega), h1]
          congr 1; omega
    · have hN2 : 2 ≤ N := by
        by_contra h; obtain rfl : N = 1 := by omega
        exact hw (by simp [Nat.mod_one])
      have h1 : (t + 1) % N = t % N + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (by omega)]
      have hpos : cs.pos.val ≠ N - 1 := by rw [hp]; exact hw
      refine ⟨?_, ?_, ?_, rfl⟩
      · show (incr cs.pos).val = _
        rw [incr_val_of_lt _ hpos, hp, h1]
      · intro k hk
        show Function.update cs.cur cs.pos (d t) k = _
        rw [h1] at hk
        by_cases hkp : k = cs.pos
        · subst hkp; rw [Function.update_self, h1, hp]; congr 1; omega
        · have : k.val ≠ cs.pos.val := fun e => hkp (Fin.ext e)
          rw [hp] at this
          rw [Function.update_of_ne hkp, hc k (by omega), h1]
          congr 1; omega
      · show (if cs.pos.val = N - 1 then _ else _) = _
        rw [if_neg hpos, hpr]
        have hiff : N ≤ t ↔ N ≤ t + 1 := by
          constructor
          · intro; omega
          · intro h; by_contra h'; obtain rfl : t = N - 1 := by omega
            rw [Nat.mod_eq_of_lt (by omega)] at hw; exact hw rfl
        by_cases hNt : N ≤ t
        · rw [if_pos hNt, if_pos (hiff.1 hNt)]; congr 1; funext k; congr 1; omega
        · rw [if_neg hNt, if_neg (fun h => hNt (hiff.2 h))]

/-- On the free stream the contract defines the output of cycle `N + j` as frame 0 permuted:
  sample `map j`. -/
theorem free_expected (map : Equiv.Perm (Fin N)) (cur0 : Fin N → α) (j : Fin N) :
    (crun (fun _ => false) (CS.init cur0) (freeInp d) (N + j)).expected map (freeInp d (N + j))
      false = some (d (map j)) := by
  obtain ⟨hp, -, hpr, hi⟩ := crun_free d cur0 (N + j)
  change (freeCS d cur0 (N + j)).expected map (freeInp d (N + j)) false = _
  have hj : (N + j.val) % N = j.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  have hpos : (freeCS d cur0 (N + j)).pos = j :=
    Fin.ext (by rw [hp, hj])
  unfold CS.expected
  simp only [freeInp, hi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpr,
    if_pos (show N ≤ N + j.val by omega), Option.map_some, hpos, hj]
  congr 2; omega

end contract

/-! ### The hardware on the free stream -/

namespace Cfg

variable {β : Type} (c : Cfg N 1 ℕ)

theorem hz_asy (hi : c.inp = hzInp) (t : ℕ) : c.asy t = false := by
  unfold asy addrSync; cases c.v <;> simp [patchedFilter, hi, hzInp]

theorem hz_nen (hi : c.inp = hzInp) (t : ℕ) : nen c.inp 0 t = t := by
  induction t with
  | zero => exact nen_self _ _
  | succ t ih => rw [nen_succ _ (Nat.zero_le _), ih]; simp [hi, hzInp]

theorem hz_cnt (hi : c.inp = hzInp) (t : ℕ) : (c.cnt t).val = t % N := by
  have := c.cnt_count 0 t (Nat.zero_le _) (fun s _ _ => c.hz_asy hi s)
  rw [this, c.hz_nen hi, c.cnt_zero, Fin.val_zero, Nat.zero_add]

theorem hz_src (hi : c.inp = hzInp) (map : Equiv.Perm (Fin N)) (t : ℕ) :
    (c.absIP map t).src = decide (N ≤ t) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction t with
  | zero => simp [absIP, run, IP.init]; omega
  | succ t ih =>
    rw [c.src_succ map, c.hz_asy hi, ih, c.hz_cnt hi]
    simp only [Bool.false_eq_true, ↓reduceIte, Cfg.en, hi, hzInp, Bool.true_and]
    apply Bool.eq_iff_iff.2
    simp only [Bool.ite_eq_true_distrib, decide_eq_true_eq]
    by_cases h : t % N = N - 1
    · simp only [h, ↓reduceIte, true_iff]; have := Nat.mod_le t N; omega
    · simp only [h, ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro; omega
      · intro h'; by_contra h''; obtain rfl : t = N - 1 := by omega
        exact h (Nat.mod_eq_of_lt (by omega))

theorem cmem_untouched (x : Fin N) (s : ℕ)
    (h : ∀ s' < s, c.wea s' = true → c.addra s' ≠ x) : c.cmem s x = c.cm0 x := by
  induction s with
  | zero => rw [cmem]
  | succ s ih =>
    rw [c.cmem_succ]
    split_ifs with hw
    · rw [Function.update_of_ne (Ne.symm (h s (by omega) hw))]
      exact ih (fun s' hs' => h s' (by omega))
    · exact ih (fun s' hs' => h s' (by omega))

/-- In frame 0 the data RAM address of sample `n` is `n mod N`; in frame 1 it is the stale
  power-up entry `cm0 (n mod N)` of `current_map`. -/
theorem hz_mapMux (hN : 2 ≤ N) (hi : c.inp = hzInp) (map : Equiv.Perm (Fin N))
    (hbad : N + 1 ≤ c.K) (hcol : N + 1 = c.K → ∀ t o, c.cr t o = o)
    (n : ℕ) (hn : n < 2 * N) :
    c.mapMux c.cmem (n + 2 + c.ml) = if N ≤ n then c.cm0 (c.cnt n) else c.cnt n := by
  rw [c.mapMux_eq, mapSrc_eq c hN map, c.hz_src hi map]
  by_cases hnN : N ≤ n
  · simp only [hnN, decide_true, ↓reduceIte]
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    have hjN : j < N := by omega
    have hjm : (N + j) % N = j := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hjN]
    have hd0 : (c.daddr0 (N + j + 1)).val = j := by rw [c.daddr0_succ, c.hz_cnt hi, hjm]
    have hx : c.cmem (N + j + 1) (c.daddr0 (N + j + 1)) = c.cm0 (c.daddr0 (N + j + 1)) := by
      apply c.cmem_untouched
      intro s' hs' hw
      rw [c.wea_eq] at hw
      rw [c.addra_eq]
      have hK : c.K ≤ s' := by
        by_contra h; rw [dly_of_lt _ _ (by omega)] at hw; exact Bool.false_ne_true hw
      rw [dly_of_le _ _ hK]
      intro he
      have := congrArg Fin.val he
      rw [c.hz_cnt hi, hd0, Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold rawB
    split_ifs with hc
    · -- collision: only possible when N + 1 = K; old data
      have hK : N + 1 = c.K := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hw, ha⟩ := hc
        rw [c.wea_eq] at hw
        have hK : c.K ≤ N + j + 1 := by
          by_contra h; rw [dly_of_lt _ _ (by omega)] at hw; exact Bool.false_ne_true hw
        rw [c.addra_eq, dly_of_le _ _ hK] at ha
        have := congrArg Fin.val ha
        rw [c.hz_cnt hi, hd0, Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [hcol hK, hx, c.daddr0_succ]
    · rw [hx, c.daddr0_succ]
  · simp only [hnN, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Hazard counterexample (every N, both variants, every `current_map` power-up content
  other than `map` itself).** If `N ≤ 2·ml + 1`, or `N = 2·ml + 2` with old-data collisions
  (UG573 READ_FIRST), then on the free stream there is a position `j` (any `j` with
  `cm0 j ≠ map j`) where the contract defines the output of cycle `N + j` as sample `map j`,
  `valid` is high `D` cycles later, and `dout0` carries something else: the stale entry
  `cm0 j` of frame 0, or a frame-1 sample. -/
theorem hazard (hN : 2 ≤ N) (hi : c.inp = hzInp) (map : Equiv.Perm (Fin N))
    (hbad : N ≤ 2 * c.ml + 2)
    (hcol : N = 2 * c.ml + 2 → ∀ t o, c.cr t o = o) (j : Fin N) (hj : c.cm0 j ≠ map j)
    (cur0 : Fin N → Fin 1 → ℕ) :
    (crun (fun _ => false) (CS.init cur0) c.inp (N + j)).expected map (c.inp (N + j)) false
        = some (fun _ => (map j).val) ∧
      c.ipValid (N + j + c.ipD) = true ∧ c.ipDout 0 (N + j + c.ipD) ≠ (map j).val := by
  have hK : N + 1 ≤ c.K := by unfold K; omega
  have hcol' : N + 1 = c.K → ∀ t o, c.cr t o = o := fun h => hcol (by unfold K at h; omega)
  have hN0 : 0 < N := by omega
  -- the address of every write of the first two frames
  let A : ℕ → Fin N := fun n => if N ≤ n then c.cm0 (c.cnt n) else c.cnt n
  have haddr : ∀ n < 2 * N, c.ipAddr (n + c.P) = A n := by
    intro n hn
    unfold ipAddr P
    rw [show n + (2 + c.ml + c.rep) = (n + 2 + c.ml) + c.rep by omega, dly_add]
    exact c.hz_mapMux hN hi map hK hcol' n hn
  have hcj : c.cnt (N + j) = j := Fin.ext (by
    rw [c.hz_cnt hi, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])
  set a := c.cm0 j with ha_def
  have hAj : A (N + j) = a := by
    simp only [A, show N ≤ N + j.val by omega, ↓reduceIte, hcj, ha_def]
  -- the last write to `a` before the frame-1 read of position `j`
  have hex : A a.val = a := by
    have : c.cnt a.val = a := Fin.ext (by rw [c.hz_cnt hi, Nat.mod_eq_of_lt a.isLt])
    simp only [A, show ¬ N ≤ a.val by omega, ↓reduceIte, this]
  set m := Nat.findGreatest (fun n => A n = a) (N + j - 1) with hm_def
  have hmA : A m = a := Nat.findGreatest_spec (P := fun n => A n = a)
    (show a.val ≤ N + j - 1 by omega) hex
  have hmle : m ≤ N + j - 1 := Nat.findGreatest_le _
  have hmgt : ∀ n, m < n → n ≤ N + j - 1 → A n ≠ a := fun n h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun n => A n = a) h1 h2
  refine ⟨?_, ?_, ?_⟩
  · have : c.inp = freeInp (fun t => fun _ => t) := by rw [hi]; rfl
    rw [this, free_expected]
  · rw [c.ipValid_eq]; simp [Cfg.en, hi, hzInp]
  · have hout : c.ipDout 0 (N + j + c.ipD) = m := by
      unfold ipDout
      rw [c.bufRam_eq _ _ _ (N + j + c.ipD) (by unfold ipD; omega)]
      unfold spram ipD
      rw [show N + j + (c.P + (c.bl + c.fl)) = (N + j + c.P) + (c.bl + c.fl) by omega, dly_add]
      rw [haddr _ (by omega), hAj]
      rw [mem_stable _ _ _ _ a (m + c.P + 1) (N + j + c.P) (by omega)]
      · rw [mem_succ, c.ipWe_eq, dly_add]
        simp only [Cfg.en, hi, hzInp, ↓reduceIte, haddr m (by omega), hmA, Function.update_self]
        unfold ipDin; rw [dly_add]; simp [Cfg.din, hi, hzInp]
      · intro s h1 h2 _ hs
        obtain ⟨n, rfl⟩ : ∃ n, s = n + c.P := ⟨s - c.P, by omega⟩
        rw [haddr n (by omega)] at hs
        exact hmgt n (by omega) (by omega) hs
    rw [hout]
    intro he
    rcases Nat.lt_or_ge m N with h3 | h3
    · have : (A m).val = m := by
        simp only [A, show ¬ N ≤ m by omega, ↓reduceIte, c.hz_cnt hi, Nat.mod_eq_of_lt h3]
      rw [hmA] at this
      exact hj (Fin.ext (by rw [this, he]))
    · have := (map j).isLt; omega

end Cfg
end HW
end Reorder
