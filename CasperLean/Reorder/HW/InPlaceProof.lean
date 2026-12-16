/-
  Refinement of the cycle-accurate in-place drawing to the algorithm-level machine `IP`,
  and the hazard bound `N ≥ 2·map_latency + 3`.
-/
import CasperLean.Reorder.HW.InPlace

namespace Reorder
namespace HW

/-- `msb` is bit `map_bits-1` of the `map_bits`-bit counter. -/
theorem msb_testBit (k x : ℕ) (hk : 1 ≤ k) (hx : x < 2 ^ k) :
    Nat.testBit x (k - 1) = decide (2 ^ k / 2 ≤ x) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : x / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [Nat.pow_succ] at hx; omega
  by_cases h : 2 ^ k ≤ x
  · have : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    simp [h]; omega
  · have : x / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [h, this]

variable {N : ℕ} [NeZero N]

/-- Falling edge of the counter msb, cycle to cycle. -/
theorem msb_fall (hN : 2 ≤ N) (r e : Bool) (x : Fin N) :
    (decide (N / 2 ≤ x.val) && !decide (N / 2 ≤ (cntNext r e x).val)) =
      ((r && decide (N / 2 ≤ x.val)) || (!r && e && decide (x.val = N - 1))) := by
  have hx := x.isLt
  have hv : (cntNext r e x).val =
      if r then 0 else if e then (if x.val + 1 < N then x.val + 1 else 0) else x.val := by
    unfold cntNext; cases r <;> cases e <;> simp [incr_val]
  rw [hv]
  have h2 : 1 ≤ N / 2 := by omega
  have h3 : N / 2 ≤ N - 1 := by omega
  cases r <;> cases e
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · apply Bool.eq_iff_iff.2; simp; omega
    · have : x.val = N - 1 := by omega
      simp [this, h3]; omega
  · simp; omega
  · simp; omega

namespace Cfg

variable {ni : ℕ} {β : Type} (c : Cfg N ni β)

/-- The algorithm-level in-place machine driven by the same stimulus, from power-up
  (data RAM init vector zeros). -/
def absIP (map : Equiv.Perm (Fin N)) : ℕ → IP N (Fin ni → β) :=
  run (IP.step c.v map) { IP.init (fun a _ => c.ram0 a) with cm := c.cm0 } c.inp

theorem absIP_succ (map : Equiv.Perm (Fin N)) (t : ℕ) :
    c.absIP map (t + 1) = (c.absIP map t).step c.v map (c.inp t) := rfl

/-- Counter and sync_seen of the hardware are those of the machine. -/
theorem ctl_absIP (map : Equiv.Perm (Fin N)) (t : ℕ) :
    c.cnt t = (c.absIP map t).cnt ∧ c.seen t = (c.absIP map t).seen := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have e1 : c.asy t = addrSync c.v (c.absIP map t).seen (c.absIP map t).cnt (c.inp t) := by
      unfold asy; rw [ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · rw [c.cnt_succ, e1, ih.1]; rfl
    · rw [c.seen_succ, ih.2]; rfl

theorem asy_absIP (map : Equiv.Perm (Fin N)) (t : ℕ) :
    c.asy t = addrSync c.v (c.absIP map t).seen (c.absIP map t).cnt (c.inp t) := by
  unfold asy; rw [(c.ctl_absIP map t).1, (c.ctl_absIP map t).2]

theorem src_succ (map : Equiv.Perm (Fin N)) (t : ℕ) :
    (c.absIP map (t + 1)).src =
      if c.asy t then false
      else if c.en t && decide ((c.cnt t).val = N - 1) then true
      else (c.absIP map t).src := by
  rw [c.absIP_succ, c.asy_absIP map, (c.ctl_absIP map t).1]; rfl

/-- **map_src** tracks the machine's `src` one cycle later. -/
theorem mapSrc_eq (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (t : ℕ) :
    c.mapSrc (t + 1) = (c.absIP map t).src := by
  induction t with
  | zero =>
    simp [mapSrc, dsync, edge, dly, absIP, run, IP.init]
  | succ t ih =>
    rw [mapSrc, c.src_succ map, ← ih]
    have hd : c.dsync (t + 1) = c.asy t := by simp [dsync]
    have he : c.edge (t + 1) =
        ((c.asy t && decide (N / 2 ≤ (c.cnt t).val)) ||
          (!c.asy t && c.en t && decide ((c.cnt t).val = N - 1))) := by
      have := msb_fall hN (c.asy t) (c.en t) (c.cnt t)
      rw [← c.cnt_succ] at this
      simp only [edge, msb, dly_of_le _ _ (by omega : 1 ≤ t + 1), Nat.add_sub_cancel]
      rw [← this, Bool.and_comm]
    rw [hd, he]
    cases c.asy t <;> cases h1 : c.en t <;> by_cases h2 : (c.cnt t).val = N - 1 <;> simp [h2]

/-! ### Window lemma: under `src`, the previous same-position sample is ≥ N cycles back -/

theorem cnt_count (r : ℕ) : ∀ t, r ≤ t → (∀ s, r ≤ s → s < t → c.asy s = false) →
    (c.cnt t).val = ((c.cnt r).val + nen c.inp r t) % N := by
  intro t
  induction t with
  | zero => intro hr _; obtain rfl : r = 0 := by omega
            simp [nen_self, Nat.mod_eq_of_lt (c.cnt 0).isLt]
  | succ t ih =>
    intro hr hno
    rcases Nat.eq_or_lt_of_le hr with h | h
    · subst h; simp [nen_self, Nat.mod_eq_of_lt (c.cnt _).isLt]
    · have ih' := ih (by omega) (fun s h1 h2 => hno s h1 (by omega))
      rw [c.cnt_succ, hno t (by omega) (by omega), nen_succ _ (by omega)]
      unfold Cfg.en
      cases he : (c.inp t).en
      · simp [cntNext, ih']
      · simp only [cntNext, Bool.false_eq_true, ↓reduceIte, incr_val]
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← ih']
        have hlt := (c.cnt t).isLt
        split_ifs with h1
        · rw [Nat.mod_eq_of_lt h1]
        · rw [show (c.cnt t).val + 1 = N by omega, Nat.mod_self]

theorem lastReset (t : ℕ) : ∃ r ≤ t, (∀ s, r ≤ s → s < t → c.asy s = false) ∧ c.cnt r = 0 := by
  induction t with
  | zero => exact ⟨0, le_rfl, fun s h1 h2 => by omega, rfl⟩
  | succ t ih =>
    by_cases ha : c.asy t
    · exact ⟨t + 1, le_rfl, fun s h1 h2 => by omega, by rw [c.cnt_succ, ha]; rfl⟩
    · obtain ⟨r, hr, hno, h0⟩ := ih
      refine ⟨r, by omega, fun s h1 h2 => ?_, h0⟩
      rcases Nat.lt_or_ge s t with h | h
      · exact hno s h1 h
      · obtain rfl : s = t := by omega
        simpa using ha

theorem src_window_aux (map : Equiv.Perm (Fin N)) (t : ℕ) :
    (c.absIP map t).src = true →
      ∃ r ≤ t, (∀ s, r ≤ s → s < t → c.asy s = false) ∧ N ≤ nen c.inp r t := by
  induction t with
  | zero => simp [absIP, run, IP.init]
  | succ t ih =>
    rw [c.src_succ map]
    by_cases ha : c.asy t
    · simp [ha]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hext : ∀ r, (∀ s, r ≤ s → s < t → c.asy s = false) →
          ∀ s, r ≤ s → s < t + 1 → c.asy s = false := by
        intro r hno s h1 h2
        rcases Nat.lt_or_ge s t with h | h
        · exact hno s h1 h
        · obtain rfl : s = t := by omega
          simpa using ha
      split_ifs with hw
      · intro _
        obtain ⟨r, hr, hno, h0⟩ := c.lastReset t
        have hc := c.cnt_count r t hr hno
        rw [h0] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        have hle : N - 1 ≤ nen c.inp r t := by
          rw [hw.2] at hc; simp at hc
          have := Nat.mod_le (nen c.inp r t) N; omega
        refine ⟨r, by omega, hext r hno, ?_⟩
        rw [nen_succ _ hr]; simp only [Cfg.en] at hw; simp [hw.1]; omega
      · intro hs
        obtain ⟨r, hr, hno, hn⟩ := ih hs
        exact ⟨r, by omega, hext r hno, le_trans hn (nen_mono _ hr (by omega))⟩

/-- **Window lemma.** If `src` holds at `t`, no enabled sample at the same counter value lies
  fewer than `N` cycles before `t`. -/
theorem src_window (map : Equiv.Perm (Fin N)) {t t' : ℕ} (hs : (c.absIP map t).src = true)
    (ht : t' < t) (he : c.en t' = true) (hc : c.cnt t' = c.cnt t) : N ≤ t - t' := by
  obtain ⟨r, hr, hno, hn⟩ := c.src_window_aux map t hs
  by_contra hlt
  rcases Nat.lt_or_ge t' r with h | h
  · have := nen_le c.inp r t; omega
  · have hcc := c.cnt_count t' t (by omega) (fun s h1 h2 => hno s (by omega) h2)
    have h1 := nen_pos c.inp ht he
    have h2 := nen_le c.inp t' t
    rw [hc] at hcc
    have hlt' := (c.cnt t).isLt
    -- (x + n) % N = x with 1 ≤ n < N is impossible
    have : ((c.cnt t).val + nen c.inp t' t) % N ≠ (c.cnt t).val := by
      rcases Nat.lt_or_ge ((c.cnt t).val + nen c.inp t' t) N with h3 | h3
      · rw [Nat.mod_eq_of_lt h3]; omega
      · have : ((c.cnt t).val + nen c.inp t' t) % N = (c.cnt t).val + nen c.inp t' t - N := by
          rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)]
        omega
    exact this hcc.symm

theorem cm_succ (map : Equiv.Perm (Fin N)) (t : ℕ) :
    (c.absIP map (t + 1)).cm =
      if c.en t then Function.update (c.absIP map t).cm (c.cnt t)
        (map ((c.absIP map t).addr (c.cnt t)))
      else (c.absIP map t).cm := by
  rw [c.absIP_succ, (c.ctl_absIP map t).1]; rfl

theorem cm_stable (map : Equiv.Perm (Fin N)) (j : Fin N) (a : ℕ) :
    ∀ b, a ≤ b → (∀ s, a ≤ s → s < b → c.en s = true → c.cnt s ≠ j) →
      (c.absIP map b).cm j = (c.absIP map a).cm j := by
  intro b
  induction b with
  | zero =>
    intro h _
    obtain rfl : a = 0 := by omega
    rfl
  | succ b ih =>
    intro hab hno
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · rw [c.cm_succ map, ← ih (by omega) (fun s h1 h2 => hno s h1 (by omega))]
      split_ifs with he
      · rw [Function.update_of_ne (Ne.symm (hno b (by omega) (by omega) he))]
      · rfl

/-! ### Timing of the in-place blocks -/

/-- Port-A latency `K = 2·ml + 3` from the input sample to the `current_map` write edge. -/
def K : ℕ := 2 * c.ml + 3

theorem K_ge : 3 ≤ c.K := by unfold K; omega

theorem wea_eq (s : ℕ) : c.wea s = dly c.K false c.en s := by
  unfold wea den K; rw [dly_dly]; congr 1; omega

theorem addra_eq (s : ℕ) : c.addra s = dly c.K 0 c.cnt s := by
  unfold addra daddr1 daddr0 K; rw [dly_dly, dly_dly]; congr 1; omega

theorem daddr0_succ (t : ℕ) : c.daddr0 (t + 1) = c.cnt t := by simp [daddr0]

theorem daddr1_eq (t : ℕ) : c.daddr1 (t + 1 + c.ml) = c.cnt t := by
  unfold daddr1; rw [dly_add, c.daddr0_succ]

theorem mapMux_eq (M : ℕ → Fin N → Fin N) (t : ℕ) :
    c.mapMux M (t + 2 + c.ml) = if c.mapSrc (t + 1) then c.rawB M (t + 1) else c.cnt t := by
  unfold mapMux
  rw [show t + 2 + c.ml = (t + 1 + c.ml) + 1 by omega, dly_add]
  simp only [dmapSrc, doutb, dly_add, c.daddr1_eq]

theorem dnewMap_eq (M : ℕ → Fin N → Fin N) (t : ℕ) :
    c.dnewMap M (t + c.K) = c.map (c.mapMux M (t + 2 + c.ml)) := by
  unfold dnewMap mapMod K
  rw [show t + (2 * c.ml + 3) = (t + 2 + c.ml + c.ml) + 1 by omega, dly_add, dly_add]

theorem cmem_init : ∀ s ≤ c.K, c.cmem s = c.cm0 := by
  intro s hs
  induction s with
  | zero => rw [cmem]
  | succ s ih =>
    rw [c.cmem_succ, c.wea_eq, dly_of_lt _ _ (by omega)]
    simpa using ih (by omega)

/-- The address computed for input cycle `t`, given that `current_map` is already known to
  follow the machine up to cycle `t+1`. -/
theorem mapMux_of (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hK : c.K ≤ N) (t : ℕ)
    (ih : ∀ m ≤ t + 1, c.cmem m = (c.absIP map (m - c.K)).cm) :
    c.mapMux c.cmem (t + 2 + c.ml) = (c.absIP map t).addr (c.absIP map t).cnt := by
  have hK3 := c.K_ge
  rw [c.mapMux_eq, mapSrc_eq c hN map, ← (c.ctl_absIP map t).1]
  unfold IP.addr
  cases hsrc : (c.absIP map t).src
  · rfl
  · simp only [↓reduceIte]
    unfold rawB
    rw [c.daddr0_succ]
    -- no cross-port collision on the read that matters
    have hnocol : (c.wea (t + 1) && decide (c.addra (t + 1) = c.cnt t)) = false := by
      rw [c.wea_eq, c.addra_eq]
      unfold dly
      split_ifs with h1
      · cases hw : c.en (t + 1 - c.K)
        · simp
        · have := c.src_window map hsrc (t' := t + 1 - c.K) (by omega) hw
          simp only [Bool.true_and, decide_eq_false_iff_not]
          intro hc; have := this hc; omega
      · simp
    rw [hnocol]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (t + 1) le_rfl]
    -- the entry read is the current one: no enabled same-position sample since
    symm
    apply c.cm_stable map (c.cnt t) (t + 1 - c.K) t (by omega)
    intro s' h1 h2 he' hc
    have := c.src_window map hsrc h2 he' hc
    omega

/-- **Main refinement lemma (in-place).** With `N ≥ 2·ml + 3`, the hardware `current_map`
  is the machine's `cm` delayed by `K = 2·ml+3` cycles, for every collision behaviour `cr`. -/
theorem cmem_eq (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map) (hK : c.K ≤ N) :
    ∀ s, c.cmem s = (c.absIP map (s - c.K)).cm := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  have hK3 := c.K_ge
  rcases Nat.lt_or_ge c.K s with hs | hs
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + c.K + 1 := ⟨s - c.K - 1, by omega⟩
    rw [show t + c.K + 1 - c.K = t + 1 by omega, c.cmem_succ, c.cm_succ map,
      ih (t + c.K) (by omega), show t + c.K - c.K = t by omega,
      c.wea_eq, dly_add, c.addra_eq, dly_add, c.dnewMap_eq,
      c.mapMux_of hN map hK t (fun m hm => ih m (by omega)), hmap,
      ← (c.ctl_absIP map t).1]
  · rw [c.cmem_init s hs, show s - c.K = 0 by omega]; rfl

/-- **The address seen by the data RAM** is the machine's address, `2 + ml` cycles later. -/
theorem mapMux_cmem (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hK : c.K ≤ N) (t : ℕ) :
    c.mapMux c.cmem (t + 2 + c.ml) = (c.absIP map t).addr (c.absIP map t).cnt :=
  c.mapMux_of hN map hK t (fun m _ => c.cmem_eq hN map hmap hK m)

/-! ### Data RAM and outputs -/

theorem ipWe_eq : c.ipWe = dly c.P false c.en := by
  unfold ipWe P; rw [dly_dly]; congr 1; omega

theorem ipAddr_eq (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hK : c.K ≤ N) (t : ℕ) :
    c.ipAddr (t + c.P) = (c.absIP map t).addr (c.absIP map t).cnt := by
  unfold ipAddr P
  rw [show t + (2 + c.ml + c.rep) = (t + 2 + c.ml) + c.rep by omega, dly_add,
    c.mapMux_cmem hN map hmap hK]

theorem ram_succ (map : Equiv.Perm (Fin N)) (t : ℕ) :
    (c.absIP map (t + 1)).ram =
      if c.en t then Function.update (c.absIP map t).ram
        ((c.absIP map t).addr (c.absIP map t).cnt) (c.inp t).din
      else (c.absIP map t).ram := rfl

/-- Lane `l` of the data RAM holds lane `l` of the machine's RAM, `P` cycles later. -/
theorem ipMem_eq (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hK : c.K ≤ N) (l : Fin ni) (t : ℕ) :
    mem c.ram0 c.ipWe c.ipAddr (c.ipDin l) (t + c.P) =
      fun a => (c.absIP map t).ram a l := by
  induction t with
  | zero =>
    rw [Nat.zero_add, mem_of_noWrite _ _ _ _ c.P
      (fun s hs => by rw [c.ipWe_eq]; exact dly_of_lt _ _ hs) c.P le_rfl]
    rfl
  | succ t ih =>
    rw [show t + 1 + c.P = (t + c.P) + 1 by omega, mem_succ, ih, c.ram_succ map,
      c.ipWe_eq, dly_add, c.ipAddr_eq hN map hmap hK]
    unfold ipDin
    rw [dly_add]
    split_ifs
    · funext a
      by_cases ha : a = (c.absIP map t).addr (c.absIP map t).cnt
      · subst ha; simp [Cfg.din]
      · simp [Function.update_of_ne ha]
    · rfl

theorem ipValid_eq (s : ℕ) :
    c.ipValid s = (decide (c.ipD ≤ s) && c.en (s - c.ipD)) := by
  unfold ipValid ipD
  rw [dly_dly]
  by_cases h : c.P + (c.bl + c.fl) ≤ s
  · rw [dly_of_le _ _ (by omega)]
    simp only [h, decide_true, Bool.true_and]
    congr 1; omega
  · rw [dly_of_lt _ _ (by omega)]
    simp [h]

/-- **Cycle-accurate refinement (in-place).** Output `D = 2+ml+rep+bl+fl` cycles after an
  input cycle is the machine's output for that cycle, lane by lane. -/
theorem ip_refines (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hK : c.K ≤ N) (t : ℕ) :
    c.ipValid (t + c.ipD) = c.en t ∧
      ∀ l, c.ipDout l (t + c.ipD) = (c.absIP map t).ram ((c.absIP map t).addr (c.absIP map t).cnt) l := by
  constructor
  · rw [c.ipValid_eq]; simp
  · intro l
    unfold ipDout
    rw [c.bufRam_eq _ _ _ (t + c.ipD) (by unfold ipD; omega)]
    unfold spram ipD
    rw [show t + (c.P + (c.bl + c.fl)) = (t + c.P) + (c.bl + c.fl) by omega, dly_add,
      c.ipMem_eq hN map hmap hK l t, c.ipAddr_eq hN map hmap hK]

/-- `valid` is low during the first `D` cycles (pipeline fill). -/
theorem ipValid_fill (s : ℕ) (hs : s < c.ipD) : c.ipValid s = false := by
  rw [c.ipValid_eq]; simp; omega

end Cfg
end HW
end Reorder
