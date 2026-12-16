/-
  Order 1 (`map` = identity): `reorder_init.m` lines 310-321.  Per lane: `delay_din<l>`
  (P = 2 + ml + rep) into `delay_bram_en_plus` (DelayLen = N, bram_latency = bl + fl), whose
  write enable is the replicated `delay_we2`.  The patch's blocks are all inside
  `if order ~= 1` (patched.m lines 212-308, 569), so this drawing is the same for both
  variants: nothing here mentions `c.v`.

  `delay_bram_en_plus` (casper_library_delays, system_104): Counter count-limited to
  DelayLen-1 with en = we; Single Port RAM (Read Before Write, latency bram_latency, init 0)
  with addr = Counter, data = din, we = we.
-/
import CasperLean.Reorder.HW.O2DB

namespace Reorder
namespace HW

/-- Values of the enabled cycles before `t`, most recent first. -/
def hist {α : Type} (d : ℕ → α) (e : ℕ → Bool) : ℕ → List α
  | 0 => []
  | t + 1 => if e t then d t :: hist d e t else hist d e t

theorem hist_map {α γ : Type} (d : ℕ → α) (e : ℕ → Bool) (f : α → γ) (t : ℕ) :
    (hist d e t).map f = hist (fun s => f (d s)) e t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [hist]; split_ifs <;> simp [ih]

theorem mod_add_ne (n k N : ℕ) (hk1 : 1 ≤ k) (hk2 : k < N) : (n + k) % N ≠ n % N := by
  have h1 := Nat.mod_lt n (by omega : 0 < N)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk2]
  rcases Nat.lt_or_ge (n % N + k) N with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem succ_mod (n N : ℕ) (hN : 0 < N) :
    (n + 1) % N = if n % N + 1 < N then n % N + 1 else 0 := by
  rcases Nat.lt_or_ge 1 N with h1 | h1
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : n % N + 1 = N := by have := Nat.mod_lt n hN; omega
      rw [this, Nat.mod_self]
  · obtain rfl : N = 1 := by omega
    simp [Nat.mod_one]

namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

def o1P : ℕ := 2 + c.ml + c.rep
def o1We : ℕ → Bool := dly c.rep false (dly (2 + c.ml) false c.en)
def o1Din (l : Fin ni) : ℕ → β := dly c.o1P c.z (c.din l)
/-- `delay_bram_en_plus/Counter`: count-limited 0 .. DelayLen-1, en = we. -/
def o1Ctr : ℕ → Fin N
  | 0 => 0
  | s + 1 => if c.o1We s then incr (o1Ctr s) else o1Ctr s
/-- `delay_bram_en_plus/Single Port RAM`. -/
def o1Dout (l : Fin ni) : ℕ → β :=
  spram (c.bl + c.fl) c.z (fun _ => c.z) c.o1We c.o1Ctr (c.o1Din l)
def o1Valid : ℕ → Bool := dly (c.bl + c.fl) false (dly c.o1P false c.en)
def o1D : ℕ := c.o1P + (c.bl + c.fl)

theorem o1We_eq : c.o1We = dly c.o1P false c.en := by
  unfold o1We o1P; rw [dly_dly]; congr 1; omega

theorem o1Ctr_eq (t : ℕ) : (c.o1Ctr (t + c.o1P)).val = (hist c.en c.en t).length % N := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction t with
  | zero =>
    have : ∀ s ≤ c.o1P, c.o1Ctr s = 0 := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [o1Ctr, c.o1We_eq, dly_of_lt (t := s) (L := c.o1P) _ _ (by omega)]; exact ih (by omega)
    rw [Nat.zero_add, this _ le_rfl]; simp [hist]
  | succ t ih =>
    rw [show t + 1 + c.o1P = (t + c.o1P) + 1 by omega, o1Ctr, c.o1We_eq, dly_add]
    simp only [hist]
    split_ifs with he
    · rw [incr_val, ih, List.length_cons, succ_mod _ _ hN0]
    · exact ih

/-- The data RAM holds the last `N` enabled samples, oldest at the read address. -/
theorem o1Mem_eq (l : Fin ni) (t : ℕ) :
    ∀ i < N, mem (fun _ => c.z) c.o1We c.o1Ctr (c.o1Din l) (t + c.o1P)
        ⟨((hist c.en c.en t).length + (N - 1 - i)) % N,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))⟩ =
      ((hist (c.din l) c.en t)[i]?).getD c.z := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlen : ∀ t, (hist c.en c.en t).length = (hist (c.din l) c.en t).length := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp only [hist]; split_ifs <;> simp [ih]
  induction t with
  | zero =>
    intro i hi
    rw [Nat.zero_add, mem_of_noWrite _ _ _ _ c.o1P
      (fun s hs => by rw [c.o1We_eq]; exact dly_of_lt _ _ hs) c.o1P le_rfl]
    simp [hist]
  | succ t ih =>
    intro i hi
    have hwe : c.o1We (t + c.o1P) = c.en t := by rw [c.o1We_eq, dly_add]
    rw [show t + 1 + c.o1P = (t + c.o1P) + 1 by omega, mem_succ, hwe]
    simp only [hist]
    by_cases he : c.en t
    · simp only [he, ↓reduceIte, List.length_cons]
      have hctr : c.o1Ctr (t + c.o1P) =
          ⟨((hist c.en c.en t).length + (N - 1 - (N - 1))) % N, Nat.mod_lt _ hN0⟩ := by
        apply Fin.ext; rw [c.o1Ctr_eq]; simp
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have : (⟨((hist c.en c.en t).length + 1 + (N - 1 - 0)) % N, Nat.mod_lt _ hN0⟩ : Fin N)
            = c.o1Ctr (t + c.o1P) := by
          rw [hctr]; apply Fin.ext; simp only
          rw [show (hist c.en c.en t).length + 1 + (N - 1 - 0) =
            (hist c.en c.en t).length + N by omega]
          simp
        rw [this, Function.update_self]
        unfold o1Din; rw [dly_add]; simp [Cfg.din]
      · have hne : (⟨((hist c.en c.en t).length + 1 + (N - 1 - i)) % N, Nat.mod_lt _ hN0⟩ : Fin N)
            ≠ c.o1Ctr (t + c.o1P) := by
          rw [hctr]; intro h
          have := congrArg Fin.val h
          simp only at this
          rw [show (hist c.en c.en t).length + 1 + (N - 1 - i) =
            (hist c.en c.en t).length + (N - i) by omega,
            show (hist c.en c.en t).length + (N - 1 - (N - 1)) = (hist c.en c.en t).length + 0
            by omega, Nat.add_zero] at this
          exact mod_add_ne _ (N - i) N (by omega) (by omega) this
        rw [Function.update_of_ne hne]
        have := ih (i - 1) (by omega)
        rw [show (hist c.en c.en t).length + 1 + (N - 1 - i) =
          (hist c.en c.en t).length + (N - 1 - (i - 1)) by omega, this]
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact ih i hi

/-- **Order 1 is a pure delay**: `D` cycles after an input cycle, `dout<l>` carries the
  sample `N` enabled samples earlier (the power-up value if there were fewer). -/
theorem o1_delay (l : Fin ni) (t : ℕ) :
    c.o1Valid (t + c.o1D) = c.en t ∧
      c.o1Dout l (t + c.o1D) = ((hist (c.din l) c.en t)[N - 1]?).getD c.z := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  constructor
  · unfold o1Valid o1D; rw [dly_dly, show t + (c.o1P + (c.bl + c.fl)) =
      t + (c.bl + c.fl + c.o1P) by omega, dly_add]
  · unfold o1Dout spram o1D
    rw [show t + (c.o1P + (c.bl + c.fl)) = (t + c.o1P) + (c.bl + c.fl) by omega, dly_add]
    have hctr : c.o1Ctr (t + c.o1P) =
        ⟨((hist c.en c.en t).length + (N - 1 - (N - 1))) % N, Nat.mod_lt _ hN0⟩ := by
      apply Fin.ext; rw [c.o1Ctr_eq]; simp
    rw [hctr, c.o1Mem_eq l t (N - 1) (by omega)]

end Cfg

/-! ### The contract for the identity map is "N enabled samples earlier" -/

section contract
variable {N : ℕ} [NeZero N] {α : Type}

theorem crun_hist (inp : ℕ → Inp α) (hb : ℕ → Bool) (cur0 : Fin N → α) (t : ℕ) :
    let cs := crun hb (CS.init cur0) inp t
    let H := hist (fun s => (inp s).din) (fun s => (inp s).en) t
    (∀ k : Fin N, k.val < cs.pos.val → H[cs.pos.val - 1 - k.val]? = some (cs.cur k)) ∧
      (∀ P, cs.prev = some P → ∀ k : Fin N, H[cs.pos.val + N - 1 - k.val]? = some (P k)) := by
  induction t with
  | zero =>
    refine ⟨fun k hk => by simp [crun, CS.init] at hk, fun P hP => by simp [crun, CS.init] at hP⟩
  | succ t ih =>
    obtain ⟨hc, hp⟩ := ih
    simp only at hc hp ⊢
    set cs := crun hb (CS.init cur0) inp t with hcs
    have hstep : crun hb (CS.init cur0) inp (t + 1) = cs.step (inp t) (hb t) := rfl
    rw [hstep]
    by_cases hk : cs.kind (inp t) (hb t) = .epochStart
    · rw [CS.step_of_epoch _ _ _ hk]
      exact ⟨fun k hk' => by simp at hk', fun P hP => by simp at hP⟩
    · rw [CS.step_of_not_epoch _ _ _ hk]
      simp only [hist]
      cases he : (inp t).en
      · simp only [CS.posA, he, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ⟨hc, hp⟩
      · simp only [CS.posA, he, ↓reduceIte, Bool.true_and]
        have hlt := cs.pos.isLt
        by_cases hlast : cs.pos.val = N - 1
        · have hz : (incr cs.pos).val = 0 := (incr_eq_zero_iff _).2 hlast
          simp only [hz, hlast, decide_true, ↓reduceIte]
          refine ⟨fun k hk' => by omega, ?_⟩
          intro P hP k
          cases hP
          by_cases hkp : k = cs.pos
          · subst hkp; rw [Function.update_self, hlast]
            simp
          · rw [Function.update_of_ne hkp]
            have hkl : k.val < cs.pos.val := by
              have : k.val ≠ cs.pos.val := fun e => hkp (Fin.ext e)
              have := k.isLt; omega
            have := hc k hkl
            rw [show 0 + N - 1 - k.val = (cs.pos.val - 1 - k.val) + 1 by omega]
            simpa using this
        · have hs : (incr cs.pos).val = cs.pos.val + 1 := incr_val_of_lt _ hlast
          simp only [hs, hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · intro k hk'
            by_cases hkp : k = cs.pos
            · subst hkp; rw [Function.update_self]; simp
            · rw [Function.update_of_ne hkp]
              have hkl : k.val < cs.pos.val := by
                have : k.val ≠ cs.pos.val := fun e => hkp (Fin.ext e)
                omega
              have := hc k hkl
              rw [show cs.pos.val + 1 - 1 - k.val = (cs.pos.val - 1 - k.val) + 1 by omega]
              simpa using this
          · intro P hP k
            have := hp P hP k
            rw [show cs.pos.val + 1 + N - 1 - k.val = (cs.pos.val + N - 1 - k.val) + 1 by
              have := k.isLt; omega]
            simpa using this

/-- With the identity map, the contract's output for cycle `t` is the sample `N` enabled
  samples earlier. -/
theorem expected_id (inp : ℕ → Inp α) (hb : ℕ → Bool) (cur0 : Fin N → α) (t : ℕ) (w : α)
    (hw : (crun hb (CS.init cur0) inp t).expected 1 (inp t) (hb t) = some w) :
    (inp t).en = true ∧
      (hist (fun s => (inp s).din) (fun s => (inp s).en) t)[N - 1]? = some w := by
  by_cases he : (inp t).en = true
  · refine ⟨he, ?_⟩
    simp only [CS.expected, he, ↓reduceIte] at hw
    split_ifs at hw with h2
    cases hp : (crun hb (CS.init cur0) inp t).prev with
    | none => rw [hp] at hw; simp at hw
    | some P =>
      rw [hp] at hw
      have hw' : P (crun hb (CS.init cur0) inp t).pos = w := by
        simpa using Option.some.inj hw
      have := (crun_hist inp hb cur0 t).2 P hp (crun hb (CS.init cur0) inp t).pos
      rw [show (crun hb (CS.init cur0) inp t).pos.val + N - 1 -
        (crun hb (CS.init cur0) inp t).pos.val = N - 1 by omega, hw'] at this
      exact this
  · simp [CS.expected, he] at hw

end contract

namespace Cfg
variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

/-- **C3 for order 1 (both variants, every input stream, every lane, any latency).** -/
theorem o1_C3 (hb : ℕ → Bool) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected 1 (c.inp t) (hb t) = some w →
      c.o1Valid (t + c.o1D) = true ∧ ∀ l, c.o1Dout l (t + c.o1D) = w l := by
  intro t w hw
  obtain ⟨he, hh⟩ := expected_id c.inp hb cur0 t w hw
  refine ⟨?_, fun l => ?_⟩
  · unfold o1Valid o1D; rw [dly_dly, show t + (c.o1P + (c.bl + c.fl)) =
      t + (c.bl + c.fl + c.o1P) by omega, dly_add]; exact he
  · rw [(c.o1_delay l t).2]
    have hm := hist_map (fun s => (c.inp s).din) (fun s => (c.inp s).en) (fun x => x l) t
    have : hist (c.din l) c.en t =
        (hist (fun s => (c.inp s).din) (fun s => (c.inp s).en) t).map (fun x => x l) := by
      rw [hm]; rfl
    rw [this, List.getElem?_map, hh]; rfl

/-- The order-1 drawing does not depend on the variant (T1 for order 1). -/
theorem o1_variant (v' : Variant) :
    ({ c with v := v' } : Cfg N ni β).o1Dout = c.o1Dout ∧
      ({ c with v := v' } : Cfg N ni β).o1Valid = c.o1Valid := by
  have hc : ∀ s, ({ c with v := v' } : Cfg N ni β).o1Ctr s = c.o1Ctr s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => simp only [o1Ctr, ih]; rfl
  refine ⟨?_, rfl⟩
  funext l t
  unfold o1Dout
  rw [show ({ c with v := v' } : Cfg N ni β).o1Ctr = c.o1Ctr from funext hc]
  rfl

end Cfg
end HW
end Reorder
