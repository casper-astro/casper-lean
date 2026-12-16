/-
  Cycle-accurate primitives (SysGen 2021.1 semantics, read from the HDL netlist
  `rtl_ref/*/c1/.../sysgen/*.v`, see CORRESPONDENCE.md section "Cycle model").

  A signal is a stream `ℕ → β`: its value during clock cycle `t` (cycle 0 = power-up).
  * `xbsIndex Delay` (sysgen_delay, xldelay): shift register, power-up value `d`;
    latency 0 is a wire.                                                      -> `dly`
  * Registers / latency-1 Mux / ROM / RAM output registers are delays of the
    combinational function of their inputs (output register init 0).          -> `dly`
  * RAM contents: the write presented in cycle `t` lands at the edge ending
    cycle `t`; a read in cycle `t` sees the contents *before* that edge
    (`Read Before Write` / xpm `read_first`).                                 -> `mem`, `spram`
-/
import CasperLean.Reorder.Main

namespace Reorder
namespace HW

variable {β : Type}

/-- SysGen `Delay` of latency `L`, power-up value `d`. -/
def dly (L : ℕ) (d : β) (f : ℕ → β) (t : ℕ) : β := if L ≤ t then f (t - L) else d

theorem dly_of_le {L t : ℕ} (d : β) (f : ℕ → β) (h : L ≤ t) : dly L d f t = f (t - L) := by
  simp [dly, h]

theorem dly_of_lt {L t : ℕ} (d : β) (f : ℕ → β) (h : t < L) : dly L d f t = d := by
  simp [dly]; omega

@[simp] theorem dly_add (L : ℕ) (d : β) (f : ℕ → β) (t : ℕ) : dly L d f (t + L) = f t := by
  simp [dly]

@[simp] theorem dly_zero (d : β) (f : ℕ → β) : dly 0 d f = f := by
  funext t; simp [dly]

/-- Two delays in series are one delay of the summed latency (same power-up value). -/
theorem dly_dly (a b : ℕ) (d : β) (f : ℕ → β) : dly a d (dly b d f) = dly (a + b) d f := by
  funext t; unfold dly
  by_cases h1 : a ≤ t <;> by_cases h2 : b ≤ t - a <;> by_cases h3 : a + b ≤ t <;>
    simp only [h1, h2, h3, ↓reduceIte] <;> first | omega | (congr 1; omega)

/-- `dly` only looks at the past. -/
theorem dly_congr {L t : ℕ} (d : β) {f g : ℕ → β} (h : ∀ s ≤ t, f s = g s) :
    dly L d f t = dly L d g t := by
  unfold dly; split_ifs
  · exact h _ (Nat.sub_le _ _)
  · rfl

variable {N : ℕ}

/-- RAM contents at the start of cycle `t`, initial contents `m0`, one write port. -/
def mem (m0 : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N) (din : ℕ → β) : ℕ → Fin N → β
  | 0 => m0
  | t + 1 => if we t then Function.update (mem m0 we addr din t) (addr t) (din t)
             else mem m0 we addr din t

theorem mem_succ (m0 : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N) (din : ℕ → β) (t : ℕ) :
    mem m0 we addr din (t + 1) =
      if we t then Function.update (mem m0 we addr din t) (addr t) (din t)
      else mem m0 we addr din t := rfl

/-- No write before `T`: contents are the initial ones. -/
theorem mem_of_noWrite (m0 : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N) (din : ℕ → β)
    (T : ℕ) (h : ∀ s < T, we s = false) : ∀ t ≤ T, mem m0 we addr din t = m0 := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih => rw [mem_succ, h t (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (by omega)

theorem mem_stable {γ : Type} (m0 : Fin N → γ) (we : ℕ → Bool) (addr : ℕ → Fin N)
    (din : ℕ → γ) (x : Fin N) (a : ℕ) :
    ∀ b, a ≤ b → (∀ s, a ≤ s → s < b → we s = true → addr s ≠ x) →
      mem m0 we addr din b x = mem m0 we addr din a x := by
  intro b
  induction b with
  | zero => intro h _; obtain rfl : a = 0 := by omega
            rfl
  | succ b ih =>
    intro hab hno
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · rw [mem_succ, ← ih (by omega) (fun s h1 h2 => hno s h1 (by omega))]
      split_ifs with hw
      · rw [Function.update_of_ne (Ne.symm (hno b (by omega) (by omega) hw))]
      · rfl

/-- **Single Port RAM**, write_mode `Read Before Write`, total read latency `L`, output
  register init `z`; addr/din/we sampled in the same cycle. -/
def spram (L : ℕ) (z : β) (m0 : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N)
    (din : ℕ → β) : ℕ → β :=
  dly L z (fun s => mem m0 we addr din s (addr s))

/-- Delaying all three write/address inputs by `f` delays the contents by `f`. -/
theorem mem_fan (m0 : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N) (din : ℕ → β)
    (f : ℕ) (a0 : Fin N) (z : β) (t : ℕ) :
    mem m0 (dly f false we) (dly f a0 addr) (dly f z din) (t + f) = mem m0 we addr din t := by
  induction t with
  | zero =>
    rw [Nat.zero_add]
    exact mem_of_noWrite m0 _ _ _ f (fun s hs => dly_of_lt _ _ hs) f le_rfl
  | succ t ih =>
    rw [show t + 1 + f = (t + f) + 1 by omega, mem_succ, mem_succ, ih]
    simp

/-- `bus_single_port_ram` (n_bits > 0: addr/din/we registered `fan_latency` = `f` times,
  then a BRAM of latency `b`) equals one `Single Port RAM` of latency `b + f` (n_bits = 0)
  from cycle `b + f` on, for every power-up content `m0` (before that both outputs are
  power-up values, which no theorem looks at). -/
theorem spram_fan (b f : ℕ) (z : β) (m0 : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N)
    (din : ℕ → β) (a0 : Fin N) (t : ℕ) (ht : b + f ≤ t) :
    spram b z m0 (dly f false we) (dly f a0 addr) (dly f z din) t =
      spram (b + f) z m0 we addr din t := by
  unfold spram
  rw [dly_of_le _ _ (by omega : b ≤ t), dly_of_le _ _ ht]
  have e : t - b = (t - (b + f)) + f := by omega
  rw [e, mem_fan, dly_add]

/-- Several RAMs that share address and write enable (the `n_inputs` lanes, and the 64-bit
  chunks of `bus_single_port_ram`) are one RAM over the product. -/
theorem mem_lane {ι : Type} (m0 : Fin N → ι → β) (we : ℕ → Bool) (addr : ℕ → Fin N)
    (din : ℕ → ι → β) (l : ι) (t : ℕ) :
    (fun a => mem m0 we addr din t a l) = mem (fun a => m0 a l) we addr (fun s => din s l) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext a
    rw [mem_succ, mem_succ]
    by_cases hw : we t
    · simp only [hw, ite_true]
      have := congrFun ih a
      by_cases ha : a = addr t
      · subst ha; simp
      · simp [Function.update_of_ne ha, this]
    · simp only [hw]; exact congrFun ih a

/-! ## The counter / sync-filter control (shared by order 2, in-place and double buffer) -/

/-- `Counter` (low `map_bits` bits) and `sync_seen`, as registers; `rst` = `address_sync`
  (patched) or `sync` (stock), see `addrSync`. -/
def ctl [NeZero N] {γ : Type} (v : Variant) (inp : ℕ → Inp γ) : ℕ → Fin N × Bool
  | 0 => (0, false)
  | t + 1 =>
    ((cntNext (addrSync v (ctl v inp t).2 (ctl v inp t).1 (inp t)) (inp t).en (ctl v inp t).1),
     (ctl v inp t).2 || (inp t).sync)

/-- Number of enabled cycles in `[r, t)`. -/
def nen {γ : Type} (inp : ℕ → Inp γ) (r t : ℕ) : ℕ :=
  ((Finset.Ico r t).filter (fun s => (inp s).en = true)).card

theorem nen_self {γ : Type} (inp : ℕ → Inp γ) (r : ℕ) : nen inp r r = 0 := by simp [nen]

theorem nen_succ {γ : Type} (inp : ℕ → Inp γ) {r t : ℕ} (h : r ≤ t) :
    nen inp r (t + 1) = nen inp r t + (if (inp t).en = true then 1 else 0) := by
  unfold nen
  rw [Nat.Ico_succ_right_eq_insert_Ico h, Finset.filter_insert]
  split_ifs with he
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem nen_le {γ : Type} (inp : ℕ → Inp γ) (r t : ℕ) : nen inp r t ≤ t - r := by
  unfold nen
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem nen_mono {γ : Type} (inp : ℕ → Inp γ) {r t u : ℕ} (h1 : r ≤ t) (h2 : t ≤ u) :
    nen inp r t ≤ nen inp r u := by
  unfold nen
  apply Finset.card_le_card
  intro s hs; simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
  exact ⟨⟨hs.1.1, by omega⟩, hs.2⟩

theorem nen_pos {γ : Type} (inp : ℕ → Inp γ) {r t : ℕ} (h : r < t) (he : (inp r).en = true) :
    1 ≤ nen inp r t := by
  unfold nen
  apply Finset.card_pos.2
  exact ⟨r, by simp [Finset.mem_filter, Finset.mem_Ico, h, he]⟩

end HW
end Reorder
