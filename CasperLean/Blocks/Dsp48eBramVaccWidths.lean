import CasperLean.Blocks.Dsp48eBramVaccPulse

/-!
# Source counter widths and physical RAM capacity

The source expressions are `ceil(log2(vec_len+1))` for the pulse counter and
`max(ceil(log2(vec_len-2)),2)` for the RAM address counter.  `ceilLog2` is their
exact integer mathematical interpretation.  MATLAB floating-point evaluation,
vendor resource limits, and the handling of unrepresentable raw inputs remain
outside this Lean interpretation.
-/

namespace Casper.Dsp48eBramVacc

/-- Least nonnegative exponent whose power of two is at least n. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def pulseBits (c : Config) : Nat := ceilLog2 (c.length + 1)
def addressBits (c : Config) : Nat := max (ceilLog2 (c.length - 2)) 2
def ramDepth (c : Config) : Nat := 2 ^ addressBits c

private theorem below_next_power (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : 2 ≤ n
  · have hb := below_next_power (n / 2)
    rw [Nat.log2_def, ite_eq_left hn, Nat.pow_succ]
    omega
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl <;> decide
termination_by n
decreasing_by exact Nat.log2_terminates _ hn

private theorem lower_log_power (n : Nat) (hn : 0 < n) : 2 ^ Nat.log2 n ≤ n := by
  by_cases htwo : 2 ≤ n
  · have hp : 0 < n / 2 := by omega
    have hb := lower_log_power (n / 2) hp
    rw [Nat.log2_def, ite_eq_left htwo, Nat.pow_succ]
    omega
  · have hone : n = 1 := by omega
    subst n
    decide
termination_by n
decreasing_by exact Nat.log2_terminates _ htwo

private theorem two_power_mono {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hprev : a ≤ b
    · have hp := ih hprev
      rw [Nat.pow_succ]
      omega
    · have ha : a = b + 1 := by omega
      subst a
      exact Nat.le_refl _

theorem ceilLog2_covers (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  by_cases hsmall : n ≤ 1
  · simp [ceilLog2, hsmall]
  · have hb := below_next_power (n - 1)
    simp only [ceilLog2, hsmall, ite_false]
    omega

theorem ceilLog2_lower (n : Nat) (hn : 1 < n) :
    2 ^ (ceilLog2 n - 1) < n := by
  have hsmall : ¬ n ≤ 1 := by omega
  have hb := lower_log_power (n - 1) (by omega)
  simp only [ceilLog2, hsmall, ite_false, Nat.add_sub_cancel]
  omega

/-- A proof that the formula really is the least sufficient natural width. -/
theorem ceilLog2_spec (n w : Nat) : n ≤ 2 ^ w ↔ ceilLog2 n ≤ w := by
  constructor
  · intro hcapacity
    by_cases horder : ceilLog2 n ≤ w
    · exact horder
    · have hnlarge : 1 < n := by
        by_cases hsmall : n ≤ 1
        · have hz : ceilLog2 n = 0 := by simp [ceilLog2, hsmall]
          omega
        · omega
      have hlower := ceilLog2_lower n hnlarge
      have hw : w ≤ ceilLog2 n - 1 := by omega
      have hpower := two_power_mono hw
      omega
  · intro horder
    exact Nat.le_trans (ceilLog2_covers n) (two_power_mono horder)

/-- Even the stopped count L fits; its increment never wraps before stopping. -/
theorem counter_width_adequacy (c : Config) : c.length < 2 ^ pulseBits c := by
  have hc := ceilLog2_covers (c.length + 1)
  change c.length < 2 ^ ceilLog2 (c.length + 1)
  omega

theorem counter_value_fits (c : Config) (value : Nat) (hv : value ≤ c.length) :
    value < 2 ^ pulseBits c := by
  have hc := counter_width_adequacy c
  omega

theorem reachable_counter_fits (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count < 2 ^ pulseBits c :=
  counter_value_fits c _ (pulseRun_count_bound c ns t)

theorem counter_increment_fits (c : Config) (value : Nat) (hv : value < c.length) :
    value + 1 < 2 ^ pulseBits c :=
  counter_value_fits c _ (by omega)

/-- Realizing the reachable natural counter in the source bit width loses no
information, including its terminal count and all enabled increments. -/
theorem counter_binary_realization (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count % 2 ^ pulseBits c = (pulseRun c ns t).count :=
  Nat.mod_eq_of_lt (reachable_counter_fits c ns t)

theorem address_padding (c : Config) : 2 ≤ addressBits c := by
  exact Nat.le_max_right _ _

theorem delay_length_fits_depth (c : Config) : c.length - 2 ≤ ramDepth c := by
  have hceil := ceilLog2_covers (c.length - 2)
  have hpad : ceilLog2 (c.length - 2) ≤ addressBits c := Nat.le_max_left _ _
  exact Nat.le_trans hceil (two_power_mono hpad)

/-- All active addresses fit the physical RAM and the mandated minimum width
is preserved.  The source visits L-4 cells within the larger allocated RAM. -/
theorem ram_depth_adequacy (c : Config) :
    c.ramPeriod < ramDepth c ∧ 4 ≤ ramDepth c ∧ 2 ≤ addressBits c := by
  have hl := c.length_ge
  have hd := delay_length_fits_depth c
  have hp := address_padding c
  have hfour : 2 ^ 2 ≤ 2 ^ addressBits c := two_power_mono hp
  refine ⟨?_, hfour, hp⟩
  unfold Config.ramPeriod
  omega

theorem active_address_fits (c : Config) (address : Nat)
    (ha : address < c.ramPeriod) : address < ramDepth c := by
  exact Nat.lt_trans ha (ram_depth_adequacy c).1

theorem address_binary_realization (c : Config) (address : Nat)
    (ha : address < c.ramPeriod) : address % 2 ^ addressBits c = address :=
  Nat.mod_eq_of_lt (active_address_fits c address ha)

theorem limited_counter_terminal_fits (c : Config) :
    c.ramPeriod - 1 < ramDepth c := by
  have hk := ram_period_positive c
  have hd := (ram_depth_adequacy c).1
  omega

/-- The configured widths are the least widths covering the source quantities,
including the two-bit address floor. -/
theorem exact_geometry (c : Config) (w : Nat) :
    (pulseBits c ≤ w ↔ c.length < 2 ^ w) ∧
    (addressBits c ≤ w ↔ c.length - 2 ≤ 2 ^ w ∧ 2 ≤ w) ∧
    ramDepth c = 2 ^ max (ceilLog2 (c.length - 2)) 2 ∧
    c.ramPeriod = c.length - 4 := by
  refine ⟨(ceilLog2_spec (c.length + 1) w).symm, ?_, rfl, rfl⟩
  simp only [addressBits, Nat.max_le, ← ceilLog2_spec]

end Casper.Dsp48eBramVacc
