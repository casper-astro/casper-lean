/-
Independent event specification for the pinned frame_len_checker family.
This specification never calls the drawing, primitive interpreter, or runner.
-/
import CasperLean.Blocks.FrameLenChecker

namespace Casper.Blocks.FrameLenChecker

/-- Only an admitted marker terminates the currently open frame. -/
def terminal (i : Input) : Bool := i.valid && (i.eof || i.badFrame)

/-- Unbounded number of admitted words after the most recent admitted terminal,
excluding clock t. This count does not wrap with the implementation register. -/
def openWords (input : Nat → Input) : Nat → Nat
  | 0 => 0
  | t+1 => if terminal (input t) then 0
      else openWords input t + (if (input t).valid then 1 else 0)

/-- Number of admitted input events in [start,start+n). -/
def admitted (input : Nat → Input) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => admitted input start n + (if (input (start+n)).valid then 1 else 0)

/-- Independent unsigned saturation of the resolved constant. -/
def limit (w : Nat) (threshold : Int) : Nat := min threshold.toNat (2^w-1)

/-- Independent public output: compare the finite-width residue of the event
count to the independently specified resolved constant, on terminal clocks. -/
def errorSpec (w : Nat) (threshold : Int) (input : Nat → Input) (t : Nat) : Bool :=
  terminal (input t) && decide (openWords input t % 2^w ≠ limit w threshold)

theorem width_pos (n : Nat) : 0 < width n := by simp [width]

/-- The extra width bit makes every positive source length strictly smaller
than the counter modulus, including lengths that are exact powers of two. -/
theorem length_lt_modulus (n : Nat) : n < 2 ^ width n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  have hp : 0 < 2 ^ Nat.clog 2 n := Nat.pow_pos (by decide)
  simp only [width, pow_succ]
  omega

theorem width_one : width 1 = 1 := by simp [width]

theorem library_default_width : width 644 = 11 := by decide

theorem historical_selected_width : width 4 = 3 := by decide

theorem width_power_of_two (k : Nat) : width (2^k) = k+1 := by
  simp [width, Nat.clog_pow]

theorem limit_lt_modulus (w : Nat) (threshold : Int) : limit w threshold < 2^w := by
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  have hm := Nat.min_le_right threshold.toNat (2^w-1)
  simp only [limit]
  omega

theorem limit_nonpositive (w : Nat) (threshold : Int) (h : threshold ≤ 0) :
    limit w threshold = 0 := by
  have ht : threshold.toNat = 0 := by omega
  simp [limit, ht]

theorem limit_saturated (w : Nat) (threshold : Int)
    (h : (2^w-1 : Nat) ≤ threshold) : limit w threshold = 2^w-1 := by
  have ht : 2^w-1 ≤ threshold.toNat := by omega
  exact Nat.min_eq_right ht

theorem limit_length (n : Nat) (hn : 0 < n) :
    limit (width n) ((n : Int)-1) = n-1 := by
  have ht : ((n : Int)-1).toNat = n-1 := by omega
  have hfit : n-1 ≤ 2 ^ width n - 1 := by have := length_lt_modulus n; omega
  simp [limit, ht, Nat.min_eq_left hfit]

theorem limit_positive_int (n : Int) (hn : 0 < n) :
    limit (width n.toNat) (n-1) = n.toNat-1 := by
  have heq : (n.toNat : Int) = n := by omega
  simpa [heq] using limit_length n.toNat (by omega)

theorem frameLenChecker_nonpositive (n : Int) (h : n ≤ 0) :
    frameLenChecker n = .error "frame_len_checker: mask logarithm has no finite real width" := by
  simp [frameLenChecker, h]

theorem frameLenChecker_positive (n : Int) (h : 0 < n) :
    frameLenChecker n = .ok (drawing (width n.toNat) (n-1)) := by
  simp [frameLenChecker, not_le.mpr h]

/-- Exhaustive integer-adapter partition. The error is the Lean adapter's
diagnostic; it is not attributed to a source validation callback. -/
theorem configuration_coverage (n : Int) :
    (n ≤ 0 ∧ frameLenChecker n =
      .error "frame_len_checker: mask logarithm has no finite real width") ∨
    (0 < n ∧ frameLenChecker n = .ok (drawing (width n.toNat) (n-1))) := by
  by_cases h : n ≤ 0
  · exact Or.inl ⟨h, frameLenChecker_nonpositive n h⟩
  · exact Or.inr ⟨by omega, frameLenChecker_positive n (by omega)⟩

theorem terminal_iff (i : Input) :
    terminal i = true ↔ i.valid = true ∧ (i.eof = true ∨ i.badFrame = true) := by
  simp [terminal, Bool.or_eq_true]

theorem terminal_requires_valid (i : Input) (h : terminal i = true) : i.valid = true :=
  (terminal_iff i).mp h |>.1

theorem openWords_terminal (input : Nat → Input) (t : Nat)
    (h : terminal (input t) = true) : openWords input (t+1) = 0 := by
  simp [openWords, h]

theorem openWords_stalled (input : Nat → Input) (t : Nat)
    (h : (input t).valid = false) :
    openWords input (t+1) = openWords input t ∧
    errorSpec w threshold input t = false := by
  simp [openWords, errorSpec, terminal, h]

/-- Every admitted nonterminal advances exactly one event position. -/
theorem openWords_admitted (input : Nat → Input) (t : Nat)
    (quiet : terminal (input t) = false) (valid : (input t).valid = true) :
    openWords input (t+1) = openWords input t + 1 := by
  simp [openWords, quiet, valid]

theorem errorSpec_nonterminal (input : Nat → Input) (t : Nat)
    (quiet : terminal (input t) = false) : errorSpec w threshold input t = false := by
  simp [errorSpec, quiet]

theorem errorSpec_zero_width (threshold : Int) (input : Nat → Input) (t : Nat) :
    errorSpec 0 threshold input t = false := by
  simp [errorSpec, limit, Nat.mod_one]

/-- Extending a history cannot change an already observed pre-edge event count. -/
theorem openWords_prefix (input other : Nat → Input) (t : Nat)
    (h : ∀ j < t, input j = other j) : openWords input t = openWords other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [openWords, openWords, h t (by omega), ih (fun j hj => h j (by omega))]

/-- Public observations use only the current input and its finite prefix. -/
theorem errorSpec_prefix (w : Nat) (threshold : Int) (input other : Nat → Input) (t : Nat)
    (h : ∀ j ≤ t, input j = other j) :
    errorSpec w threshold input t = errorSpec w threshold other t := by
  rw [errorSpec, errorSpec, h t (by omega), openWords_prefix input other t (fun j hj => h j (by omega))]

theorem admitted_append (input : Nat → Input) (start m n : Nat) :
    admitted input start (m+n) = admitted input start m + admitted input (start+m) n := by
  induction n with
  | zero => simp [admitted]
  | succ n ih => simp [admitted, ih, Nat.add_assoc]

theorem admitted_le_time (input : Nat → Input) (start n : Nat) : admitted input start n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : (input (start+n)).valid <;> simp [admitted, h] <;> omega

theorem admitted_mono (input : Nat → Input) (start m n : Nat) (h : m ≤ n) :
    admitted input start m ≤ admitted input start n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [admitted_append]
  omega

theorem admitted_valid_index (input : Nat → Input) (start j : Nat)
    (valid : (input (start+j)).valid = true) :
    admitted input start (j+1) = admitted input start j + 1 := by
  simp [admitted, valid]

theorem admitted_stalled_index (input : Nat → Input) (start j : Nat)
    (invalid : (input (start+j)).valid = false) :
    admitted input start (j+1) = admitted input start j := by
  simp [admitted, invalid]

/-- Distinct admitted events have strictly increasing ordinal positions; equal
payloads cannot conceal duplication or loss because the interface has no payload. -/
theorem admitted_event_indices_distinct (input : Nat → Input) (start j k : Nat)
    (order : j < k) (valid : (input (start+j)).valid = true) :
    admitted input start j < admitted input start k := by
  have hs := admitted_valid_index input start j valid
  have hm := admitted_mono input start (j+1) k (by omega)
  omega

/-- Arbitrary stalls and invalid markers preserve the exact admitted-event
positions until the next admitted terminal. -/
theorem frame_positions (input : Nat → Input) (start n : Nat)
    (quiet : ∀ j < n, terminal (input (start+j)) = false) :
    openWords input (start+n) = openWords input start + admitted input start n := by
  induction n with
  | zero => simp [admitted]
  | succ n ih =>
    rw [show start+(n+1)=start+n+1 by omega, openWords]
    simp only [quiet n (by omega), Bool.false_eq_true, ite_false]
    rw [ih (fun j hj => quiet j (by omega))]
    simp [admitted, Nat.add_assoc]

theorem residue_successor_iff (a m n : Nat) (hm : 0 < m) (hn : 0 < n) (hfit : n < m) :
    (a+1) % m = n ↔ a % m = n-1 := by
  have hr := Nat.mod_lt a hm
  have hm1 : 1 < m := by omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm1]
  by_cases hwrap : a % m + 1 = m
  · rw [hwrap, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show a % m + 1 < m by omega)]
    omega

/-- Complete positive-integer frame classification, counting the terminal word.
All lengths differing by a whole counter modulus are intentionally aliases. -/
theorem completed_frame (n : Nat) (hn : 0 < n) (input : Nat → Input) (t : Nat)
    (last : terminal (input t) = true) :
    errorSpec (width n) ((n : Int)-1) input t = false ↔
      (openWords input t + 1) % 2^width n = n := by
  rw [errorSpec, last, limit_length n hn]
  simp only [Bool.true_and, decide_eq_false_iff_not, ne_eq, not_not]
  exact (residue_successor_iff _ _ _ (Nat.pow_pos (by decide)) hn (length_lt_modulus n)).symm

theorem completed_bounded (n : Nat) (hn : 0 < n) (input : Nat → Input) (t : Nat)
    (last : terminal (input t) = true) (bound : openWords input t + 1 ≤ 2^width n) :
    errorSpec (width n) ((n : Int)-1) input t = false ↔ openWords input t + 1 = n := by
  rw [completed_frame n hn input t last]
  by_cases heq : openWords input t + 1 = 2^width n
  · rw [heq, Nat.mod_self]
    have hfit := length_lt_modulus n
    omega
  · rw [Nat.mod_eq_of_lt (show openWords input t + 1 < 2^width n by omega)]

/-- Input-side service condition: exactly n-1 admitted nonterminals after a
fresh boundary, then an admitted terminal, suffices for same-clock acceptance. -/
theorem productive_completion (n : Nat) (hn : 0 < n) (input : Nat → Input) (start ticks : Nat)
    (fresh : openWords input start = 0)
    (quiet : ∀ j < ticks, terminal (input (start+j)) = false)
    (service : admitted input start ticks = n-1)
    (last : terminal (input (start+ticks)) = true) :
    errorSpec (width n) ((n : Int)-1) input (start+ticks) = false ∧
    openWords input (start+ticks+1) = 0 := by
  have hc : openWords input (start+ticks) = n-1 := by
    rw [frame_positions input start ticks quiet, fresh, service]
    simp
  refine ⟨?_, openWords_terminal input (start+ticks) last⟩
  rw [errorSpec, last, hc, limit_length n hn]
  have hfit : n-1 < 2^width n := by have := length_lt_modulus n; omega
  simp [Nat.mod_eq_of_lt hfit]

/-- Preserve the actual overlength behavior instead of repairing it privately. -/
theorem overlength_alias (n k : Nat) (hn : 0 < n) (input : Nat → Input) (t : Nat)
    (count : openWords input t = n-1 + k * 2^width n)
    (last : terminal (input t) = true) :
    errorSpec (width n) ((n : Int)-1) input t = false := by
  rw [errorSpec, last, count, limit_length n hn]
  have hfit : n-1 < 2^width n := by have := length_lt_modulus n; omega
  simp [Nat.add_mod, Nat.mod_eq_of_lt hfit]

/-- A concrete, parameterized useful input history, with a terminal after n
admitted nonterminals. It is productive for every natural n, including zero. -/
def witnessInput (n t : Nat) : Input := ⟨true, decide (t=n), false⟩

theorem witness_terminal (n t : Nat) : terminal (witnessInput n t) = decide (t=n) := by
  simp [terminal, witnessInput]

theorem witness_openWords (n t : Nat) (h : t ≤ n) : openWords (witnessInput n) t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t ≠ n := by omega
    simp [openWords, terminal, ht, witnessInput, ih (by omega)]

/-- Productive satisfiability is proved for every positive family parameter. -/
theorem productive_witness (n : Nat) (hn : 0 < n) :
    terminal (witnessInput (n-1) (n-1)) = true ∧
    openWords (witnessInput (n-1)) (n-1) = n-1 ∧
    errorSpec (width n) ((n : Int)-1) (witnessInput (n-1)) (n-1) = false ∧
    openWords (witnessInput (n-1)) n = 0 := by
  have ht : terminal (witnessInput (n-1) (n-1)) = true := by simp [witness_terminal]
  have hc := witness_openWords (n-1) (n-1) (by omega)
  refine ⟨ht, hc, ?_, ?_⟩
  · exact overlength_alias n 0 hn _ _ (by simpa using hc) ht
  · have hz := openWords_terminal (witnessInput (n-1)) (n-1) ht
    simpa [Nat.sub_add_cancel hn] using hz

/-- Every resolved width/constant pair has a terminal history, including the
zero-width extension and constants outside the unsigned interval. -/
theorem resolved_productive_witness (w : Nat) (threshold : Int) :
    terminal (witnessInput (limit w threshold) (limit w threshold)) = true ∧
    errorSpec w threshold (witnessInput (limit w threshold)) (limit w threshold) = false ∧
    openWords (witnessInput (limit w threshold)) (limit w threshold+1) = 0 := by
  have ht : terminal (witnessInput (limit w threshold) (limit w threshold)) = true := by
    simp [witness_terminal]
  refine ⟨ht, ?_, openWords_terminal _ _ ht⟩
  rw [errorSpec, ht, witness_openWords _ _ (by omega)]
  simp [Nat.mod_eq_of_lt (limit_lt_modulus w threshold)]

/-- Nonzero resolved widths also admit an observable error: the legal input
domain is not restricted to zero/error-free executions. -/
theorem resolved_error_witness (w : Nat) (threshold : Int) (hw : 0 < w) :
    ∃ input : Nat → Input, ∃ t : Nat,
      terminal (input t) = true ∧ errorSpec w threshold input t = true := by
  have hm : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  by_cases h : limit w threshold = 0
  · refine ⟨witnessInput 1, 1, by simp [witness_terminal], ?_⟩
    rw [errorSpec, witness_terminal, witness_openWords _ _ (by omega), h]
    simp [Nat.mod_eq_of_lt hm]
  · refine ⟨witnessInput 0, 0, by simp [witness_terminal], ?_⟩
    simp [errorSpec, witness_terminal, openWords, Ne.symm h]

theorem successor_modulus (a n : Nat) (hn : 0 < n) :
    (a+1)%n = if a%n = n-1 then 0 else a%n+1 := by
  by_cases hone : n = 1
  · simp [hone, Nat.mod_one]
  · have hn1 : 1 < n := by omega
    have hr := Nat.mod_lt a hn
    rw [Nat.add_mod, Nat.mod_eq_of_lt hn1]
    by_cases h : a%n = n-1
    · have heq : a%n+1 = n := by omega
      simp [h, Nat.sub_add_cancel hn, Nat.mod_self]
    · have hlt : a%n+1 < n := by omega
      simp [h, Nat.mod_eq_of_lt hlt]

/-- Continuous productive traffic: one admitted terminal every n clocks.
The n=1 class asserts a terminal on every clock. -/
def periodicInput (n t : Nat) : Input := ⟨true, decide (t%n=n-1), false⟩

theorem periodic_terminal (n t : Nat) :
    terminal (periodicInput n t) = decide (t%n=n-1) := by
  simp [terminal, periodicInput]

/-- Parameterized invariant for an indefinitely productive legal history. -/
theorem periodic_openWords (n : Nat) (hn : 0 < n) (t : Nat) :
    openWords (periodicInput n) t = t%n := by
  induction t with
  | zero => simp [openWords]
  | succ t ih =>
    simp [openWords, terminal, periodicInput, ih, successor_modulus t n hn]

theorem periodic_correct (n : Nat) (hn : 0 < n) (t : Nat) :
    errorSpec (width n) ((n : Int)-1) (periodicInput n) t = false := by
  rw [errorSpec, periodic_terminal, periodic_openWords n hn t, limit_length n hn]
  by_cases h : t%n = n-1
  · have hfit : n-1 < 2^width n := by have := length_lt_modulus n; omega
    simp [h, Nat.mod_eq_of_lt hfit]
  · simp [h]

/-- Every period has a delivered same-clock terminal classification, with no
finite stopping point or output-side fairness premise. -/
theorem periodic_progress (n : Nat) (hn : 0 < n) (k : Nat) :
    terminal (periodicInput n (k*n+(n-1))) = true ∧
    errorSpec (width n) ((n : Int)-1) (periodicInput n) (k*n+(n-1)) = false ∧
    openWords (periodicInput n) (k*n+(n-1)+1) = 0 := by
  have hpred : n-1 < n := by omega
  have ht : terminal (periodicInput n (k*n+(n-1))) = true := by
    simp [periodic_terminal, Nat.add_mod, Nat.mod_eq_of_lt hpred]
  exact ⟨ht, periodic_correct n hn _, openWords_terminal _ _ ht⟩

end Casper.Blocks.FrameLenChecker
