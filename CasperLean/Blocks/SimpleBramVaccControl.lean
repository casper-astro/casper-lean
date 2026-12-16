import CasperLean.Blocks.SimpleBramVaccConfig
import Init.Data.BitVec.Lemmas

/-!
Cycle-exact pulse_ext/posedge composition for the embedded simple_bram_vacc
child. Outputs are observed before updating state. The independent public
specification records only input rising-edge clock identities, not counter
states, and includes the source's initial high-valid window.
-/

namespace Casper.SimpleBramVacc

structure Control where
  count : Nat
  previous : Bool
  deriving DecidableEq, Repr

/-- Source comparator is `count != L`, not a test of the current input. -/
def valid (L : Nat) (q : Control) : Bool := decide (q.count ≠ L)

/-- Reset has priority over enable. The comparator drives the enable pin, so
the counter holds at L. There is no external enable or reset input. -/
def controlStep (L : Nat) (q : Control) (newAcc : Bool) : Control :=
  ⟨if newAcc && !q.previous then 0
    else if q.count = L then q.count else q.count + 1, newAcc⟩

def controlRun (L : Nat) (newAcc : Nat → Bool) : Nat → Control
  | 0 => ⟨0, false⟩
  | t + 1 => controlStep L (controlRun L newAcc t) (newAcc t)

/-- The one-cycle input history used by an input-only specification. -/
def previousInput (newAcc : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => newAcc t

def risingEdge (newAcc : Nat → Bool) (t : Nat) : Bool :=
  newAcc t && !previousInput newAcc t

/-- The newest window-start clock strictly after an input rising edge already
observed by time t. Clock zero is the initialized window's start marker. -/
def lastStart (newAcc : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if risingEdge newAcc t then t + 1 else lastStart newAcc t

def age (newAcc : Nat → Bool) (t : Nat) : Nat := t - lastStart newAcc t

def validSpec (L : Nat) (newAcc : Nat → Bool) (t : Nat) : Bool :=
  decide (age newAcc t < L)

theorem control_previous (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    (controlRun L newAcc t).previous = previousInput newAcc t := by
  cases t <;> rfl

theorem control_count_succ (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    (controlRun L newAcc (t + 1)).count =
      if risingEdge newAcc t then 0
      else if (controlRun L newAcc t).count = L then (controlRun L newAcc t).count
      else (controlRun L newAcc t).count + 1 := by
  simp only [controlRun, controlStep, control_previous, risingEdge]
  rfl

theorem lastStart_le (newAcc : Nat → Bool) (t : Nat) : lastStart newAcc t ≤ t := by
  induction t with
  | zero => simp [lastStart]
  | succ t ih =>
    simp only [lastStart]
    split <;> omega

theorem age_succ (newAcc : Nat → Bool) (t : Nat) :
    age newAcc (t + 1) =
      if risingEdge newAcc t then 0 else age newAcc t + 1 := by
  have h := lastStart_le newAcc t
  cases hr : risingEdge newAcc t <;> simp [age, lastStart, hr] <;> omega

/-- Full arbitrary-history counter refinement to elapsed time after the most
recent input edge. Neither side assumes the desired valid output. -/
theorem control_count_refinement (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    (controlRun L newAcc t).count = min L (age newAcc t) := by
  induction t with
  | zero => simp [controlRun, age, lastStart]
  | succ t ih =>
    rw [control_count_succ, age_succ, ih]
    cases hr : risingEdge newAcc t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases ha : age newAcc t < L
      · have hm : min L (age newAcc t) = age newAcc t := by omega
        have hm' : min L (age newAcc t + 1) = age newAcc t + 1 := by omega
        rw [hm, hm']
        simp [show age newAcc t ≠ L by omega]
      · have hm : min L (age newAcc t) = L := by omega
        have hm' : min L (age newAcc t + 1) = L := by omega
        simp [hm, hm']
    · simp

theorem control_count_bound (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    (controlRun L newAcc t).count ≤ L := by
  rw [control_count_refinement]
  omega

theorem control_valid_refinement (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    valid L (controlRun L newAcc t) = validSpec L newAcc t := by
  have h : (min L (age newAcc t) ≠ L) = (age newAcc t < L) := by
    apply propext
    omega
  simp only [valid, control_count_refinement, validSpec, h]

/-- Principal state-and-output control result, quantified over every finite
prefix of every Boolean new_acc history and every vector length. -/
theorem control_refinement (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    (controlRun L newAcc t).previous = previousInput newAcc t ∧
    (controlRun L newAcc t).count = min L (age newAcc t) ∧
    (controlRun L newAcc t).count ≤ L ∧
    valid L (controlRun L newAcc t) = validSpec L newAcc t :=
  ⟨control_previous L newAcc t, control_count_refinement L newAcc t,
    control_count_bound L newAcc t, control_valid_refinement L newAcc t⟩

/-- Explicit finite-width representation of the source unsigned counter. -/
structure WordControl (L : Nat) where
  count : BitVec (counterWidth L)
  previous : Bool
  deriving DecidableEq, Repr

def encodeControl (L : Nat) (q : Control) : WordControl L :=
  ⟨BitVec.ofNat (counterWidth L) q.count, q.previous⟩

def wordControlStep (L : Nat) (q : WordControl L) (newAcc : Bool) : WordControl L :=
  ⟨if newAcc && !q.previous then 0
    else if q.count.toNat = L then q.count else q.count + 1, newAcc⟩

def wordControlRun (L : Nat) (newAcc : Nat → Bool) : Nat → WordControl L
  | 0 => ⟨0, false⟩
  | t + 1 => wordControlStep L (wordControlRun L newAcc t) (newAcc t)

def wordValid (L : Nat) (q : WordControl L) : Bool := decide (q.count.toNat ≠ L)

theorem encoded_count_exact (L : Nat) (q : Control) (hq : q.count ≤ L) :
    (encodeControl L q).count.toNat = q.count := by
  have hlt : q.count < 2 ^ counterWidth L :=
    Nat.lt_of_le_of_lt hq (log2_upper_capacity L)
  simp [encodeControl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- The actual finite-word increment/reset/comparator composition refines the
natural-number transition on its proved invariant; overflow is not assumed. -/
theorem encoded_control_step (L : Nat) (q : Control) (x : Bool)
    (hq : q.count ≤ L) :
    wordControlStep L (encodeControl L q) x = encodeControl L (controlStep L q x) := by
  have hn : (BitVec.ofNat (counterWidth L) q.count).toNat = q.count :=
    encoded_count_exact L q hq
  have hm : L % 2 ^ counterWidth L = L := Nat.mod_eq_of_lt (log2_upper_capacity L)
  cases hr : x && !q.previous <;>
    by_cases he : q.count = L <;>
    simp [wordControlStep, encodeControl, controlStep, hn, hm, hr, he, BitVec.ofNat_add]

/-- The finite counter implementation-to-model bridge for all histories and
unbounded execution prefixes. -/
theorem word_control_refinement (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    wordControlRun L newAcc t = encodeControl L (controlRun L newAcc t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wordControlRun, ih, encoded_control_step L _ _ (control_count_bound L newAcc t)]
    rfl

theorem word_valid_refinement (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    wordValid L (wordControlRun L newAcc t) = validSpec L newAcc t := by
  rw [word_control_refinement]
  change decide ((encodeControl L (controlRun L newAcc t)).count.toNat ≠ L) = _
  rw [encoded_count_exact L _ (control_count_bound L newAcc t)]
  exact control_valid_refinement L newAcc t

/-- The marker is either startup or an actual contributing input-edge clock;
equal payloads cannot fabricate a reset identity. -/
theorem lastStart_origin (newAcc : Nat → Bool) (t : Nat) :
    lastStart newAcc t = 0 ∨
      ∃ s, s < t ∧ risingEdge newAcc s = true ∧ lastStart newAcc t = s + 1 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    cases hr : risingEdge newAcc t
    · simp only [lastStart, hr, Bool.false_eq_true, ↓reduceIte]
      rcases ih with h | ⟨s, hs, he, ho⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, by omega, he, ho⟩
    · exact Or.inr ⟨t, by omega, hr, by simp [lastStart, hr]⟩

theorem edge_le_lastStart (newAcc : Nat → Bool) (t s : Nat)
    (hs : s < t) (he : risingEdge newAcc s = true) :
    s + 1 ≤ lastStart newAcc t := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    cases hr : risingEdge newAcc t
    · have hne : s ≠ t := by
        intro h
        subst s
        rw [he] at hr
        contradiction
      have hst : s < t := by omega
      simpa [lastStart, hr] using ih s hst he
    · simp only [lastStart, hr, ↓reduceIte]
      omega

/-- Equivalent public contract phrased entirely as a bounded recent-edge
condition on input clocks, including the initialized startup window. -/
theorem valid_iff_recent_edge (L : Nat) (newAcc : Nat → Bool) (t : Nat) :
    valid L (controlRun L newAcc t) = true ↔
      t < L ∨ ∃ s, s < t ∧ risingEdge newAcc s = true ∧ t ≤ s + L := by
  rw [control_valid_refinement]
  simp only [validSpec, decide_eq_true_eq]
  constructor
  · intro h
    rcases lastStart_origin newAcc t with hz | ⟨s, hs, he, ho⟩
    · left
      simpa [age, hz] using h
    · right
      refine ⟨s, hs, he, ?_⟩
      simp only [age, ho] at h
      omega
  · rintro (h | ⟨s, hs, he, hwindow⟩)
    · unfold age
      omega
    · have hm := edge_le_lastStart newAcc t s hs he
      unfold age
      omega

/-- A rising edge resets next state even if counting was disabled. This is
the actual reset-before-enable priority at simultaneous control events. -/
theorem rising_reset_priority (L : Nat) (q : Control) (x : Bool)
    (hr : (x && !q.previous) = true) :
    (controlStep L q x).count = 0 ∧ (controlStep L q x).previous = x := by
  simp [controlStep, hr]

theorem edge_resets_next_clock (L : Nat) (newAcc : Nat → Bool) (s : Nat)
    (he : risingEdge newAcc s = true) :
    (controlRun L newAcc (s + 1)).count = 0 := by
  simp [control_count_succ, he]

/-- Every source edge supplies the entire L-clock subsequent high window.
Further edges may extend it, so no exclusion of simultaneous retriggers is
needed for this useful guarantee. -/
theorem edge_window (L : Nat) (newAcc : Nat → Bool) (s j : Nat)
    (he : risingEdge newAcc s = true) (hj : j < L) :
    valid L (controlRun L newAcc (s + 1 + j)) = true := by
  apply (valid_iff_recent_edge _ _ _).mpr
  exact Or.inr ⟨s, by omega, he, by omega⟩

theorem lastStart_after_edge (newAcc : Nat → Bool) (s j : Nat)
    (he : risingEdge newAcc s = true)
    (quiet : ∀ k, s < k → k ≤ s + j → risingEdge newAcc k = false) :
    lastStart newAcc (s + 1 + j) = s + 1 := by
  revert quiet
  induction j with
  | zero =>
    intro quiet
    simp [lastStart, he]
  | succ j ih =>
    intro quiet
    have hr : risingEdge newAcc (s + 1 + j) = false :=
      quiet _ (by omega) (by omega)
    rw [show s + 1 + (j + 1) = (s + 1 + j) + 1 by omega]
    simp only [lastStart, hr, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun k hk hkj => quiet k hk (by omega))

/-- Exact window end following a chosen input edge, under the explicit
input-side condition that no later edge has restarted this window. -/
theorem exact_edge_window (L : Nat) (newAcc : Nat → Bool) (s j : Nat)
    (he : risingEdge newAcc s = true)
    (quiet : ∀ k, s < k → k ≤ s + j → risingEdge newAcc k = false) :
    valid L (controlRun L newAcc (s + 1 + j)) = decide (j < L) := by
  rw [control_valid_refinement]
  simp [validSpec, age, lastStart_after_edge newAcc s j he quiet]

/-- Agreement on a finite input prefix suffices for state agreement at its
boundary. Infinite histories therefore give compatible arbitrary finite
executions, rather than requiring any information from future inputs. -/
theorem control_prefix_consistency (L : Nat) (x y : Nat → Bool) (t : Nat)
    (h : ∀ s, s < t → x s = y s) :
    controlRun L x t = controlRun L y t := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    have hp := ih (fun s hs => h s (by omega))
    simp only [controlRun, hp, h t (by omega)]

theorem no_edges_lastStart (newAcc : Nat → Bool)
    (h : ∀ s, risingEdge newAcc s = false) (t : Nat) :
    lastStart newAcc t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [lastStart, h, ih]

/-- The source asserts valid before any trigger, for exactly its first L
clocks. It does not assert that those outputs are completed integrations. -/
theorem no_trigger_valid (L t : Nat) :
    valid L (controlRun L (fun _ => false) t) = decide (t < L) := by
  have hz : lastStart (fun _ => false) t = 0 := by
    apply no_edges_lastStart
    intro s
    simp [risingEdge]
  simp [control_valid_refinement, validSpec, age, hz]

theorem startup_valid (L : Nat) (hL : 0 < L) (newAcc : Nat → Bool) :
    valid L (controlRun L newAcc 0) = true := by
  simp [valid, controlRun, show 0 ≠ L by omega]

theorem held_high_lastStart (t : Nat) : lastStart (fun _ => true) (t + 1) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [lastStart, risingEdge, previousInput] using ih

/-- Held-high input has only its first rising edge. The high window expires,
which distinguishes the implementation from a level-triggered extender. -/
theorem held_high_valid (L t : Nat) :
    valid L (controlRun L (fun _ => true) (t + 1)) = decide (t < L) := by
  simp [control_valid_refinement, validSpec, age, held_high_lastStart]

/-- An explicit input-side fairness condition suffices for infinitely many
public valid clocks; the premise says nothing about any implementation output. -/
theorem progress_of_recurring_edges (L : Nat) (hL : 0 < L) (newAcc : Nat → Bool)
    (service : ∀ deadline, ∃ s, deadline ≤ s ∧ risingEdge newAcc s = true) :
    ∀ deadline, ∃ t, deadline ≤ t ∧ valid L (controlRun L newAcc t) = true := by
  intro deadline
  obtain ⟨s, hs, he⟩ := service deadline
  refine ⟨s + 1, by omega, ?_⟩
  simpa using edge_window L newAcc s 0 he hL

def alternatingInput (t : Nat) : Bool := decide (t % 2 = 0)

theorem alternating_rising_edge (k : Nat) :
    risingEdge alternatingInput (2 * k) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [heq]
    simp only [risingEdge, previousInput, alternatingInput]
    have h0 : ((2 * k + 1) + 1) % 2 = 0 := by omega
    simp [h0]

/-- The explicit alternating input supplies a reset at least every two clocks.
Every supported family has L >= 6, so its valid output stays high forever. -/
theorem alternating_valid_all (c : Config) (t : Nat) :
    valid c.length (controlRun c.length alternatingInput t) = true := by
  cases t with
  | zero => exact startup_valid c.length (length_positive c) alternatingInput
  | succ t =>
    apply (valid_iff_recent_edge _ _ _).mpr
    have hL := length_ge_six c
    exact Or.inr ⟨2 * (t / 2), by omega, alternating_rising_edge _, by omega⟩

/-- Productive operation exists uniformly for every legal ring size, width,
binary point and signedness; no impossible control assumption is used. -/
theorem productive_control_witness (c : Config) (deadline : Nat) :
    deadline ≤ 2 * deadline + 1 ∧
      valid c.length (controlRun c.length alternatingInput (2 * deadline + 1)) = true := by
  refine ⟨by omega, ?_⟩
  simpa using edge_window c.length alternatingInput (2 * deadline) 0
    (alternating_rising_edge deadline) (length_positive c)

/-- The independent edge predicate uses just two adjacent raw input clocks. -/
theorem input_edge_exact (u : Nat → Bool) (s : Nat) :
    risingEdge u s = true ↔ u s = true ∧ (s = 0 ∨ u (s - 1) = false) := by
  cases s <;> simp [risingEdge, previousInput]

/-- A high plateau may begin at any clock. No quiet-edge premise is needed. -/
theorem held_interval_timing (L s j : Nat) (u : Nat → Bool)
    (before : s = 0 ∨ u (s - 1) = false)
    (high : ∀ k, s ≤ k → k ≤ s + j → u k = true) :
    valid L (controlRun L u (s + 1 + j)) = decide (j < L) ∧
    wordValid L (wordControlRun L u (s + 1 + j)) = decide (j < L) := by
  have he := (input_edge_exact u s).mpr ⟨high s (by omega) (by omega), before⟩
  have quiet : ∀ k, s < k → k ≤ s + j → risingEdge u k = false := by
    intro k hk hkj
    have hp := high (k - 1) (by omega) (by omega)
    cases k with
    | zero => omega
    | succ i => simp [risingEdge, previousInput, show u i = true from hp]
  have hv := exact_edge_window L u s j he quiet
  rw [word_valid_refinement, ← control_valid_refinement]
  exact ⟨hv, hv⟩

theorem startup_without_trigger_counterexample :
    valid 5 (controlRun 5 (fun _ => false) 0) = true ∧
      valid 5 (controlRun 5 (fun _ => false) 5) = false := by decide

end Casper.SimpleBramVacc
