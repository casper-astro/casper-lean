import CasperLean.Blocks.Dsp48eBramVaccNumerical

/-! Reachable internal word widths, initialization and inactive memory cells.
The theorems quantify every finite prefix of arbitrary input/control histories.
No child-correctness or output-contract hypothesis is assumed. -/

namespace Casper.Dsp48eBramVacc

theorem ingress_word_bound (z : Int) : ingress z < 2 ^ 48 := by
  have hi : (ingress z : Int) < (2 : Int) ^ 48 := by
    rw [ingress_cast]
    exact Int.emod_lt_of_pos z (integer_power_two_positive 48)
  exact Int.ofNat_lt.mp hi

theorem dsp_alu_word_bound (s : DspRegisters) : dspAlu s < 2 ^ 48 := by
  unfold dspAlu
  split
  · exact trunc_bound 48 s.c
  · split
    · exact trunc_bound 48 (s.ab + s.c)
    · decide

theorem dsp_load_word_bounds (c : Config) (feedback : Nat) (valid : Bool) (x : Input) :
    (dspLoad c feedback valid x).ab < 2 ^ 48 ∧
    (dspLoad c feedback valid x).c < 2 ^ 48 ∧
    ((dspLoad c feedback valid x).op = 12 ∨ (dspLoad c feedback valid x).op = 15) := by
  refine ⟨?_, ingress_word_bound x.numerator, ?_⟩
  · change splitJoinAB (trunc c.width feedback) < 2 ^ 48
    rw [split_join_exact]
    exact trunc_bound 48 _
  · cases valid <;> simp [dspLoad, opmode]

theorem pulse_step_count_bound (c : Config) (s : PulseState) (input : Bool)
    (hs : s.count ≤ c.length) : (pulseStep c s input).count ≤ c.length := by
  change (if input && !s.previous then 0
    else if pulseValid c s then s.count + 1 else s.count) ≤ c.length
  split
  · exact Nat.zero_le _
  · split
    · rename_i hvalid
      have hne : s.count ≠ c.length := by
        simp [pulseValid, extenderValid] at hvalid
        exact hvalid.2
      omega
    · exact hs

/-- All represented registers and memory cells initialize to zero; the edge
detector initializes low. There is no unspecified initial accumulator token. -/
theorem initial_state_exact :
    initial.pulse.previous = false ∧ initial.pulse.armed = false ∧ initial.pulse.count = 0 ∧
    initial.dsp.ab = 0 ∧ initial.dsp.c = 0 ∧ initial.dsp.op = 0 ∧
    initial.p = 0 ∧ initial.ram.cursor = 0 ∧
    (∀ a, initial.ram.slots a = 0) ∧ initial.read0 = 0 ∧ initial.read1 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

structure StateBounds (c : Config) (s : CircuitState) : Prop where
  p : s.p < 2 ^ 48
  ab : s.dsp.ab < 2 ^ 48
  cWord : s.dsp.c < 2 ^ 48
  op : s.dsp.op = 0 ∨ s.dsp.op = 12 ∨ s.dsp.op = 15
  memory : ∀ a, s.ram.slots a < 2 ^ 32
  read0 : s.read0 < 2 ^ 32
  read1 : s.read1 < 2 ^ 32
  inactive : ∀ a, c.ramPeriod ≤ a → s.ram.slots a = 0
  cursor : s.ram.cursor < c.ramPeriod
  count : s.pulse.count ≤ c.length

theorem initial_state_bounds (c : Config) : StateBounds c initial := by
  constructor
  · decide
  · decide
  · decide
  · exact Or.inl rfl
  · intro a
    change 0 < 2 ^ 32
    decide
  · decide
  · decide
  · intro a _
    rfl
  · change 0 < c.ramPeriod
    have := ram_period_positive c
    omega
  · change 0 ≤ c.length
    exact Nat.zero_le _

theorem step_state_bounds (c : Config) (s : CircuitState) (x : Input)
    (hs : StateBounds c s) : StateBounds c (step c s x) := by
  have hK : 0 < c.ramPeriod := by have := ram_period_positive c; omega
  have hd := dsp_load_word_bounds c (outputBits c s) (outputValid c s) x
  constructor
  · exact dsp_alu_word_bound s.dsp
  · exact hd.1
  · exact hd.2.1
  · exact Or.inr hd.2.2
  · intro a
    change (if a = s.ram.cursor % c.ramPeriod then trunc 32 s.p else s.ram.slots a) < 2 ^ 32
    split
    · exact trunc_bound 32 s.p
    · exact hs.memory a
  · exact hs.memory (s.ram.cursor % c.ramPeriod)
  · exact hs.read0
  · intro a ha
    change (Ring.step c.ramPeriod s.ram (trunc 32 s.p)).slots a = 0
    rw [Ring.step_slots_inactive c.ramPeriod hK s.ram (trunc 32 s.p) a ha]
    exact hs.inactive a ha
  · exact Ring.step_cursor_lt c.ramPeriod hK s.ram (trunc 32 s.p)
  · exact pulse_step_count_bound c s.pulse x.newAcc hs.count

theorem run_state_bounds (c : Config) (xs : Nat → Input) (t : Nat) :
    StateBounds c (run c xs t) := by
  induction t with
  | zero => exact initial_state_bounds c
  | succ t ih => exact step_state_bounds c (run c xs t) (xs t) ih

theorem inactive_ram_zero (c : Config) (xs : Nat → Input) (t a : Nat)
    (ha : c.ramPeriod ≤ a) : (run c xs t).ram.slots a = 0 :=
  (run_state_bounds c xs t).inactive a ha

theorem reachable_dsp_mode (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs t).dsp.op = 0 ∨ (run c xs t).dsp.op = 12 ∨ (run c xs t).dsp.op = 15 :=
  (run_state_bounds c xs t).op

theorem dsp_modes_after_startup (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs (t + 1)).dsp.op = 12 ∨ (run c xs (t + 1)).dsp.op = 15 :=
  (dsp_load_word_bounds c (outputBits c (run c xs t))
    (outputValid c (run c xs t)) (xs t)).2.2

/-- The full reachable-state invariant, without hidden child-correctness
premises. Even unused memory addresses remain zero, while every active word
stays within its physical 32- or 48-bit width for unbounded operation. -/
theorem state_invariants (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs t).p < 2 ^ 48 ∧
    (run c xs t).dsp.ab < 2 ^ 48 ∧
    (run c xs t).dsp.c < 2 ^ 48 ∧
    ((run c xs t).dsp.op = 0 ∨ (run c xs t).dsp.op = 12 ∨ (run c xs t).dsp.op = 15) ∧
    (∀ a, (run c xs t).ram.slots a < 2 ^ 32) ∧
    (run c xs t).read0 < 2 ^ 32 ∧
    (run c xs t).read1 < 2 ^ 32 ∧
    (∀ a, c.ramPeriod ≤ a → (run c xs t).ram.slots a = 0) ∧
    (run c xs t).ram.cursor < c.ramPeriod ∧
    (run c xs t).pulse.previous = previousInput (fun s => (xs s).newAcc) t ∧
    (run c xs t).pulse.count ≤ c.length ∧
    (run c xs t).pulse.armed = decide (0 < epoch (fun s => (xs s).newAcc) t) ∧
    (run c xs t).pulse.count = countSpec c (fun s => (xs s).newAcc) t := by
  have h := run_state_bounds c xs t
  refine ⟨h.p, h.ab, h.cWord, h.op, h.memory, h.read0, h.read1, h.inactive,
    h.cursor, ?_, h.count, ?_, ?_⟩
  · rw [run_pulse]
    exact pulseRun_previous c (fun s => (xs s).newAcc) t
  · rw [run_pulse]
    exact pulseRun_armed c (fun s => (xs s).newAcc) t
  · rw [run_pulse]
    exact pulseRun_count c (fun s => (xs s).newAcc) t

/-- The registered inputs, P, simultaneous old-data read/write and second
read register give the physical transition without invoking a child runner. -/
theorem physical_clock (c : Config) (s : CircuitState) (x : Input) :
    let next := step c s x
    let addr := s.ram.cursor % (c.length - 4)
    next.dsp.ab = (s.read1 % 2 ^ c.width) % 2 ^ 48 ∧
    next.dsp.c = (x.numerator % (2 ^ 48 : Int)).toNat ∧
    next.dsp.op = (if s.pulse.armed && s.pulse.count != c.length then 12 else 15) ∧
    next.p = (if s.dsp.op = 12 then s.dsp.c % 2 ^ 48
      else if s.dsp.op = 15 then (s.dsp.ab + s.dsp.c) % 2 ^ 48 else 0) ∧
    next.read0 = s.ram.slots addr ∧ next.read1 = s.read0 ∧
    next.ram.cursor = (s.ram.cursor + 1) % (c.length - 4) ∧
    (∀ a, next.ram.slots a = if a = addr then s.p % 2 ^ 32 else s.ram.slots a) := by
  dsimp only
  refine ⟨?_, rfl, ?_, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · simp only [step, dspLoad, split_join_exact, outputBits, trunc_idempotent]
    rfl
  · change opmode (outputValid c s) = if outputValid c s then 12 else 15
    cases outputValid c s <;> rfl

theorem public_decode (c : Config) (s : CircuitState) :
    let bits := s.read1 % 2 ^ c.width
    (observe c s).data =
      ⟨bits, c.width, c.arithmetic, c.binaryPoint,
        if c.arithmetic = .signed ∧ 2 ^ (c.width - 1) ≤ bits
          then (bits : Int) - (2 ^ c.width : Nat) else bits, 2 ^ c.binaryPoint⟩ := by
  cases ha : c.arithmetic <;> simp [observe, outputBits, decode, ha, signedNumerator, trunc]

end Casper.Dsp48eBramVacc
