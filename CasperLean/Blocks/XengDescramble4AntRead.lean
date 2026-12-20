import CasperLean.Blocks.XengDescrambleGate
import CasperLean.Core.Ports
import CasperLean.Blocks.XengDescramble4AntConfig
import CasperLean.Blocks.XengDescramble4AntControl

/-! The read controller's independent periodic delivery contract.
All four demultiplexing modes, both shipping-delay branches, every integral
resolved configuration, and arbitrary restart histories are covered. -/
namespace Casper.Blocks.XengDescramble4Ant

def familyReadConfig (c : Config) : ReadConfig :=
  { delay := c.shipDelay
    cutoff := c.shipCount
    timerModulus := 2 ^ c.timerBits
    addressModulus := 2 ^ c.readAddressBits }

def readWordCount (c : Config) : Nat := 10 * c.demux.factor
def readPeriod (c : Config) : Nat := c.shipDelay + 1

def autonomousReadState (c : Config) (t : Nat) : ReadState :=
  readState (familyReadConfig c) (fun _ => false) t

theorem read_word_count_positive (c : Config) : 0 < readWordCount c := by
  have h := demux_factor_positive c.demux
  unfold readWordCount
  omega

theorem read_period_positive (c : Config) : 0 < readPeriod c := by
  simp [readPeriod]

theorem read_timer_room (c : Config) : c.shipDelay < 2 ^ c.timerBits := by
  have h := ceilLog2_cover (c.shipDelay + 1)
  cases he : ceilLog2 (c.shipDelay + 1) with
  | zero =>
    rw [he] at h
    simp only [Nat.pow_zero] at h
    simp only [Config.timerBits, he]
    change c.shipDelay < 2
    omega
  | succ k =>
    rw [he] at h
    have hm : max 1 (k + 1) = k + 1 := by omega
    simp only [Config.timerBits, he, hm]
    omega

theorem read_address_room (c : Config) : readWordCount c < 2 ^ c.readAddressBits := by
  by_cases hz : c.shipDelay = 0
  · cases hd : c.demux <;>
      simp [readWordCount, Config.readAddressBits, Config.shipCount, hz, hd,
        Demux.factor, ceilLog2]
  · cases hd : c.demux <;>
      simp [readWordCount, Config.readAddressBits, Config.shipCount, hz, hd,
        Demux.factor, ceilLog2]

private theorem read_idle_phase_step (c : Config) (hd : 0 < c.shipDelay)
    (j r : Nat) (hj : j < readWordCount c) (hr : r < c.shipDelay) :
    readStep (familyReadConfig c) false ⟨r, j, false⟩ = ⟨r + 1, j, false⟩ := by
  have hmod : r + 1 < 2 ^ c.timerBits := by
    have h := read_timer_room c
    omega
  have hz : c.shipDelay ≠ 0 := by omega
  have hc : ¬ c.shipCount ≤ j := by
    have hs : c.shipCount = readWordCount c := by
      simp [Config.shipCount, hz, readWordCount]
    rw [hs]
    omega
  have ht : ¬ c.shipDelay ≤ r := by omega
  simp [readStep, familyReadConfig, countStep, readFire, readTick, ht, hc,
    Nat.mod_eq_of_lt hmod]

private theorem read_positive_tick_step (c : Config) (hd : 0 < c.shipDelay)
    (j : Nat) (hj : j < readWordCount c) :
    readStep (familyReadConfig c) false ⟨c.shipDelay, j, false⟩ =
      ⟨0, j + 1, false⟩ := by
  have hz : c.shipDelay ≠ 0 := by omega
  have hc : ¬ c.shipCount ≤ j := by
    have hs : c.shipCount = readWordCount c := by
      simp [Config.shipCount, hz, readWordCount]
    rw [hs]
    omega
  have hmod : j + 1 < 2 ^ c.readAddressBits := by
    have h := read_address_room c
    omega
  simp [readStep, familyReadConfig, countStep, readFire, readTick, hc,
    Nat.mod_eq_of_lt hmod]

/-- During a positive-delay block the timer visits every phase once, the
address is constant, and the stop latch remains clear. -/
theorem positive_read_phase (c : Config) (hd : 0 < c.shipDelay)
    (j r : Nat) (hj : j < readWordCount c) (hr : r ≤ c.shipDelay) :
    autonomousReadState c (j * readPeriod c + r) = ⟨r, j, false⟩ := by
  have blockStart : ∀ j, j ≤ readWordCount c →
      autonomousReadState c (j * readPeriod c) = ⟨0, j, false⟩ := by
    intro j
    induction j with
    | zero => intro _; simp [autonomousReadState, readState]
    | succ j ih =>
      intro hjs
      have hj' : j < readWordCount c := by omega
      have inner : ∀ r, r ≤ c.shipDelay →
          autonomousReadState c (j * readPeriod c + r) = ⟨r, j, false⟩ := by
        intro r
        induction r with
        | zero => intro _; simpa using ih (by omega)
        | succ r ihr =>
          intro hrs
          have hr' : r < c.shipDelay := by omega
          have hi := ihr (by omega)
          have htime : j * readPeriod c + (r + 1) =
              (j * readPeriod c + r) + 1 := by omega
          rw [htime]
          simp only [autonomousReadState, readState]
          change readStep (familyReadConfig c) false
            (autonomousReadState c (j * readPeriod c + r)) = _
          rw [hi, read_idle_phase_step c hd j r hj' hr']
      have hi := inner c.shipDelay (by omega)
      have htime : (j + 1) * readPeriod c =
          (j * readPeriod c + c.shipDelay) + 1 := by
        simp [Nat.add_mul, readPeriod, Nat.add_assoc]
      rw [htime]
      simp only [autonomousReadState, readState]
      change readStep (familyReadConfig c) false
        (autonomousReadState c (j * readPeriod c + c.shipDelay)) = _
      rw [hi, read_positive_tick_step c hd j hj']
  have inner : ∀ r, r ≤ c.shipDelay →
      autonomousReadState c (j * readPeriod c + r) = ⟨r, j, false⟩ := by
    intro r
    induction r with
    | zero => intro _; simpa using blockStart j (by omega)
    | succ r ih =>
      intro hrs
      have hr' : r < c.shipDelay := by omega
      have hi := ih (by omega)
      have htime : j * readPeriod c + (r + 1) =
          (j * readPeriod c + r) + 1 := by omega
      rw [htime]
      simp only [autonomousReadState, readState]
      change readStep (familyReadConfig c) false
        (autonomousReadState c (j * readPeriod c + r)) = _
      rw [hi, read_idle_phase_step c hd j r hj hr']
  exact inner r hr

/-- With zero delay every live clock delivers one successive address. -/
theorem zero_delay_read_phase (c : Config) (hz : c.shipDelay = 0)
    (j : Nat) (hj : j < readWordCount c) :
    autonomousReadState c j = ⟨0, j, false⟩ := by
  have phases : ∀ j, j < readWordCount c → autonomousReadState c j = ⟨0, j, false⟩ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hjs
      have hi := ih (by omega)
      have hc : ¬ c.shipCount ≤ j := by
        have hs : c.shipCount = readWordCount c - 1 := by
          simp [Config.shipCount, hz, readWordCount]
        rw [hs]
        omega
      have hmod : j + 1 < 2 ^ c.readAddressBits := by
        have h := read_address_room c
        omega
      change readStep (familyReadConfig c) false (autonomousReadState c j) = _
      rw [hi]
      simp [readStep, familyReadConfig, countStep, readFire, readTick, hz, hc,
        Nat.mod_eq_of_lt hmod]
  exact phases j hj

/-- Independent block/phase specification before the last delivery. -/
theorem read_phase (c : Config) (j r : Nat)
    (hj : j < readWordCount c) (hr : r ≤ c.shipDelay) :
    autonomousReadState c (j * readPeriod c + r) = ⟨r, j, false⟩ := by
  by_cases hz : c.shipDelay = 0
  · have hr0 : r = 0 := by omega
    simpa [readPeriod, hz, hr0] using zero_delay_read_phase c hz j hj
  · exact positive_read_phase c (by omega) j r hj hr

/-- Every expected event is produced; payload equality is not used as event
identity, since the actual memory address is the event's index. -/
theorem periodic_read_event (c : Config) (j : Nat) (hj : j < readWordCount c) :
    readFire (familyReadConfig c)
      (autonomousReadState c (j * readPeriod c + c.shipDelay)) = true ∧
    (autonomousReadState c (j * readPeriod c + c.shipDelay)).address = j := by
  rw [read_phase c j c.shipDelay hj (by omega)]
  simp [readFire, readTick, familyReadConfig]

theorem read_no_intermediate_fire (c : Config) (j r : Nat)
    (hj : j < readWordCount c) (hr : r < c.shipDelay) :
    readFire (familyReadConfig c) (autonomousReadState c (j * readPeriod c + r)) = false := by
  rw [read_phase c j r hj (by omega)]
  have ht : ¬ c.shipDelay ≤ r := by omega
  simp [readFire, readTick, familyReadConfig, ht]

private theorem stopped_persists (c : Config) (t : Nat)
    (hstop : (autonomousReadState c t).stopped = true) (n : Nat) :
    (autonomousReadState c (t + n)).stopped = true := by
  induction n with
  | zero => simpa using hstop
  | succ n ih =>
    have he : t + (n + 1) = (t + n) + 1 := by omega
    rw [he]
    change (readStep (familyReadConfig c) false
      (autonomousReadState c (t + n))).stopped = true
    simp [readStep, ih]

private theorem zero_delay_stopped (c : Config) (hz : c.shipDelay = 0) :
    (autonomousReadState c (readWordCount c)).stopped = true := by
  have hn := read_word_count_positive c
  have hj : readWordCount c - 1 < readWordCount c := by omega
  have hs := zero_delay_read_phase c hz (readWordCount c - 1) hj
  have he : readWordCount c = (readWordCount c - 1) + 1 := by omega
  rw [he]
  change (readStep (familyReadConfig c) false
    (autonomousReadState c (readWordCount c - 1))).stopped = true
  rw [hs]
  simp [readStep, familyReadConfig, Config.shipCount, hz, readWordCount]

private theorem positive_read_end (c : Config) (hd : 0 < c.shipDelay) :
    autonomousReadState c (readWordCount c * readPeriod c) =
      ⟨0, readWordCount c, false⟩ := by
  have hn := read_word_count_positive c
  have hj : readWordCount c - 1 < readWordCount c := by omega
  have hs := positive_read_phase c hd (readWordCount c - 1) c.shipDelay hj (by omega)
  have hn' : readWordCount c = (readWordCount c - 1) + 1 := by omega
  have he : readWordCount c * readPeriod c =
      ((readWordCount c - 1) * readPeriod c + c.shipDelay) + 1 := by
    calc
      readWordCount c * readPeriod c =
          ((readWordCount c - 1) + 1) * readPeriod c := congrArg (fun n => n * readPeriod c) hn'
      _ = _ := by simp [Nat.add_mul, readPeriod, Nat.add_assoc]
  rw [he]
  change readStep (familyReadConfig c) false
    (autonomousReadState c ((readWordCount c - 1) * readPeriod c + c.shipDelay)) = _
  rw [hs, read_positive_tick_step c hd (readWordCount c - 1) hj]
  congr 1
  omega

private theorem positive_read_stopped (c : Config) (hd : 0 < c.shipDelay) :
    (autonomousReadState c (readWordCount c * readPeriod c + 1)).stopped = true := by
  change (readStep (familyReadConfig c) false
    (autonomousReadState c (readWordCount c * readPeriod c))).stopped = true
  rw [positive_read_end c hd]
  have hz : c.shipDelay ≠ 0 := by omega
  simp [readStep, familyReadConfig, Config.shipCount, hz, readWordCount]

/-- Readout stops after exactly its finite shipping budget, even though the
free-running timer continues. No fairness premise about outputs is used. -/
theorem read_terminated (c : Config) (t : Nat)
    (ht : readWordCount c * readPeriod c ≤ t) :
    readFire (familyReadConfig c) (autonomousReadState c t) = false := by
  by_cases hz : c.shipDelay = 0
  · have hb : readWordCount c ≤ t := by simpa [readPeriod, hz] using ht
    have hs := stopped_persists c (readWordCount c) (zero_delay_stopped c hz)
      (t - readWordCount c)
    have he : readWordCount c + (t - readWordCount c) = t := by omega
    rw [he] at hs
    simp [readFire, hs]
  · have hd : 0 < c.shipDelay := by omega
    by_cases he : t = readWordCount c * readPeriod c
    · rw [he, positive_read_end c hd]
      simp [readFire, readTick, familyReadConfig, show ¬ c.shipDelay ≤ 0 by omega]
    · have hb : readWordCount c * readPeriod c + 1 ≤ t := by omega
      have hs := stopped_persists c (readWordCount c * readPeriod c + 1)
        (positive_read_stopped c hd) (t - (readWordCount c * readPeriod c + 1))
      have he' : (readWordCount c * readPeriod c + 1) +
          (t - (readWordCount c * readPeriod c + 1)) = t := by omega
      rw [he'] at hs
      simp [readFire, hs]

/-- Exact event set for the internal read controller. It begins active, but
ReadArmed masks these requests at valid_out until a sync-qualified start. -/
theorem read_schedule_complete (c : Config) (t : Nat) :
    readFire (familyReadConfig c) (autonomousReadState c t) = true ↔
      ∃ j, j < readWordCount c ∧ t = j * readPeriod c + c.shipDelay := by
  constructor
  · intro hf
    have ht : t < readWordCount c * readPeriod c := by
      by_cases hn : t < readWordCount c * readPeriod c
      · exact hn
      · have hstop := read_terminated c t (by omega)
        rw [hstop] at hf
        cases hf
    have hp := read_period_positive c
    have hj : t / readPeriod c < readWordCount c :=
      (Nat.div_lt_iff_lt_mul hp).2 ht
    have hr : t % readPeriod c ≤ c.shipDelay := by
      have hm := Nat.mod_lt t hp
      unfold readPeriod at hm
      change t % (c.shipDelay + 1) ≤ c.shipDelay
      omega
    have he : (t / readPeriod c) * readPeriod c + t % readPeriod c = t := by
      simpa [Nat.mul_comm] using Nat.div_add_mod t (readPeriod c)
    have hs := read_phase c (t / readPeriod c) (t % readPeriod c) hj hr
    rw [he] at hs
    have hf' : decide (c.shipDelay ≤ t % readPeriod c) = true := by
      simpa [hs, readFire, readTick, familyReadConfig] using hf
    have hle : c.shipDelay ≤ t % readPeriod c := of_decide_eq_true hf'
    have hrem : t % readPeriod c = c.shipDelay := by omega
    refine ⟨t / readPeriod c, hj, ?_⟩
    calc
      t = (t / readPeriod c) * readPeriod c + t % readPeriod c := he.symm
      _ = (t / readPeriod c) * readPeriod c + c.shipDelay := by rw [hrem]
  · intro h
    obtain ⟨j, hj, he⟩ := h
    rw [he]
    exact (periodic_read_event c j hj).1

/-- Distinct scheduled event indices cannot share a clock. -/
theorem read_event_time_injective (c : Config) (i j : Nat)
    (hi : i < readWordCount c) (hj : j < readWordCount c)
    (ht : i * readPeriod c + c.shipDelay = j * readPeriod c + c.shipDelay) : i = j := by
  have hai := (periodic_read_event c i hi).2
  have haj := (periodic_read_event c j hj).2
  rw [ht] at hai
  exact hai.symm.trans haj

/-- Event address is the independent event identity, so distinct events
remain distinguishable even when all stored payloads happen to be equal. -/
theorem read_event_identity (c : Config) (i j : Nat)
    (hi : i < readWordCount c) (hj : j < readWordCount c) (hne : i ≠ j) :
    (autonomousReadState c (i * readPeriod c + c.shipDelay)).address ≠
    (autonomousReadState c (j * readPeriod c + c.shipDelay)).address := by
  rw [(periodic_read_event c i hi).2, (periodic_read_event c j hj).2]
  exact hne

/-- A start may overlap arbitrary prior activity. Once it has reset the
state, an input-side interval without further starts reproduces the schedule. -/
theorem read_restart_shift (c : Config) (start : Nat → Bool) (k : Nat)
    (hk : start k = true) (quiet : ∀ n, start (k + 1 + n) = false) (n : Nat) :
    readState (familyReadConfig c) start (k + 1 + n) = autonomousReadState c n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    change readStep (familyReadConfig c) (start k)
      (readState (familyReadConfig c) start k) = ({} : ReadState)
    rw [hk, read_reset_priority]
  | succ n ih =>
    have he : k + 1 + (n + 1) = (k + 1 + n) + 1 := by omega
    rw [he]
    change readStep (familyReadConfig c) (start (k + 1 + n))
      (readState (familyReadConfig c) start (k + 1 + n)) =
      readStep (familyReadConfig c) false (autonomousReadState c n)
    rw [quiet n, ih]

/-- Principal progress/termination theorem: after any isolated restart,
exactly 10*d events occur with period D+1, and there are no other events. -/
theorem isolated_restart_schedule (c : Config) (start : Nat → Bool) (k : Nat)
    (hk : start k = true) (quiet : ∀ n, start (k + 1 + n) = false) (t : Nat) :
    readEnable (familyReadConfig c) start (k + 1 + t) = true ↔
      ∃ j, j < readWordCount c ∧ t = j * readPeriod c + c.shipDelay := by
  unfold readEnable
  rw [read_restart_shift c start k hk quiet t]
  exact read_schedule_complete c t

theorem isolated_restart_event_identity (c : Config) (start : Nat → Bool) (k : Nat)
    (hk : start k = true) (quiet : ∀ n, start (k + 1 + n) = false)
    (j : Nat) (hj : j < readWordCount c) :
    readEnable (familyReadConfig c) start
      (k + 1 + (j * readPeriod c + c.shipDelay)) = true ∧
    (readState (familyReadConfig c) start
      (k + 1 + (j * readPeriod c + c.shipDelay))).address = j := by
  unfold readEnable
  rw [read_restart_shift c start k hk quiet]
  exact periodic_read_event c j hj

/-- A read state depends only on the strict input prefix. In particular, a
start on the observation clock cannot suppress that clock's prior-epoch fire. -/
theorem read_prefix_consistent (c : ReadConfig) (start other : Nat → Bool)
    (t : Nat) (h : ∀ k, k < t → start k = other k) :
    readState c start t = readState c other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [readState]
    rw [h t (by omega), ih (by intro k hk; exact h k (by omega))]

/-- Startup behavior requires no assumption about any current or future
start: only the already consumed prefix must contain no start. -/
theorem finite_startup_state (c : Config) (start : Nat → Bool) (t : Nat)
    (quiet : ∀ k, k < t → start k = false) :
    readState (familyReadConfig c) start t = autonomousReadState c t := by
  exact read_prefix_consistent (familyReadConfig c) start (fun _ => false) t quiet

/-- A finite quiet interval after a start is sufficient. Its right endpoint
is excluded because outputs are observed before the current synchronous edge. -/
theorem finite_restart_shift (c : Config) (start : Nat → Bool) (k : Nat)
    (hk : start k = true) (n : Nat)
    (quiet : ∀ r, r < n → start (k + 1 + r) = false) :
    readState (familyReadConfig c) start (k + 1 + n) = autonomousReadState c n := by
  revert quiet
  induction n with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    change readStep (familyReadConfig c) (start k)
      (readState (familyReadConfig c) start k) = ({} : ReadState)
    rw [hk, read_reset_priority]
  | succ n ih =>
    intro quiet
    have hi := ih (by intro r hr; exact quiet r (by omega))
    have he : k + 1 + (n + 1) = (k + 1 + n) + 1 := by omega
    rw [he]
    change readStep (familyReadConfig c) (start (k + 1 + n))
      (readState (familyReadConfig c) start (k + 1 + n)) =
      readStep (familyReadConfig c) false (autonomousReadState c n)
    rw [quiet n (by omega), hi]

/-- State at any clock after its latest preceding start. There may be
arbitrary earlier starts and arbitrary starts at or after the observation. -/
theorem finite_restart_state (c : Config) (start : Nat → Bool) (k t : Nat)
    (hk : start k = true) (hkt : k < t)
    (quiet : ∀ r, k < r → r < t → start r = false) :
    readState (familyReadConfig c) start t =
      autonomousReadState c (t - (k + 1)) := by
  have he : k + 1 + (t - (k + 1)) = t := by omega
  have hs := finite_restart_shift c start k hk (t - (k + 1))
    (by intro r hr; exact quiet (k + 1 + r) (by omega) (by omega))
  rw [he] at hs
  exact hs

/-- Exact restart schedule using only a finite past interval. A concurrent
start at t leaves this event intact and controls the next epoch instead. -/
theorem finite_restart_schedule (c : Config) (start : Nat → Bool) (k t : Nat)
    (hk : start k = true) (hkt : k < t)
    (quiet : ∀ r, k < r → r < t → start r = false) :
    readEnable (familyReadConfig c) start t = true ↔
      ∃ j, j < readWordCount c ∧ t = k + 1 + (j * readPeriod c + c.shipDelay) := by
  unfold readEnable
  rw [finite_restart_state c start k t hk hkt quiet, read_schedule_complete]
  constructor
  · rintro ⟨j, hj, ht⟩
    exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, ht⟩
    exact ⟨j, hj, by omega⟩

/-- Every event in a sufficiently long finite quiet interval is delivered
at its specified address, including an event coincident with the next start. -/
theorem finite_restart_event_identity (c : Config) (start : Nat → Bool) (k : Nat)
    (hk : start k = true) (j : Nat) (hj : j < readWordCount c)
    (quiet : ∀ r, k < r →
      r < k + 1 + (j * readPeriod c + c.shipDelay) → start r = false) :
    readEnable (familyReadConfig c) start
      (k + 1 + (j * readPeriod c + c.shipDelay)) = true ∧
    (readState (familyReadConfig c) start
      (k + 1 + (j * readPeriod c + c.shipDelay))).address = j := by
  have hs := finite_restart_shift c start k hk (j * readPeriod c + c.shipDelay)
    (by intro r hr; exact quiet (k + 1 + r) (by omega) (by omega))
  unfold readEnable
  rw [hs]
  exact periodic_read_event c j hj

/-- Every finite history is either still in startup or has a latest start.
The partition is independent of the implementation's counters and stop latch. -/
theorem read_epoch_partition (start : Nat → Bool) (t : Nat) :
    (∀ k, k < t → start k = false) ∨
      ∃ k, k < t ∧ start k = true ∧
        ∀ r, k < r → r < t → start r = false := by
  induction t with
  | zero => exact Or.inl (by intro k hk; omega)
  | succ t ih =>
    cases ht : start t
    · cases ih with
      | inl quiet =>
        left
        intro k hk
        by_cases he : k = t
        · simpa [he] using ht
        · exact quiet k (by omega)
      | inr latest =>
        obtain ⟨k, hk, hstart, quiet⟩ := latest
        right
        refine ⟨k, by omega, hstart, ?_⟩
        intro r hkr hr
        by_cases he : r = t
        · simpa [he] using ht
        · exact quiet r hkr (by omega)
    · exact Or.inr ⟨t, by omega, ht, by intro r htr hr; omega⟩

/-- The independent autonomous event set also determines every address;
there is no payload-equality premise that could hide a different event. -/
theorem autonomous_event_iff (c : Config) (t j : Nat) :
    (readFire (familyReadConfig c) (autonomousReadState c t) = true ∧
      (autonomousReadState c t).address = j) ↔
      j < readWordCount c ∧ t = j * readPeriod c + c.shipDelay := by
  constructor
  · rintro ⟨hf, ha⟩
    obtain ⟨i, hi, ht⟩ := (read_schedule_complete c t).1 hf
    have hai := (periodic_read_event c i hi).2
    rw [← ht] at hai
    have hij : i = j := hai.symm.trans ha
    simpa only [hij] using And.intro hi ht
  · rintro ⟨hj, rfl⟩
    exact periodic_read_event c j hj

/-- Complete event/address contract for arbitrary unbounded restart histories.
The independent specification uses only the latest strict-past start (or the
absence of one), the fixed period, and the finite word budget. No assumption
is made about the number of restarts or about current/future input signals. -/
theorem read_history_event_identity (c : Config) (start : Nat → Bool) (t j : Nat) :
    (readEnable (familyReadConfig c) start t = true ∧
      (readState (familyReadConfig c) start t).address = j) ↔
      j < readWordCount c ∧
        (((∀ k, k < t → start k = false) ∧
            t = j * readPeriod c + c.shipDelay) ∨
          ∃ k, k < t ∧ start k = true ∧
            (∀ r, k < r → r < t → start r = false) ∧
            t = k + 1 + (j * readPeriod c + c.shipDelay)) := by
  constructor
  · intro hevent
    unfold readEnable at hevent
    cases read_epoch_partition start t with
    | inl quiet =>
      rw [finite_startup_state c start t quiet] at hevent
      obtain ⟨hj, ht⟩ := (autonomous_event_iff c t j).1 hevent
      exact ⟨hj, Or.inl ⟨quiet, ht⟩⟩
    | inr latest =>
      obtain ⟨k, hkt, hk, quiet⟩ := latest
      rw [finite_restart_state c start k t hk hkt quiet] at hevent
      obtain ⟨hj, ht⟩ := (autonomous_event_iff c (t - (k + 1)) j).1 hevent
      exact ⟨hj, Or.inr ⟨k, hkt, hk, quiet, by omega⟩⟩
  · rintro ⟨hj, hepoch⟩
    unfold readEnable
    cases hepoch with
    | inl startup =>
      obtain ⟨quiet, ht⟩ := startup
      rw [finite_startup_state c start t quiet]
      exact (autonomous_event_iff c t j).2 ⟨hj, ht⟩
    | inr latest =>
      obtain ⟨k, hkt, hk, quiet, ht⟩ := latest
      rw [finite_restart_state c start k t hk hkt quiet]
      exact (autonomous_event_iff c (t - (k + 1)) j).2 ⟨hj, by omega⟩

/-- Complete output-event set under arbitrary restart histories, including
startup, overlapping restarts, and an unbounded sequence of distinct epochs. -/
theorem read_history_schedule (c : Config) (start : Nat → Bool) (t : Nat) :
    readEnable (familyReadConfig c) start t = true ↔
      ∃ j, j < readWordCount c ∧
        (((∀ k, k < t → start k = false) ∧
            t = j * readPeriod c + c.shipDelay) ∨
          ∃ k, k < t ∧ start k = true ∧
            (∀ r, k < r → r < t → start r = false) ∧
            t = k + 1 + (j * readPeriod c + c.shipDelay)) := by
  constructor
  · intro hf
    exact ⟨(readState (familyReadConfig c) start t).address,
      (read_history_event_identity c start t _).1 ⟨hf, rfl⟩⟩
  · rintro ⟨j, hj, hepoch⟩
    exact ((read_history_event_identity c start t j).2 ⟨hj, hepoch⟩).1

end Casper.Blocks.XengDescramble4Ant

namespace Casper.Blocks.XengDescramble4Ant
namespace Simulink
open Casper.Simulink Casper.XengDescrambleGate

def inputs (c : Config) : Ports :=
  join (single (packed c.inputBits)) (join (single flagTy) (single flagTy))

def outputs (c : Config) : Ports := join (single (packed c.readBits)) (single flagTy)

def controls (c : Config) (x : Stream (inputs c)) (t : Nat) : WriteInput :=
  ⟨((x t).data (.inr (.inl ()))).getLsbD 0, (x t).sync,
   ((x t).data (.inr (.inr ()))).getLsbD 0⟩

def starts (c : Config) (x : Stream (inputs c)) (t : Nat) : Bool :=
  startRead (writeState ⟨c.pulseLength, 2 ^ c.pulseBits⟩ (controls c x) t)

/-- The full machine imports this controller. Its instance in `XengContract`
supplies the RAM word and sync latch, with valid checked against the reader. -/
class Machine where
  run : (c : Config) → Stream (inputs c) → Nat → BitVec c.readBits × Bool × Bool
  valid : ∀ c x t, (run c x (t + 2)).2.1 =
    (readEnable (familyReadConfig c) (starts c x) t && armed (starts c x) (fun k => (x k).sync) t)

def frame (c : Config) (y : BitVec c.readBits × Bool × Bool) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.1) (fun _ => BitVec.ofBool y.2.1), y.2.2⟩

def block [Machine] (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (Machine.run c x t)⟩

/-- Exact gated valid-pin schedule for cold startup and arbitrary restarts. -/
theorem spec [Machine] (c : Config) (x : Stream (inputs c)) (t : Nat) :
    (((block c).run x (t + 2)).data (.inr ())).getLsbD 0 = true ↔
      armed (starts c x) (fun k => (x k).sync) t = true ∧
      ∃ j, j < readWordCount c ∧
        (((∀ k, k < t → starts c x k = false) ∧ t = j * readPeriod c + c.shipDelay) ∨
          ∃ k, k < t ∧ starts c x k = true ∧
            (∀ r, k < r → r < t → starts c x r = false) ∧
            t = k + 1 + (j * readPeriod c + c.shipDelay)) := by
  change (BitVec.ofBool (Machine.run c x (t + 2)).2.1).getLsbD 0 = true ↔ _
  rw [Machine.valid, ← read_history_schedule]
  cases readEnable (familyReadConfig c) (starts c x) t <;>
    cases armed (starts c x) (fun k => (x k).sync) t <;> decide

end Simulink
end Casper.Blocks.XengDescramble4Ant
