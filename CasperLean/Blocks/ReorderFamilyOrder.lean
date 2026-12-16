import CasperLean.Blocks.ReorderFamilyConfig

/-!
Static correctness of the source order-two classification.

The source computes the least common multiple of every cycle length. These
proofs recover the corresponding map properties from successful resolution,
rather than assuming the cycle walker or the classifier is correct. In
particular, a source-resolved in-place order-two map is a ranged involution and
has the pre-delay required by the circuit service theorem.
-/

namespace Casper.ReorderFamily

theorem cycleWalk_found_count_le (values : List Int) (start fuel : Nat)
    (current : Int) (count result : Nat)
    (found : cycleWalk values start fuel current count = .found result) : count ≤ result := by
  induction fuel generalizing current count with
  | zero => simp [cycleWalk] at found
  | succ fuel ih =>
    simp only [cycleWalk] at found
    split at found
    · cases found
      exact Nat.le_refl _
    · split at found
      · cases found
      · split at found
        · cases found
        · have next := ih _ _ found
          omega

theorem cycleWalk_found_at_count (values : List Int) (start fuel : Nat)
    (current : Int) (count result : Nat) (bounded : result ≤ count)
    (found : cycleWalk values start fuel current count = .found result) :
    current = Int.ofNat start := by
  cases fuel with
  | zero => simp [cycleWalk] at found
  | succ fuel =>
    simp only [cycleWalk] at found
    split at found
    next same => simpa only [beq_iff_eq] using same
    next different =>
      split at found
      · cases found
      · split at found
        · cases found
        · have next := cycleWalk_found_count_le values start fuel _ (count + 1) result found
          omega

theorem orderFold_found_divisors (values : List Int) (starts : List Nat)
    (accumulated result : Nat)
    (found : orderFold values starts accumulated = .found result) :
    accumulated ∣ result ∧
      ∀ start ∈ starts, ∃ length,
        cycleOrder values start = .found length ∧ length ∣ result := by
  induction starts generalizing accumulated with
  | nil =>
    change OrderResult.found accumulated = .found result at found
    cases found
    exact ⟨Nat.dvd_refl _, by simp⟩
  | cons start rest ih =>
    cases cycle : cycleOrder values start with
    | found length =>
      have remaining : orderFold values rest (Nat.lcm accumulated length) = .found result := by
        simpa [orderFold, cycle] using found
      have tail := ih _ remaining
      constructor
      · exact Nat.dvd_trans (Nat.dvd_lcm_left accumulated length) tail.1
      · intro index member
        rcases List.mem_cons.mp member with first | later
        · subst index
          exact ⟨length, cycle, Nat.dvd_trans (Nat.dvd_lcm_right accumulated length) tail.1⟩
        · exact tail.2 index later
    | indexError index => simp [orderFold, cycle] at found
    | invalid => simp [orderFold, cycle] at found

theorem computeOrder_cycle_divides (values : List Int) (result start : Nat)
    (found : computeOrder values = .found result) (bound : start < values.length) :
    ∃ length, cycleOrder values start = .found length ∧ length ∣ result := by
  unfold computeOrder at found
  split at found
  case isFalse => cases found
  exact (orderFold_found_divisors values (List.range values.length) 1 result found).2
    start (List.mem_range.mpr bound)

/-- A successful source cycle walk forces its first mapped index into range. -/
theorem cycleOrder_first_in_range (values : List Int) (start result : Nat)
    (bound : start < values.length) (found : cycleOrder values start = .found result) :
    0 ≤ values.getD start (-1) ∧ (values.getD start (-1)).toNat < values.length := by
  unfold cycleOrder at found
  simp only [cycleWalk] at found
  split at found
  next same =>
    have equal : values.getD start (-1) = Int.ofNat start := by
      simpa only [beq_iff_eq] using same
    rw [equal]
    simp [bound]
  next different =>
    split at found
    · cases found
    next nonnegative =>
      split at found
      · cases found
      next inside =>
        constructor <;> omega

/-- At most two traversed edges force the raw integer-map involution equation. -/
theorem cycleOrder_at_most_two (values : List Int) (start result : Nat)
    (bounded : result ≤ 2) (found : cycleOrder values start = .found result) :
    values.getD (values.getD start (-1)).toNat (-1) = Int.ofNat start := by
  unfold cycleOrder at found
  simp only [cycleWalk] at found
  split at found
  next same =>
    have equal : values.getD start (-1) = Int.ofNat start := by
      simpa only [beq_iff_eq] using same
    rw [equal]
    exact equal
  next different =>
    split at found
    · cases found
    · split at found
      · cases found
      · exact cycleWalk_found_at_count values start values.length _ 2 result bounded found

theorem computeOrder_two_raw_involution (values : List Int)
    (found : computeOrder values = .found 2) (start : Nat) (bound : start < values.length) :
    0 ≤ values.getD start (-1) ∧
    (values.getD start (-1)).toNat < values.length ∧
    values.getD (values.getD start (-1)).toNat (-1) = Int.ofNat start := by
  rcases computeOrder_cycle_divides values 2 start found bound with ⟨length, cycle, divides⟩
  have short : length ≤ 2 := Nat.le_of_dvd (by decide) divides
  have range := cycleOrder_first_in_range values start length bound cycle
  exact ⟨range.1, range.2, cycleOrder_at_most_two values start length short cycle⟩

theorem modeOf_two_parameters (doubleBuffer : Int) (order : Nat)
    (mode : modeOf doubleBuffer order = .inplaceTwo) : doubleBuffer = 0 ∧ order = 2 := by
  unfold modeOf at mode
  split at mode
  · cases mode
  next notOne =>
    split at mode
    next single =>
      split at mode
      next two =>
        constructor
        · simpa only [beq_iff_eq] using single
        · simpa only [beq_iff_eq] using two
      next notTwo => cases mode
    next double => cases mode

/-- The actual source resolver, rather than a caller assertion, computed order two. -/
theorem resolved_two_computed_order (raw : RawConfig) (config : Resolved)
    (ready : resolve raw = .ready config) (mode : config.mode = .inplaceTwo) :
    computeOrder config.raw.map = .found 2 := by
  obtain ⟨plan, planned, readyPlan⟩ := resolved_plan _ _ ready
  have configEq := (resolvePlan_emission _ _ readyPlan).1
  have chosen := (planRaw_emitted _ _ planned).2.2.2.2.2.2.2
  obtain ⟨order, _, after, origin⟩ := chooseOrder_plan _ _ chosen
  have planEq := (afterOrder_plan _ _ _ after).1
  subst plan
  subst config
  have sourceMode : modeOf (effectiveDoubleBuffer raw) order = .inplaceTwo := mode
  have parameters := modeOf_two_parameters _ _ sourceMode
  rcases origin with forced | computed
  · omega
  · simpa only [resolveEmission, makeRawPlan, parameters.2] using computed.2

theorem order_getD_map_toNat (values : List Int) (index : Nat) :
    (values.map Int.toNat).getD index 0 = (values.getD index (-1)).toNat := by
  induction values generalizing index with
  | nil => cases index <;> rfl
  | cons head rest ih =>
    cases index with
    | zero => rfl
    | succ index => exact ih index

theorem order_mapAt_raw (config : Resolved)
    (words : config.mapWords = config.raw.map.map Int.toNat)
    (index : Nat) (bound : index < frameLength config) :
    mapAt config index = (config.raw.map.getD index (-1)).toNat := by
  rw [mapAt, Nat.mod_eq_of_lt bound, words]
  exact order_getD_map_toNat _ _

theorem resolved_two_map_involution (raw : RawConfig) (config : Resolved)
    (ready : resolve raw = .ready config) (mode : config.mode = .inplaceTwo)
    (index : Nat) (bound : index < frameLength config) :
    mapAt config index < frameLength config ∧ mapAt config (mapAt config index) = index := by
  have wellFormed := (resolve_wellFormed raw config ready).1
  rcases wellFormed with ⟨_, _, _, _, words, _⟩
  have lengthEq : frameLength config = config.raw.map.length := by
    simp [frameLength, words]
  have rawFacts := computeOrder_two_raw_involution config.raw.map
    (resolved_two_computed_order raw config ready mode) index (by simpa [lengthEq] using bound)
  have first := order_mapAt_raw config words index bound
  have mappedBound : mapAt config index < frameLength config := by
    rw [first, lengthEq]
    exact rawFacts.2.1
  refine ⟨mappedBound, ?_⟩
  rw [order_mapAt_raw config words (mapAt config index) mappedBound, first, rawFacts.2.2]
  simp

theorem order_nat_of_integer_stage (latency : Int) (result extra : Nat)
    (nonnegative : 0 ≤ latency)
    (equation : Int.ofNat result = latency + Int.ofNat extra) :
    result = latency.toNat + extra := by
  cases latency with
  | ofNat latency =>
    change Int.ofNat result = Int.ofNat (latency + extra) at equation
    exact Int.ofNat.inj equation
  | negSucc magnitude => omega

theorem resolved_two_pre_delay (raw : RawConfig) (config : Resolved)
    (ready : resolve raw = .ready config) (mode : config.mode = .inplaceTwo) :
    config.preDelay = config.mapLatency + 1 := by
  rcases (resolve_wellFormed raw config ready).1 with
    ⟨_, _, _, _, _, _, sourceMode, _, _, _, _, _, _, _, _,
      preDelay, mapLatency, _, _, nonnegative, _⟩
  have parameters := modeOf_two_parameters (effectiveDoubleBuffer config.raw) config.order
    (sourceMode.symm.trans mode)
  have nonnegativeMap : 0 ≤ config.raw.mapLatency := by
    rcases nonnegative with identity | nonnegativeMap
    · rw [mode] at identity
      cases identity
    · exact nonnegativeMap
  have preDelayEq : Int.ofNat config.preDelay = config.raw.mapLatency + 1 := by
    simpa [makeRawPlan, RawPlan.preDelayExpr, parameters.1, parameters.2] using preDelay
  rw [mapLatency]
  exact order_nat_of_integer_stage config.raw.mapLatency config.preDelay 1
    nonnegativeMap preDelayEq

theorem modeOf_general_parameters (doubleBuffer : Int) (order : Nat)
    (mode : modeOf doubleBuffer order = .inplaceGeneral) :
    doubleBuffer = 0 ∧ order ≠ 1 ∧ order ≠ 2 := by
  unfold modeOf at mode
  split at mode
  · cases mode
  next notOne =>
    split at mode
    next single =>
      split at mode
      · cases mode
      next notTwo =>
        simp only [beq_iff_eq] at notOne single notTwo
        exact ⟨single, notOne, notTwo⟩
    next double => cases mode

theorem resolved_general_pre_delay (raw : RawConfig) (config : Resolved)
    (ready : resolve raw = .ready config) (mode : config.mode = .inplaceGeneral) :
    config.preDelay = config.mapLatency + 2 := by
  rcases (resolve_wellFormed raw config ready).1 with
    ⟨_, _, _, _, _, _, sourceMode, _, _, _, _, _, _, _, _,
      preDelay, mapLatency, _, _, nonnegative, _⟩
  have parameters := modeOf_general_parameters (effectiveDoubleBuffer config.raw) config.order
    (sourceMode.symm.trans mode)
  have nonnegativeMap : 0 ≤ config.raw.mapLatency := by
    rcases nonnegative with identity | nonnegativeMap
    · rw [mode] at identity
      cases identity
    · exact nonnegativeMap
  have preDelayEq : Int.ofNat config.preDelay = config.raw.mapLatency + 2 := by
    simpa [makeRawPlan, RawPlan.preDelayExpr, parameters.1, parameters.2.2] using preDelay
  rw [mapLatency]
  exact order_nat_of_integer_stage config.raw.mapLatency config.preDelay 2
    nonnegativeMap preDelayEq

end Casper.ReorderFamily
