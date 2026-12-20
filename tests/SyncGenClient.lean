/- Public client for the regenerated sync_gen candidate.
   These are applications of the submitted API and small computations of the
   actual drawing interpreter. -/
import CasperLean.Candidates

open Casper.HW Casper.Blocks.SyncGen

namespace SyncGenPublicClient

-- Unconditional state, values, presence, metadata, and finite shape.
example (c : CoreConfig) (xs : Nat → Inputs) : publicContract c xs :=
  main_complete c xs

example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    cells c xs t = representedCells (specRegs c.rawConstant xs t)
      (previousSync xs t) (previous (specReset c.rawConstant xs) t) :=
  state_complete c xs t

example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    execute c xs t = some (bit (specPulse c.rawConstant xs t)) :=
  execute_complete c xs t

example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    ∃ value, execute c xs t = some value ∧ value.ty = boolTy ∧
      value.bits = (if specPulse c.rawConstant xs t then 1 else 0) ∧
      value.val = (if specPulse c.rawConstant xs t then 1 else 0) :=
  execute_metadata c xs t

example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) (cell : Cell) :
    ∃ value, cells c xs t cell = some value :=
  cells_present c xs t cell

example (c : CoreConfig) (xs : Nat → Inputs) (t f : Nat) :
    comb c (xs t) (cells c xs t) (f + 8) .out = execute c xs t :=
  output_fuel_independence c xs t f

example (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    (run c xs T).size = 1 ∧ ((run c xs T)[0]!).size = T + 1 :=
  run_shape c xs T

example (c : CoreConfig) (xs : Nat → Inputs) (A B : Nat) (h : A ≤ B) :
    (((run c xs B)[0]!).toList).take (A + 1) = ((run c xs A)[0]!).toList :=
  run_prefix c xs A B h

-- Actual event identity, strict order, uniqueness, counts, and causal prefixes.
example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    execute c xs t = some (bit true) ↔
      specReset c.rawConstant xs t = true ∧
      previous (specReset c.rawConstant xs) t = false :=
  event_identity c xs t

example (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    observedEvents c xs T = specifiedEvents c.rawConstant xs T :=
  observed_events_exact c xs T

example (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    (observedEvents c xs T).Nodup :=
  observed_events_nodup c xs T

example (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    (observedEvents c xs T).Pairwise (· < ·) :=
  observed_events_ordered c xs T

example (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    eventCount c xs T = (observedEvents c xs T).length :=
  event_count_length c xs T

example (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    ((((run c xs T)[0]!).toList).filter
      (fun value => decide (value = some (bit true)))).length =
      eventCount c xs (T + 1) :=
  run_event_count c xs T

example (c : CoreConfig) (xs ys : Nat → Inputs) (t : Nat)
    (same : ∀ u ≤ t, xs u = ys u) :
    execute c xs t = execute c ys t :=
  execute_prefix_irrelevance c xs ys t same

example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (reset : specReset c.rawConstant xs t = true) :
    cells c xs (t + 1) .counter = some (countTV 0) :=
  counter_reset_priority c xs t reset

example (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (high : execute c xs t = some (bit true)) :
    execute c xs (t + 1) = some (bit false) :=
  no_adjacent_outputs c xs t high

-- Variable and constant corollaries retain their precise legal-domain premises.
example (c : CoreConfig) (k : Word) (t : Nat) :
    execute c (variableQuiet k) t = some (bit true) ↔
      ∃! n, t = pulsePos k.val n :=
  quiet_variable_unique_event c k t

example (c : CoreConfig) (k : Word) (n m : Nat) :
    execute c (variableQuiet k) (pulsePos k.val n) = some (bit true) ∧
    execute c (variableQuiet k) (pulsePos k.val m) = some (bit true) ∧
    (pulsePos k.val n < pulsePos k.val m ↔ n < m) :=
  quiet_variable_ordered_events c k n m

example (c : CoreConfig) (k : Word) (T : Nat) :
    eventCount c (variableQuiet k) T = T / (k.val + 2) :=
  quiet_variable_count c k T

example (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (t : Nat) :
    execute c constantQuiet t = some (bit true) ↔ ∃! n, t = pulsePos k n :=
  quiet_constant_unique_event c k legal constant t

example (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (T : Nat) :
    eventCount c constantQuiet T = T / (k + 2) :=
  quiet_constant_count c k legal constant T

example (c : CoreConfig) (t : Nat) :
    execute c (variableQuiet maximumWord) t =
      some (bit (decide (t % (modulus + 1) = modulus))) :=
  maximum_variable_schedule c t

-- Arbitrary-history recovery assumes inputs over the full inclusive window.
example (c : CoreConfig) (xs : Nat → Inputs) (k s : Nat)
    (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → t ≤ s + modulus + 2 →
      thresholds c.rawConstant xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ execute c xs t = some (bit true) :=
  execute_bounded_recovery c xs k s positive legal stable quiet

example (c : CoreConfig) (xs : Nat → Inputs) (k s : Nat)
    (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → thresholds c.rawConstant xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → lsb (xs t).sync = false) :
    ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true) :=
  execute_eventually_stable_unbounded c xs k s positive legal stable quiet

example (c : CoreConfig) :
    ∃ xs : Nat → Inputs, ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true) :=
  every_config_productive c

example (c : CoreConfig) (xs : Nat → Inputs)
    (zero : ∀ t, thresholds c.rawConstant xs t = 0)
    (initial : lsb (xs 0).sync = true) (t : Nat) :
    execute c xs t = some (bit (decide (t = 0))) :=
  zero_threshold_initial_manual c xs zero initial t

example (c : CoreConfig) (xs : Nat → Inputs) (k : Word) (s : Nat)
    (positive : 0 < k.val)
    (selected : ∀ t, s ≤ t → t ≤ s + k.val + 3 → lsb (xs t).syncPeriodSel = true)
    (stable : ∀ t, s ≤ t → t ≤ s + k.val + 3 → (xs t).syncPeriodVar = k)
    (quiet : ∀ t, s ≤ t → t ≤ s + k.val + 3 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + k.val + 3 ∧ execute c xs t = some (bit true) :=
  execute_dynamic_variable_recovery c xs k s positive selected stable quiet

example (t : Nat) :
    execute (⟨0⟩ : CoreConfig) simulationInputs t = some (bit (decide (t = 0))) :=
  zero_latch_counterexample t

-- The caller writes the raw threshold in either mode.
example (p : Nat) (lo : 2 ≤ p) (hi : p ≤ 4294967297) (c : CoreConfig)
    (k : Word) (write : k.val = p - 2) (t : Nat) :
    execute c (variableQuiet k) t = some (bit (decide (t % p = p - 1))) ∧
    execute ⟨(p : Int) - 2⟩ constantQuiet t = some (bit (decide (t % p = p - 1))) :=
  ⟨(requested_period p lo hi c k write t).1, (requested_period p lo hi c k write t).2.1⟩

open Frontend

example (x : ℚ) (hx : x ≠ 0) (k : Int) :
    exponent x = k ↔ (2 : ℚ)^k ≤ |x| ∧ |x| < (2 : ℚ)^(k + 1) :=
  exponent_iff x hx k

-- Just below four the spacing is 2⁻⁵¹, half the spacing at four.
example (x : ℚ) (lo : 2 ≤ |x|) (hi : |x| < 4) :
    let u := (2 : ℚ)^(-51 : Int)
    ∃ n : Int, |x / u - n| ≤ 1/2 ∧ (|x / u - n| = 1/2 → n % 2 = 0) ∧
      binary64 x = if |(n : ℚ) * u| < 2^1024 then (n : ℚ) * u else 0 :=
  binary64_rounding x 1 (by norm_num; exact lo) (by norm_num; exact hi)

example : resolveNumeric (resolveArguments (supplied ⟨1, 16, 9, 1, [1], 9/4 - 1/2^49⟩)) =
    .accepted 4 := below_four_accepted

#guard evaluated ⟨1, 16, 9, 1, [1], 9/4 - 1/2^49⟩ 1 = 4 - 7/2^51
#guard resolveNumeric (resolveArguments (supplied ⟨1, 16, 9, 1, [1], 9/4 - 1/2^49⟩)) =
  .accepted 4

example (hash : Frontend.Hash) (ctx : Context) (xs : Pairs) (n : Int) :
    Frontend.initialize hash ctx xs = .cached n ↔
    resolveNumeric (resolveArguments xs) = .accepted n ∧ ctx.emptyCheckFailed = false ∧
    Reusable hash ctx xs n := cached_iff hash ctx xs n

example (hash : Frontend.Hash) (ctx : Context) (xs : Pairs) (t : ℚ)
    (got : scalar (getVar xs "pfb_fir_taps") = some t) (bad : t ≤ 0) :
    Frontend.initialize hash ctx xs = .rejected .invalidTaps :=
  nonpositive_taps hash ctx xs t got bad

example (hash : Frontend.Hash) (c : CoreConfig) (lo : 0 ≤ c.rawConstant)
    (hi : c.rawConstant ≤ 4294967295) :
    installed (Frontend.initialize hash storedContext (supplied (integerParameters c.rawConstant))) =
      some c :=
  every_config_reachable hash c lo hi

example (hash : Frontend.Hash) :
    Frontend.initialize hash storedContext (supplied libraryParameters) =
      .written 8960 ⟨"Unsigned","32","0","8958"⟩ "sim_sync_period=8960 "
        (saveState hash false (key (supplied libraryParameters))) :=
  library_initializer hash

-- Concrete typed snapshots. A constant hash forces collisions.
#guard !sameState (fun _ => 1)
  (saveState (fun _ => 1) false (key [("scale", number 1)])).cache
  (key [("scale", .numeric .single [1,1] [.real 1])])

#guard !sameState (fun _ => 1)
  (saveState (fun _ => 1) false (key [("reorder_vec", .logical [1,2] [true,true])])).cache
  (key [("reorder_vec", .logical [2,1] [true,true])])

#guard resolveNumeric (resolveArguments
  ([("unrelated", .text "scale"), ("scale", number 2)] ++ supplied libraryParameters)) =
  .accepted 17920
#guard resolveNumeric (resolveArguments
  (("pfb_fir_taps", .logical [1,1] [true]) :: supplied libraryParameters)) = .accepted 2240
#guard resolveNumeric (resolveArguments
  (("pfb_fir_taps", .numeric .double [1,1] [.nan]) :: supplied libraryParameters)) =
  .error .invalidTaps
#guard resolveNumeric (resolveArguments
  (("pfb_fir_taps", .numeric .double [1,2] [.real 1, .real 2]) :: supplied libraryParameters)) =
  .error .invalidTaps
#guard resolveNumeric (resolveArguments
  (("reorder_vec", .numeric .double [2,2] [.real 2, .real 3, .real 7, .real 5]) ::
    supplied libraryParameters)) = .accepted 188160
#guard resolveNumeric (resolveArguments (supplied {libraryParameters with scale := 1/3})) =
  .error .invalidSyncPeriod
#guard singleClocks 8 6 10 false = some 8
#guard singleClocks (15/2) 7 8 false = none
#guard singleClocks (15/2) 7 9 true = some 8
#guard ordinary (8 + 1 / (2^50)) = some 8
#guard ordinary (8 + 1 / (2^40)) = none
#guard resolveNumeric (resolveArguments (supplied (integerParameters 4294967295))) =
  .accepted 4294967297

-- Large clocks are theorem applications, not expanded simulations.
example (t : Nat) :
    execute Frontend.libraryConfig constantQuiet t =
      some (bit (decide (t % 8960 = 8959))) :=
  library_quiet_schedule t

example (t : Nat) :
    execute Frontend.libraryConfig simulationInputs t =
      some (bit (decide (t % 8960 = 0))) :=
  library_simulation_schedule t

example (T : Nat) :
    eventCount Frontend.libraryConfig simulationInputs (T + 1) = 1 + T / 8960 :=
  library_simulation_count T

-- Short traces of the drawing interpreter.
#guard ((List.range 6).map fun t =>
  (execute (⟨-7⟩ : CoreConfig) (variableQuiet ⟨1, modulus_gt_one⟩) t).map
    (fun value => value.bits)) =
  [some 0, some 0, some 1, some 0, some 0, some 1]

#guard ((List.range 4).map fun t =>
  (execute (⟨0⟩ : CoreConfig) constantQuiet t).map (fun value => value.bits)) =
  [some 0, some 1, some 0, some 1]

#guard ((List.range 6).map fun t =>
  (execute (⟨0⟩ : CoreConfig) simulationInputs t).map (fun value => value.bits)) =
  [some 1, some 0, some 0, some 0, some 0, some 0]

-- Counter3 is already past 2 at t = 3. The first pulse must be at t = 4.
private def reduced (cut t : Nat) : Inputs :=
  { sync := ⟨0, modulus_pos⟩
    syncPeriodSel := ⟨1, modulus_gt_one⟩
    syncPeriodVar := if t < cut then ⟨100, by decide⟩ else ⟨2, by decide⟩ }

#guard ((List.range 6).map fun t =>
  (execute (⟨0⟩ : CoreConfig) (reduced 3) t).map (fun value => value.bits)) =
  [some 0, some 0, some 0, some 0, some 1, some 0]

-- Use the proved recurrence to check the longer trace without repeatedly
-- expanding the combinational graph for every earlier clock.
example : ((List.range 16).map fun t => execute (⟨0⟩ : CoreConfig) (reduced 10) t) =
    (List.range 16).map (fun t => some (bit (decide (t = 11 ∨ t = 15)))) := by
  simp only [execute_complete]
  decide +kernel

#guard (cells (⟨0⟩ : CoreConfig) (fun _ =>
  { sync := ⟨3, by decide⟩
    syncPeriodSel := ⟨0, modulus_pos⟩
    syncPeriodVar := ⟨0, modulus_pos⟩ }) 1 .manualDelay).map (fun value => value.bits) =
  some 3

#guard (comb (⟨-7⟩ : CoreConfig) (variableQuiet maximumWord 0)
  initialCells evaluationFuel .mux).map (fun value => (value.ty.w, value.val)) =
  some (32, 4294967295)

#guard
  ((comb (⟨-2147483649⟩ : CoreConfig) (constantQuiet 0)
    initialCells evaluationFuel .constant).map (fun value => value.val),
   (comb (⟨2147483648⟩ : CoreConfig) (constantQuiet 0)
    initialCells evaluationFuel .constant).map (fun value => value.val)) =
  (some 0, some 2147483648)

end SyncGenPublicClient
