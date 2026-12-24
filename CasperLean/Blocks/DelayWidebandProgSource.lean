import CasperLean.Blocks.DelayWidebandProgModel
import CasperLean.Blocks.DelayWidebandProgProofs
import CasperLean.Blocks.DelayBramProgStructure
import CasperLean.Blocks.DelayBramProgDpStructure
import Std

/-!
Source classification and the reviewed, named-port drawing at the immutable
source revision below. This module does not execute MATLAB or claim vendor-default values.
The mathematical RAM-width resolver is justified by an independent least-power
interval. The host supplies evaluated, class-valid MATLAB values.
-/
namespace Casper.DelayWidebandProg

def sourceRevision : String := "ff5db9dc8f73e1312635293fdeb1617d12d48d46"
def sourceCatalogEntry : String := "casper_library_delays/delay_wideband_prog"
def sourceReference : String := "refs/heads/m2025a-lean"
def sourceReferenceKind : String := "branch"

/-- Fuel-bounded doubling. With fuel = target and positive initial capacity,
the proof below shows that the fuel cannot truncate a required search. -/
def sourceRamSearch : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, target, capacity =>
      if target ≤ capacity then 0
      else sourceRamSearch fuel target (capacity * 2) + 1

theorem source_power_positive (b : Nat) : 0 < 2 ^ b := by
  induction b with
  | zero => decide
  | succ b ih => simpa [Nat.pow_succ] using Nat.mul_pos ih (by decide : 0 < 2)

theorem source_ram_search_upper (fuel target : Nat) :
    ∀ capacity, 0 < capacity → target ≤ capacity + fuel →
      target ≤ capacity * 2 ^ sourceRamSearch fuel target capacity := by
  induction fuel with
  | zero =>
      intro capacity _ bound
      simpa [sourceRamSearch] using bound
  | succ fuel ih =>
      intro capacity positive bound
      by_cases small : target ≤ capacity
      · simp [sourceRamSearch, small]
      · have nextPositive : 0 < capacity * 2 := Nat.mul_pos positive (by decide)
        have nextBound : target ≤ capacity * 2 + fuel := by omega
        have result := ih (capacity * 2) nextPositive nextBound
        simpa [sourceRamSearch, small, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm] using result

theorem source_ram_search_lower (fuel target : Nat) :
    ∀ capacity, sourceRamSearch fuel target capacity ≠ 0 →
      capacity * 2 ^ (sourceRamSearch fuel target capacity - 1) < target := by
  induction fuel with
  | zero =>
      intro capacity nonzero
      simp [sourceRamSearch] at nonzero
  | succ fuel ih =>
      intro capacity nonzero
      by_cases small : target ≤ capacity
      · simp [sourceRamSearch, small] at nonzero
      · by_cases childZero : sourceRamSearch fuel target (capacity * 2) = 0
        · simp [sourceRamSearch, small, childZero]
          omega
        · have lower := ih (capacity * 2) childZero
          have predecessor : sourceRamSearch fuel target (capacity * 2) =
              (sourceRamSearch fuel target (capacity * 2) - 1) + 1 := by omega
          simp only [sourceRamSearch, ite_eq_right small, Nat.add_sub_cancel]
          rw [predecessor]
          simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm,
            Nat.mul_left_comm] using lower

/-- Natural resolution of ceil(log2(M / 2^b)) on the positive-width branch.
M <= 2^b resolves to zero here and is classified as nonproductive, including
a one-word RAM, which would violate both memory guards. -/
def sourceRamBits (maximum laneBits : Nat) : Nat :=
  sourceRamSearch maximum maximum (2 ^ laneBits)

theorem source_ram_bits_zero_iff (maximum laneBits : Nat) :
    sourceRamBits maximum laneBits = 0 ↔ maximum ≤ 2 ^ laneBits := by
  cases maximum with
  | zero => simp [sourceRamBits, sourceRamSearch]
  | succ maximum =>
      by_cases small : maximum + 1 ≤ 2 ^ laneBits
      · simp [sourceRamBits, sourceRamSearch, small]
      · simp [sourceRamBits, sourceRamSearch, small]

def bankDepth (m n : Nat) : Nat := (m + (2^n - 1)) / 2^n

theorem bank_rounding (m n k : Nat) :
    bankDepth m n ≤ k ↔ m ≤ 2^n * k := by
  have pos := source_power_positive n
  rw [bankDepth, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul, Nat.mul_comm k]
  omega

theorem source_ram_bits_resolution (m n : Nat) :
    bankDepth m n ≤ 2 ^ sourceRamBits m n ∧
    ∀ k, sourceRamBits m n ≤ k ↔ bankDepth m n ≤ 2 ^ k := by
  have upper : m ≤ 2^n * 2^sourceRamBits m n :=
    source_ram_search_upper m m (2^n) (source_power_positive n) (Nat.le_add_left m (2^n))
  refine ⟨(bank_rounding ..).mpr upper, fun k => ?_⟩
  rw [bank_rounding]
  constructor
  · intro le
    exact Nat.le_trans upper (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
  · intro le
    by_cases hk : sourceRamBits m n ≤ k
    · exact hk
    have bound := Nat.mul_le_mul_left (2^n)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ sourceRamBits m n - 1 by omega))
    have lower : 2^n * 2^(sourceRamBits m n - 1) < m :=
      source_ram_search_lower m m (2^n) (by change sourceRamBits m n ≠ 0; omega)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans le bound) lower)

theorem exact_power_width (m n k : Nat) (e : bankDepth m n = 2^k) :
    sourceRamBits m n = k := by
  have h := source_ram_bits_resolution m n
  have upper := (h.2 k).mpr (Nat.le_of_eq e)
  have lower := h.1
  rw [e] at lower
  by_cases hlt : sourceRamBits m n < k
  · exact False.elim (Nat.not_lt_of_ge lower (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt))
  omega

theorem width_fits (m n : Nat) (h : m ≤ 2^53) (hn : n ≤ 52) :
    n + sourceRamBits m n ≤ 53 := by
  have hm : m ≤ 2^n * 2^(53-n) := by
    rw [← Nat.pow_add, show n + (53-n) = 53 by omega]
    exact h
  have := ((source_ram_bits_resolution m n).2 (53-n)).mpr ((bank_rounding ..).mpr hm)
  omega

/-! The sibling's evaluated value algebra is shared at this pin. In particular
textValue is a constructor for UTF-16 chars, so two encodings cannot diverge. -/
open Casper.Blocks.BarrelSwitcher (Value NumericClass Component Scalar textValue cellRow number
  scalar dimensions sameClass isequal isequaln sameValues getVar checkbox Cache HashCell Retry
  cacheMatch fields saved saveState SaveAction Node Wire Search Reuse reuseBlock)

def sourceDefaults : List Value :=
  [textValue "max_delay", number 1024, textValue "n_inputs_bits", number 2,
   textValue "bram_latency", number 2, textValue "bram_type", textValue "Dual Port",
   textValue "async", textValue "off", textValue "block_version", number 4]

def serialized (args : List Value) : List Value :=
  textValue "defaults" :: cellRow sourceDefaults :: args

def maskArguments (m n l kind mode : Value) : List Value :=
  [textValue "max_delay", m, textValue "n_inputs_bits", n, textValue "bram_latency", l,
   textValue "bram_type", kind, textValue "async", mode]

structure SourceRawConfig where
  args : List Value := []
  mask : String := "delay_wideband_prog"
  hash : HashCell := fun _ => 0
  old : Cache := {}
  retry : Value → Retry := fun _ => .blank
  library : Bool := false

def sourceMaskDefaults : SourceRawConfig :=
  {args := maskArguments (number 0) (number 2) (number 2) (textValue "Dual Port") (textValue "off"),
   library := true}

def sourceFallbackDefaults : SourceRawConfig := {}

def parameter (r : SourceRawConfig) (key : String) : Value := getVar key (serialized r.args)

/-- Returned numbers are exact represented integers. A present imaginary
component, even zero, fails the real-storage test in validateattributes. -/
def readNatural : Value → Option Nat
  | .numeric _ [1,1] [⟨.finite x, none⟩] =>
    if x.den = 1 ∧ 0 ≤ x.num then some x.num.toNat else none
  | _ => none

/-- Invalid inputs map above every permitted bound, never to the empty case. -/
def numericField (r : SourceRawConfig) (key : String) : Nat :=
  (readNatural (parameter r key)).getD (2^53+1)

def maxRequest (r : SourceRawConfig) : Nat := numericField r "max_delay"

def textMatches (v : Value) (s : String) : Bool :=
  (sameClass v (textValue s) || sameClass v (.stringScalar [])) && isequal v (textValue s)

def singleMode : Value → Bool
  | .cell [1,1] [v] => textMatches v "Single Port"
  | v => textMatches v "Single Port"

def sourceRuntimeConfig (r : SourceRawConfig) : RuntimeConfig :=
  let n := numericField r "n_inputs_bits"
  ⟨n, sourceRamBits (maxRequest r) n, numericField r "bram_latency",
    singleMode (parameter r "bram_type"), checkbox (parameter r "async")⟩

/-- Includes max_delay itself, even for exact powers of two. -/
theorem advertised_domain (r : SourceRawConfig) (d : Nat) (hd : d ≤ maxRequest r) :
    d ≤ lanes (sourceRuntimeConfig r) * depth (sourceRuntimeConfig r) := by
  let n := (sourceRuntimeConfig r).n
  exact Nat.le_trans hd ((bank_rounding ..).mp (source_ram_bits_resolution (maxRequest r) n).1)

def exactTiming (r : SourceRawConfig) : Value :=
  if maxRequest r = 0 then number 0 else
    let c := sourceRuntimeConfig r
    .numeric .double [1,3] [⟨.finite (bankDepth (maxRequest r) c.n), none⟩,
      ⟨.finite c.bramLatency, none⟩, ⟨.finite c.n, none⟩]

def stateArgs (r : SourceRawConfig) : List Value :=
  serialized r.args ++ [textValue "exact_bram_timing", exactTiming r]

inductive SourceOutcome where
  | maskMismatch | asyncSinglePortRejected | invalidMaximum | invalidLane | invalidLatency
  | singlePortCapacityBoundary | dualPortCapacityBoundary
  | emptyMaskParamError | evaluationError | cached | empty | populated
  deriving DecidableEq

def evaluated (key : Value) : Bool :=
  textMatches key "max_delay" || textMatches key "n_inputs_bits" || textMatches key "bram_latency"

def preflight (retry : Value → Retry) : List Value → Option SourceOutcome
  | key::v::xs =>
    if (dimensions v).contains 0 && evaluated key then
      match retry key with
      | .nonempty => some .emptyMaskParamError
      | .throws => some .evaluationError
      | _ => preflight retry xs
    else preflight retry xs
  | _ => none

def timingMatches (old : Cache) (timing : Value) : Bool :=
  old.parameters.any fun ps =>
    (ps.find? fun p => sameValues p.1 (textValue "exact_bram_timing")).any fun p =>
      isequal p.2 timing

def bramHit (r : SourceRawConfig) : Bool :=
  cacheMatch r.hash r.old (cellRow (stateArgs r)) && timingMatches r.old (exactTiming r)

def validate (r : SourceRawConfig) : Option SourceOutcome :=
  if r.mask ≠ "delay_wideband_prog" then some .maskMismatch
  else if checkbox (parameter r "async") && singleMode (parameter r "bram_type") then some .asyncSinglePortRejected
  else if 2^53 < maxRequest r then some .invalidMaximum
  else if maxRequest r = 0 then none
  else if 52 < numericField r "n_inputs_bits" then some .invalidLane
  else if numericField r "bram_latency" = 0 ∨ 2^53 ≤ numericField r "bram_latency" then some .invalidLatency
  else
    let c := sourceRuntimeConfig r
    if c.singlePort then
      if depth c - 1 ≤ c.bramLatency then some .singlePortCapacityBoundary else none
    else if c.ramBits < 1 then some .dualPortCapacityBoundary else none

theorem validate_exact (r : SourceRawConfig) :
    validate r = (
      let c := sourceRuntimeConfig r
      if r.mask ≠ "delay_wideband_prog" then some .maskMismatch
      else if c.async && c.singlePort then some .asyncSinglePortRejected
      else if 2^53 < maxRequest r then some .invalidMaximum
      else if maxRequest r = 0 then none
      else if 52 < c.n then some .invalidLane
      else if c.bramLatency = 0 ∨ 2^53 ≤ c.bramLatency then some .invalidLatency
      else if c.singlePort then
        if depth c - 1 ≤ c.bramLatency then some .singlePortCapacityBoundary else none
      else if c.ramBits < 1 then some .dualPortCapacityBoundary else none) := rfl

def sourceClassify (r : SourceRawConfig) : SourceOutcome :=
  match validate r with
  | some err => err
  | none =>
    match preflight r.retry (stateArgs r) with
    | some err => err
    | none =>
      if bramHit r then .cached else if maxRequest r = 0 then .empty else .populated

/-- Ordered independent alternatives. The SP guard is stated without subtraction,
and the DP guard uses the unrounded frame length. -/
def SourceOutcomeMeaning (r : SourceRawConfig) (o : SourceOutcome) : Prop :=
  let c := sourceRuntimeConfig r
  if r.mask ≠ "delay_wideband_prog" then o = .maskMismatch
  else if c.async = true ∧ c.singlePort = true then o = .asyncSinglePortRejected
  else if 2^53 < maxRequest r then o = .invalidMaximum
  else if maxRequest r ≠ 0 ∧ 52 < c.n then o = .invalidLane
  else if maxRequest r ≠ 0 ∧ (c.bramLatency = 0 ∨ 2^53 ≤ c.bramLatency) then o = .invalidLatency
  else if maxRequest r ≠ 0 ∧ c.singlePort = true ∧ depth c ≤ c.bramLatency + 1
    then o = .singlePortCapacityBoundary
  else if maxRequest r ≠ 0 ∧ c.singlePort = false ∧ maxRequest r ≤ lanes c
    then o = .dualPortCapacityBoundary
  else if preflight r.retry (stateArgs r) = some .emptyMaskParamError then o = .emptyMaskParamError
  else if preflight r.retry (stateArgs r) = some .evaluationError then o = .evaluationError
  else if bramHit r then o = .cached
  else if maxRequest r = 0 then o = .empty else o = .populated

theorem preflight_cases (f : Value → Retry) (args : List Value) :
    preflight f args = none ∨ preflight f args = some .emptyMaskParamError ∨
    preflight f args = some .evaluationError := by
  induction args using preflight.induct f <;> simp_all only [preflight, ↓reduceIte] <;> simp_all

theorem ordered_cases (r : SourceRawConfig) (o : SourceOutcome) :
    sourceClassify r = o ↔ SourceOutcomeMeaning r o := by
  let c := sourceRuntimeConfig r
  have dp : maxRequest r ≤ lanes c ↔ c.ramBits < 1 := by
    change maxRequest r ≤ 2^c.n ↔ sourceRamBits (maxRequest r) c.n < 1
    rw [← source_ram_bits_zero_iff]
    omega
  have sp : depth c ≤ c.bramLatency + 1 ↔ depth c - 1 ≤ c.bramLatency := by omega
  have tailEq : (match preflight r.retry (stateArgs r) with
        | some e => e
        | none => if bramHit r then .cached else if maxRequest r = 0 then .empty else .populated) = o ↔
      (if preflight r.retry (stateArgs r) = some .emptyMaskParamError then o = .emptyMaskParamError
       else if preflight r.retry (stateArgs r) = some .evaluationError then o = .evaluationError
       else if bramHit r then o = .cached else if maxRequest r = 0 then o = .empty else o = .populated) := by
    rcases preflight_cases r.retry (stateArgs r) with h|h|h <;>
      simp [h] <;> (repeat' split) <;> exact eq_comm
  unfold sourceClassify SourceOutcomeMeaning
  rw [validate_exact]
  dsimp only
  dsimp only [c] at dp sp
  simp only [dp, sp]
  by_cases hm : r.mask ≠ "delay_wideband_prog"
  · simp only [ne_eq] at hm ⊢
    simp only [hm, not_false_eq_true, ↓reduceIte]; exact eq_comm
  by_cases ha : (sourceRuntimeConfig r).async = true ∧ (sourceRuntimeConfig r).singlePort = true
  · simp only [hm, Bool.and_eq_true, ha, ↓reduceIte]; exact eq_comm
  by_cases hx : 2^53 < maxRequest r
  · simp only [hm, Bool.and_eq_true, ha, hx, ↓reduceIte]; exact eq_comm
  by_cases hz : maxRequest r = 0
  · simp only [hm, Bool.and_eq_true, ha, hz, Nat.not_lt_zero, ne_eq, not_true, false_and, ↓reduceIte]
    simpa only [hz, ↓reduceIte] using tailEq
  simp only [hm, Bool.and_eq_true, ha, hx, ne_eq, hz, not_false_eq_true, true_and, ↓reduceIte]
  by_cases hn : 52 < (sourceRuntimeConfig r).n
  · simp only [hn, ↓reduceIte]; exact eq_comm
  by_cases hl : (sourceRuntimeConfig r).bramLatency = 0 ∨ 2^53 ≤ (sourceRuntimeConfig r).bramLatency
  · simp only [hn, hl, ↓reduceIte]; exact eq_comm
  simp only [hn, hl, ↓reduceIte]
  cases he : (sourceRuntimeConfig r).singlePort
  · by_cases h : (sourceRuntimeConfig r).ramBits < 1 <;>
      simp only [h, Bool.false_eq_true, false_and, true_and, ↓reduceIte] <;>
      first | exact eq_comm | simpa only [hz, ↓reduceIte] using tailEq
  · by_cases h : depth (sourceRuntimeConfig r) - 1 ≤ (sourceRuntimeConfig r).bramLatency <;>
      simp only [h, Bool.true_eq_false, false_and, true_and, ↓reduceIte] <;>
      first | exact eq_comm | simpa only [hz, ↓reduceIte] using tailEq

theorem source_configuration_partition (r : SourceRawConfig) (o : SourceOutcome) :
    (sourceClassify r = o ↔ SourceOutcomeMeaning r o) ∧
    (validate r = some o → sourceClassify r = o) := by
  refine ⟨ordered_cases r o, fun e => ?_⟩
  simp [sourceClassify, e]

theorem source_productive_classification (r : SourceRawConfig) :
    sourceClassify r = .populated ↔ validate r = none ∧
      preflight r.retry (stateArgs r) = none ∧ bramHit r = false ∧ 0 < maxRequest r := by
  have bad : validate r ≠ some .populated := by
    unfold validate
    dsimp only
    (repeat' split) <;> decide
  cases h : validate r with
  | some e =>
    have : e ≠ .populated := by intro eq; exact bad (eq ▸ h)
    simp [sourceClassify, h, this]
  | none =>
    rcases preflight_cases r.retry (stateArgs r) with h'|h'|h' <;>
      simp [sourceClassify, h, h'] <;> cases bramHit r <;> simp <;> omega

theorem source_productive_runtime_legal (r : SourceRawConfig)
    (populated : sourceClassify r = .populated) :
    SourceLegal (sourceRuntimeConfig r) := by
  obtain ⟨ok, _, _, pos⟩ := (source_productive_classification r).mp populated
  rw [validate_exact] at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i modes
  rw [Bool.and_eq_true] at modes
  split at ok
  · contradiction
  rename_i hm
  rw [ite_eq_right (Nat.ne_of_gt pos)] at ok
  split at ok
  · contradiction
  rename_i hn
  split at ok
  · contradiction
  rename_i hl
  have bound := width_fits (maxRequest r) (sourceRuntimeConfig r).n (by omega) (by omega)
  refine ⟨by omega, bound, ?_, by omega, by omega, ?_⟩
  · split at ok
    · split at ok
      · contradiction
      rename_i fits
      by_cases h : (sourceRuntimeConfig r).ramBits = 0
      · simp [depth, h] at fits
      omega
    · split at ok
      · contradiction
      omega
  · intro sp
    rw [ite_eq_left sp] at ok
    split at ok
    · contradiction
    refine ⟨?_, by omega⟩
    cases ha : (sourceRuntimeConfig r).async
    · rfl
    · exact False.elim (modes ⟨ha,sp⟩)

theorem positive_slice_width (r : SourceRawConfig) (h : sourceClassify r = .populated) :
    let c := sourceRuntimeConfig r
    0 < c.ramBits ∧ lanes c < maxRequest r ∧
    (c.singlePort = true → c.bramLatency + 2 ≤ depth c) ∧
    (c.singlePort = false → CasperLean.DelayBramProgDp.Source.construction
      ⟨c.ramBits, c.bramLatency, if c.async then "on" else "off"⟩ =
      CasperLean.DelayBramProgDp.Source.nonemptyGraph c.async
        (CasperLean.DelayBramProgDp.Source.hasTrailingStages c.bramLatency)) := by
  let c := sourceRuntimeConfig r
  have legal := source_productive_runtime_legal r h
  have w : 0 < c.ramBits := legal.2.2.1
  refine ⟨w, ?_, fun sp => (legal.2.2.2.2.2 sp).2, fun _ => ?_⟩
  · have := mt (source_ram_bits_zero_iff (maxRequest r) c.n).mpr (Nat.ne_of_gt w)
    exact Nat.lt_of_not_ge this
  · have ne : (c.ramBits : Int) ≠ 0 := by omega
    cases mode : c.async
    · exact CasperLean.DelayBramProgDp.Source.synchronous_construction _ _ ne
    · exact CasperLean.DelayBramProgDp.Source.asynchronous_construction _ _ ne

theorem cache_hit_exact (r : SourceRawConfig) :
    bramHit r = true ↔
    (r.old.scalarStruct = true ∧ (∃ v, r.old.version = some v ∧ isequal v (number 3) = true) ∧
      r.old.state = some (r.hash (cellRow (stateArgs r))) ∧
      ∃ s, r.old.snapshot = some s ∧ sameValues s (cellRow (stateArgs r)) = true) ∧
      timingMatches r.old (exactTiming r) = true := by
  rw [bramHit, Bool.and_eq_true, Casper.Blocks.BarrelSwitcher.cache_hit_iff]

theorem collision_rejected (r : SourceRawConfig) (s : Value) (h : r.old.snapshot = some s)
    (different : sameValues s (cellRow (stateArgs r)) = false) : bramHit r = false := by
  rw [bramHit, Casper.Blocks.BarrelSwitcher.collision_miss _ _ _ _ h different]
  rfl

theorem source_cached_iff (r : SourceRawConfig) :
    sourceClassify r = .cached ↔ validate r = none ∧
    preflight r.retry (stateArgs r) = none ∧ bramHit r = true := by
  have bad : validate r ≠ some .cached := by
    unfold validate
    dsimp only
    (repeat' split) <;> decide
  cases h : validate r with
  | some e =>
    have : e ≠ .cached := by intro eq; exact bad (eq ▸ h)
    simp [sourceClassify, h, this]
  | none =>
    rcases preflight_cases r.retry (stateArgs r) with h'|h'|h' <;>
      simp [sourceClassify, h, h'] <;> cases bramHit r <;> simp <;> split <;> decide

theorem source_async_single_rejection (r : SourceRawConfig)
    (m : r.mask = "delay_wideband_prog") (a : (sourceRuntimeConfig r).async = true)
    (s : (sourceRuntimeConfig r).singlePort = true) :
    sourceClassify r = .asyncSinglePortRejected := by simp [sourceClassify, validate_exact, m, a, s]

theorem source_empty_classification (r : SourceRawConfig) (h : validate r = none)
    (ok : preflight r.retry (stateArgs r) = none) (miss : bramHit r = false)
    (zero : maxRequest r = 0) : sourceClassify r = .empty := by
  simp [sourceClassify, h, ok, miss, zero]

theorem source_mask_default_empty : sourceClassify sourceMaskDefaults = .empty := by decide +kernel
theorem source_fallback_default_populated :
    sourceClassify sourceFallbackDefaults = .populated := by decide +kernel

theorem source_async_single_precedes_empty :
    sourceClassify {args := maskArguments (number 0) (number 0) (number 0) (textValue "Single Port") (textValue "on")} = .asyncSinglePortRejected := by decide +kernel

theorem source_nonpower_capacity_witness :
    sourceRamBits 17 2 = 3 ∧ 17 < 2 ^ 2 * 2 ^ sourceRamBits 17 2 := by decide

theorem source_negative_maximum_boundary :
    sourceClassify {args := [textValue "max_delay", scalar .double (.finite (-1))]} =
      .invalidMaximum := by decide +kernel

theorem source_negative_lane_boundary :
    sourceClassify {args := [textValue "n_inputs_bits", scalar .int8 (.finite (-1))]} =
      .invalidLane := by decide +kernel

theorem source_negative_latency_boundary :
    sourceClassify {args := [textValue "bram_latency", scalar .single (.finite (-1))]} =
      .invalidLatency := by decide +kernel

theorem source_single_port_capacity_boundary :
    sourceClassify {args := [textValue "max_delay", number 8, textValue "bram_type",
      textValue "Single Port"]} = .singlePortCapacityBoundary := by decide +kernel

theorem source_dp_async_productive_witness :
    sourceClassify {args := [textValue "async", .chars [1,2] [111,110]]} =
      .populated := by decide +kernel

theorem source_sp_productive_witness :
    sourceClassify {args := [textValue "bram_type", textValue "Single Port"]} =
      .populated := by decide +kernel

theorem source_empty_dp_child_boundary :
    sourceClassify {args := [textValue "max_delay", number 4]} =
      .dualPortCapacityBoundary := by decide +kernel

theorem preflight_step (key v : Value) (xs : List Value) (retry : Value → Retry) :
    preflight retry (key::v::xs) =
      if (dimensions v).contains 0 && evaluated key then
        match retry key with
        | .nonempty => some .emptyMaskParamError
        | .throws => some .evaluationError
        | _ => preflight retry xs
      else preflight retry xs := rfl

theorem scalar_validation (v : Value) :
    readNatural v = match v with
      | .numeric _ [1,1] [⟨.finite x,none⟩] =>
        if x.den = 1 ∧ 0 ≤ x.num then some x.num.toNat else none
      | _ => none := rfl

theorem class_and_shape (c k : NumericClass) (d e : List Nat) (xs ys : List Scalar) :
    isequal (.numeric c d xs) (.numeric k e ys) =
      (d == e && xs.isEqv ys (Casper.Blocks.BarrelSwitcher.scalarEq false)) ∧
    isequaln (.numeric c d xs) (.numeric k e ys) =
      (d == e && xs.isEqv ys (Casper.Blocks.BarrelSwitcher.scalarEq true)) ∧
    sameValues (.numeric c d xs) (.numeric k e ys) =
      (c == k && (d == e && xs.isEqv ys (Casper.Blocks.BarrelSwitcher.scalarEq true))) :=
  Casper.Blocks.BarrelSwitcher.numeric_comparison ..

theorem typed_snapshot (d e : List Nat) (a b : Value) (xs ys : List Value) :
    sameValues (.cell d (a::xs)) (.cell e (b::ys)) =
      (d == e && (sameValues a b && Casper.Blocks.BarrelSwitcher.valueEq.compareItems true true xs ys)) :=
  Casper.Blocks.BarrelSwitcher.recursive_snapshot ..

theorem evaluated_examples :
    let z := number 0
    let imag := fun x => Value.numeric .double [1,1] [⟨.finite 0,some x⟩]
    let nil := fun d => Value.numeric .single d []
    sameValues (textValue "𝄞") (.chars [1,2] [55348,56606]) = true ∧
    sameValues (imag (.finite 0)) z = true ∧ isequal (imag .nan) (imag .nan) = false ∧
    isequaln (imag .nan) (imag .nan) = true ∧ isequaln (imag .nan) z = false ∧
    isequaln (imag .negInf) (imag .posInf) = false ∧
    sameValues (nil [0,0]) (nil [0,2]) = false ∧ sameValues (nil [0,2]) (nil [2,0]) = false ∧
    sameValues (nil [3,0,2]) (nil [3,0,2]) = true ∧
    sameValues (cellRow [cellRow [z]]) (cellRow [cellRow [scalar .uint64 (.finite 0)]]) = false ∧
    readNatural (imag (.finite 0)) = none ∧ readNatural (scalar .logical (.finite 1)) = some 1 ∧
    readNatural (scalar .double (.finite (1/2))) = none ∧
    readNatural (.numeric .single [1,2] [⟨.finite 1,none⟩]) = none := by decide +kernel

theorem lookup_defaults (key : String) (xs nested : List Value) (shape : List Nat)
    (mem : Value.cell shape nested ∈ xs)
    (miss : Casper.Blocks.BarrelSwitcher.firstPair key xs = none)
    (found : Casper.Blocks.BarrelSwitcher.firstPair "defaults" xs = some ⟨.cell shape nested,mem⟩) :
    getVar key xs = getVar key nested :=
  Casper.Blocks.BarrelSwitcher.lookup_nested key xs nested shape mem miss found

theorem typed_guard_examples :
    let bad := fun v => sourceClassify {args := [textValue "bram_latency",v]}
    bad (number 0) = .invalidLatency ∧ bad (number (2^53)) = .invalidLatency ∧
    bad (scalar .single .nan) = .invalidLatency ∧
    sourceClassify {args := [textValue "max_delay", number (2^53+1)]} = .invalidMaximum ∧
    sourceClassify {args := [textValue "n_inputs_bits",number 53]} = .invalidLane ∧
    sourceClassify {args := [textValue "n_inputs_bits",number 0]} = .populated ∧
    sourceClassify {args := [textValue "max_delay",number 0,
      textValue "n_inputs_bits",.numeric .double [3,0,2] []], retry := fun _ => .throws} =
        .evaluationError := by decide +kernel

theorem source_identity :
    sourceRevision = "ff5db9dc8f73e1312635293fdeb1617d12d48d46" ∧
    sourceCatalogEntry = "casper_library_delays/delay_wideband_prog" ∧
    sourceReference = "refs/heads/m2025a-lean" ∧ sourceReferenceKind = "branch" := by decide

theorem sourceDefaults_exact :
    sourceDefaults = (
      [textValue "max_delay", number 1024, textValue "n_inputs_bits", number 2,
       textValue "bram_latency", number 2, textValue "bram_type", textValue "Dual Port",
       textValue "async", textValue "off", textValue "block_version", number 4]) := rfl

theorem serialized_exact (args : List Value) :
    serialized args = (
      textValue "defaults" :: cellRow sourceDefaults :: args) := rfl

theorem maskArguments_exact (m n l kind mode : Value) :
    maskArguments m n l kind mode = (
      [textValue "max_delay", m, textValue "n_inputs_bits", n, textValue "bram_latency", l,
       textValue "bram_type", kind, textValue "async", mode]) := rfl

theorem sourceMaskDefaults_exact :
    sourceMaskDefaults = (
      {args := maskArguments (number 0) (number 2) (number 2) (textValue "Dual Port") (textValue "off"),
       library := true}) := rfl

theorem sourceFallbackDefaults_exact :
    sourceFallbackDefaults = ({}) := rfl

theorem parameter_exact (r : SourceRawConfig) (key : String) :
    parameter r key = (getVar key (serialized r.args)) := rfl

theorem maxRequest_exact (r : SourceRawConfig) :
    maxRequest r = (numericField r "max_delay") := rfl

theorem textMatches_exact (v : Value) (s : String) :
    textMatches v s = (
      (sameClass v (textValue s) || sameClass v (.stringScalar [])) && isequal v (textValue s)) := rfl

theorem sourceRuntimeConfig_exact (r : SourceRawConfig) :
    sourceRuntimeConfig r = (
      let n := numericField r "n_inputs_bits"
      ⟨n, sourceRamBits (maxRequest r) n, numericField r "bram_latency",
        singleMode (parameter r "bram_type"), checkbox (parameter r "async")⟩) := rfl

theorem exactTiming_exact (r : SourceRawConfig) :
    exactTiming r = (
      if maxRequest r = 0 then number 0 else
        let c := sourceRuntimeConfig r
        .numeric .double [1,3] [⟨.finite (bankDepth (maxRequest r) c.n), none⟩,
          ⟨.finite c.bramLatency, none⟩, ⟨.finite c.n, none⟩]) := rfl

theorem stateArgs_exact (r : SourceRawConfig) :
    stateArgs r = (
      serialized r.args ++ [textValue "exact_bram_timing", exactTiming r]) := rfl

theorem evaluated_exact (key : Value) :
    evaluated key = (
      textMatches key "max_delay" || textMatches key "n_inputs_bits" || textMatches key "bram_latency") := rfl

theorem timingMatches_exact (old : Cache) (timing : Value) :
    timingMatches old timing = (
      old.parameters.any fun ps =>
        (ps.find? fun p => sameValues p.1 (textValue "exact_bram_timing")).any fun p =>
          isequal p.2 timing) := rfl

theorem bramHit_exact (r : SourceRawConfig) :
    bramHit r = (
      cacheMatch r.hash r.old (cellRow (stateArgs r)) && timingMatches r.old (exactTiming r)) := rfl

theorem sourceClassify_exact (r : SourceRawConfig) :
    sourceClassify r = (
      match validate r with
      | some err => err
      | none =>
        match preflight r.retry (stateArgs r) with
        | some err => err
        | none =>
          if bramHit r then .cached else if maxRequest r = 0 then .empty else .populated) := rfl


def sourceInputNames (c : RuntimeConfig) : List String :=
  ["sync", "delay", "ld_delay"] ++
    (List.range (lanes c)).map (fun n => "data_in" ++ toString n) ++
    (if c.async then ["en"] else [])

def sourceOutputNames (c : RuntimeConfig) : List String :=
  ["sync_out"] ++ (List.range (lanes c)).map (fun n => "data_out" ++ toString n) ++
    (if c.async then ["dvalid"] else [])

/-- Empty is a successful zero-port interface. Other nonpopulated outcomes
provide no newly certified interface (including the untouched cached case). -/
def sourceInterface (raw : SourceRawConfig) : Option (List String × List String) :=
  if sourceClassify raw = .empty then some ([], [])
  else if sourceClassify raw = .populated then
    some (sourceInputNames (sourceRuntimeConfig raw), sourceOutputNames (sourceRuntimeConfig raw))
  else none

theorem source_empty_interface (raw : SourceRawConfig) (empty : sourceClassify raw = .empty) :
    sourceInterface raw = some ([], []) := by
  simp [sourceInterface, empty]

theorem source_populated_interface (raw : SourceRawConfig)
    (populated : sourceClassify raw = .populated) :
    sourceInterface raw =
      some (sourceInputNames (sourceRuntimeConfig raw), sourceOutputNames (sourceRuntimeConfig raw)) := by
  simp [sourceInterface, populated]

theorem source_unavailable_interface (raw : SourceRawConfig)
    (nonempty : sourceClassify raw ≠ .empty) (nonpopulated : sourceClassify raw ≠ .populated) :
    sourceInterface raw = none := by
  simp [sourceInterface, nonempty, nonpopulated]

def sourceInputNumber (lane : Nat) : Nat := lane + 4
def sourceOutputNumber (lane : Nat) : Nat := lane + 2
def sourceEnableNumber (c : RuntimeConfig) : Nat := lanes c + 4
def sourceValidNumber (c : RuntimeConfig) : Nat := lanes c + 2
def sourceBarrelInputNumber (c : RuntimeConfig) (lane : Nat) : Nat := lanes c - lane + 2
def sourceBarrelOutputNumber (c : RuntimeConfig) (lane : Nat) : Nat := lanes c - lane + 1
def sourceReverse (c : RuntimeConfig) (lane : Nat) : Nat := lanes c - 1 - lane

theorem source_reverse_involution (c : RuntimeConfig) (lane : Nat) (valid : lane < lanes c) :
    sourceReverse c (sourceReverse c lane) = lane := by
  simp only [sourceReverse]
  omega

theorem source_lane_wiring (c : RuntimeConfig) (lane : Nat) (valid : lane < lanes c) :
    sourceInputNumber lane = lane + 4 ∧
    sourceOutputNumber lane = lane + 2 ∧
    sourceBarrelInputNumber c lane = sourceReverse c lane + 3 ∧
    sourceBarrelOutputNumber c lane = sourceReverse c lane + 2 ∧
    sourceReverse c lane < lanes c ∧
    sourceInputNumber lane < sourceEnableNumber c ∧ sourceOutputNumber lane < sourceValidNumber c := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, Nat.add_lt_add_right valid _, Nat.add_lt_add_right valid _⟩
  · simp only [sourceBarrelInputNumber, sourceReverse]
    omega
  · simp only [sourceBarrelOutputNumber, sourceReverse]
    omega
  · simp only [sourceReverse]
    omega

theorem source_public_interface (c : RuntimeConfig) :
    (sourceInputNames c).length = 3 + lanes c + (if c.async then 1 else 0) ∧
    (sourceOutputNames c).length = 1 + lanes c + (if c.async then 1 else 0) ∧
    sourceEnableNumber c = lanes c + 4 ∧ sourceValidNumber c = lanes c + 2 ∧
    ∀ j, j < lanes c → sourceInputNumber j < sourceEnableNumber c ∧
      sourceOutputNumber j < sourceValidNumber c := by
  refine ⟨?_, ?_, rfl, rfl, fun j h => (source_lane_wiring c j h).2.2.2.2.2⟩
  · cases mode : c.async <;> simp [sourceInputNames, mode] <;> omega
  · cases mode : c.async <;> simp [sourceOutputNames, mode] <;> omega

structure SourceLanePlan where
  dataInNumber : Nat
  dataOutNumber : Nat
  barrelInNumber : Nat
  barrelOutNumber : Nat
  memoryBits : Nat
  memoryLatency : Nat
  usesSinglePort : Bool
  hasCarry : Bool
  carryThreshold : Nat
  carryLatency : Nat
  addLatency : Nat
  addWidth : Nat
  deriving DecidableEq

def sourceLanePlan (c : RuntimeConfig) (lane : Nat) : SourceLanePlan where
  dataInNumber := sourceInputNumber lane
  dataOutNumber := sourceOutputNumber lane
  barrelInNumber := sourceBarrelInputNumber c lane
  barrelOutNumber := sourceBarrelOutputNumber c lane
  memoryBits := c.ramBits
  memoryLatency := c.bramLatency
  usesSinglePort := c.singlePort
  hasCarry := decide (0 < lane)
  carryThreshold := lanes c - 1 - lane
  carryLatency := 0
  addLatency := 0
  addWidth := c.ramBits

theorem source_lane_children (c : RuntimeConfig) (lane : Nat) :
    (sourceLanePlan c lane).memoryBits = c.ramBits ∧
    (sourceLanePlan c lane).memoryLatency = c.bramLatency ∧
    (sourceLanePlan c lane).usesSinglePort = c.singlePort ∧
    (sourceLanePlan c lane).hasCarry = decide (0 < lane) ∧
    (sourceLanePlan c lane).carryThreshold = lanes c - 1 - lane ∧
    (sourceLanePlan c lane).carryLatency = 0 ∧
    (sourceLanePlan c lane).addLatency = 0 ∧
    (sourceLanePlan c lane).addWidth = c.ramBits := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_sync_and_selector_latencies (c : RuntimeConfig) :
    (c.singlePort = false → selectorLatency c = c.bramLatency + 1 ∧
      syncLatency c = c.bramLatency + 1) ∧
    (c.singlePort = true → selectorLatency c = c.bramLatency + 2 ∧
      syncLatency c = c.bramLatency + 1) := by
  constructor <;> intro mode <;> simp [selectorLatency, syncLatency, mode]

/-! Source-ordered operations. A wire retains both port numbers and whether
the call explicitly requests autorouting. Node parameters omit Position,
which has its own rectangle. The mask checkbox is resolved to on/off. -/
inductive DrawOp where
  | place (node : Node)
  | connect (wire : Wire) (autoroute : Bool)

def modeText (c : RuntimeConfig) : String := if c.async then "on" else "off"

def constantParams (value bits : Nat) : List (String × String) :=
  [("const",Nat.repr value), ("gui_display_data_type","Fixed-point"),
   ("arith_type","Unsigned"), ("n_bits",Nat.repr bits), ("bin_pt","0"),
   ("explicit_period","on"), ("period","1")]

def sliceParams (bits bit0 : Nat) : List (String × String) :=
  [("mode","Lower Bit Location + Width"), ("nbits",Nat.repr bits),
   ("bit0",Nat.repr bit0), ("base0","LSB of Input")]

def inputOps (c : RuntimeConfig) : List DrawOp :=
  [.place ⟨"sync","built-in/Inport",(15,218,45,232),[("Port","1")]⟩,
   .place ⟨"sync_delay","xbsIndex_r4/Delay",(705,211,745,239),
     [("reg_retiming","on"),("latency",Nat.repr (syncLatency c))]⟩,
   .place ⟨"sync_out","built-in/Outport",(975,158,1005,172),[("Port","1")]⟩,
   .connect ⟨"sync",1,"sync_delay",1⟩ false,
   .place ⟨"delay","built-in/Inport",(15,273,45,287),[("Port","2")]⟩,
   .place ⟨"ld_delay","built-in/Inport",(15,303,45,317),[("Port","3")]⟩,
   .place ⟨"delay_reg","xbsIndex_r4/Register",(105,266,160,324),[("en","on")]⟩,
   .connect ⟨"delay",1,"delay_reg",1⟩ true,
   .connect ⟨"ld_delay",1,"delay_reg",2⟩ true,
   .place ⟨"bram_rd_addrs","xbsIndex_r4/Slice",(420,282,450,308),sliceParams c.ramBits c.n⟩]

def clippingOps (c : RuntimeConfig) : List DrawOp :=
  if c.singlePort then
    [.place ⟨"delay_offset","xbsIndex_r4/Constant",(230,333,255,357),
       constantParams (offset c) (c.ramBits + c.n)⟩,
     .place ⟨"delay_adder","xbsIndex_r4/AddSub",(310,266,345,319),
       [("en","off"),("latency","1"),("mode","Addition")]⟩,
     .connect ⟨"delay_offset",1,"delay_adder",2⟩ true,
     .connect ⟨"delay_adder",1,"bram_rd_addrs",1⟩ true,
     .place ⟨"max_delay","xbsIndex_r4/Constant",(115,230,145,250),
       constantParams (cap c) (c.ramBits + c.n)⟩,
     .place ⟨"max_delay_chk","xbsIndex_r4/Relational",(185,234,225,276),
       [("latency","0"),("mode","a<=b")]⟩,
     .connect ⟨"delay_reg",1,"max_delay_chk",1⟩ true,
     .connect ⟨"max_delay",1,"max_delay_chk",2⟩ true,
     .place ⟨"mux_delay","xbsIndex_r4/Mux",(250,245,275,315),[("inputs","2"),("latency","0")]⟩,
     .connect ⟨"mux_delay",1,"delay_adder",1⟩ true,
     .connect ⟨"max_delay_chk",1,"mux_delay",1⟩ true,
     .connect ⟨"max_delay",1,"mux_delay",2⟩ true,
     .connect ⟨"delay_reg",1,"mux_delay",3⟩ true]
  else
    [.place ⟨"max_delay","xbsIndex_r4/Constant",(115,230,145,250),
       constantParams (cap c) (c.ramBits + c.n)⟩,
     .place ⟨"max_delay_chk","xbsIndex_r4/Relational",(185,234,225,276),
       [("latency","0"),("mode","a<=b")]⟩,
     .connect ⟨"delay_reg",1,"max_delay_chk",1⟩ true,
     .connect ⟨"max_delay",1,"max_delay_chk",2⟩ true,
     .place ⟨"mux_delay","xbsIndex_r4/Mux",(250,245,275,315),[("inputs","2"),("latency","0")]⟩,
     .connect ⟨"max_delay_chk",1,"mux_delay",1⟩ true,
     .connect ⟨"max_delay",1,"mux_delay",2⟩ true,
     .connect ⟨"delay_reg",1,"mux_delay",3⟩ true,
     .connect ⟨"mux_delay",1,"bram_rd_addrs",1⟩ true]

def barrelOps (c : RuntimeConfig) : List DrawOp :=
  if c.n > 0 then
    [.place ⟨"barrel_switcher","casper_library_reorder/barrel_switcher",
       (825,127,910,127+62*(2+lanes c)),[("async",modeText c),("n_inputs",Nat.repr c.n)]⟩,
     .connect ⟨"sync_delay",1,"barrel_switcher",2⟩ false,
     .connect ⟨"barrel_switcher",1,"sync_out",1⟩ false,
     .place ⟨"shift_sel","xbsIndex_r4/Slice",(190,153,220,177),sliceParams c.n 0⟩,
     .connect ⟨if c.singlePort then "delay_adder" else "mux_delay",1,"shift_sel",1⟩ c.singlePort,
     .place ⟨"delay_sel","xbsIndex_r4/Delay",(705,152,745,178),
       [("latency",Nat.repr (selectorLatency c)),("reg_retiming","on"),("en",modeText c)]⟩,
     .connect ⟨"shift_sel",1,"delay_sel",1⟩ false,
     .connect ⟨"delay_sel",1,"barrel_switcher",1⟩ false]
  else [.connect ⟨"sync_delay",1,"sync_out",1⟩ false]

def enableOps (c : RuntimeConfig) : List DrawOp :=
  let y := 230 + lanes c * 70
  if c.async then
    [.place ⟨"en_delay0","xbsIndex_r4/Delay",(565,y+21,605,y+49),
       [("reg_retiming","on"),("latency","0")]⟩,
     .place ⟨"en_delay1","xbsIndex_r4/Delay",(705,y+21,745,y+49),
       [("latency",Nat.repr (syncLatency c)),("reg_retiming","on"),("en","on")]⟩,
     .connect ⟨"en_delay0",1,"en_delay1",1⟩ false,
     .connect ⟨"en_delay0",1,"en_delay1",2⟩ false] ++
    (if c.n > 0 then [.connect ⟨"en_delay0",1,"delay_sel",2⟩ false] else []) ++
    [.place ⟨"valid","xbsIndex_r4/Logical",(765,y+15,800,y+55),
       [("logical_function","AND"),("inputs","2"),("latency","0")]⟩,
     .connect ⟨"en_delay1",1,"valid",1⟩ false,
     .connect ⟨"en_delay0",1,"valid",2⟩ false]
  else []

def bankName (c : RuntimeConfig) (j : Nat) : String :=
  (if c.singlePort then "delay_sp" else "delay_dp") ++ Nat.repr j

def bankNode (c : RuntimeConfig) (j : Nat) : Node :=
  let y := 260 + 60*j
  let pos := (705,y+5,745,y+45)
  if c.singlePort then
    ⟨bankName c j,"casper_library_delays/delay_bram_prog",pos,
     [("MaxDelay",Nat.repr c.ramBits),("bram_latency",Nat.repr c.bramLatency)]⟩
  else
    ⟨bankName c j,"casper_library_delays/delay_bram_prog_dp",pos,
     [("ram_bits",Nat.repr c.ramBits),("async",modeText c),("bram_latency",Nat.repr c.bramLatency)]⟩

def carryOps (c : RuntimeConfig) (j : Nat) : List DrawOp :=
  let y := 260 + 60*j
  let k := "Constant" ++ Nat.repr j
  let rel := "Relational" ++ Nat.repr j
  let conv := "Convert" ++ Nat.repr j
  let add := "AddSub" ++ Nat.repr j
  if j > 0 then
    [.place ⟨k,"xbsIndex_r4/Constant",(295,y+41,310,y+59),constantParams (lanes c-1-j) c.n⟩,
     .place ⟨rel,"xbsIndex_r4/Relational",(335,y+35,380,y+55),[("latency","0"),("mode","a>b")]⟩,
     .connect ⟨"shift_sel",1,rel,1⟩ false,
     .connect ⟨k,1,rel,2⟩ false,
     .place ⟨conv,"xbsIndex_r4/Convert",(420,y+35,450,y+55),
       [("arith_type","Unsigned"),("n_bits","1"),("bin_pt","0"),("latency","0")]⟩,
     .connect ⟨rel,1,conv,1⟩ false,
     .place ⟨add,"xbsIndex_r4/AddSub",(515,y+17,550,y+53),
       [("en","off"),("mode","Addition"),("arith_type","Unsigned"),("precision","User Defined"),("n_bits",Nat.repr c.ramBits),
        ("bin_pt","0"),("quantization","Truncate"),("overflow","Wrap"),("latency","0")]⟩,
     .connect ⟨"bram_rd_addrs",1,add,1⟩ false,
     .connect ⟨conv,1,add,2⟩ false,
     .connect ⟨add,1,bankName c j,2⟩ false]
  else [.connect ⟨"bram_rd_addrs",1,bankName c j,2⟩ false]

def laneOps (c : RuntimeConfig) (j : Nat) : List DrawOp :=
  let i := "data_in" ++ Nat.repr j
  let o := "data_out" ++ Nat.repr j
  let y := 260 + 60*j
  let z := 230 + 70*j
  [.place ⟨i,"built-in/Inport",(570,y+8,600,y+22),[("Port",Nat.repr (sourceInputNumber j))]⟩,
   .place ⟨o,"built-in/Outport",(975,z+3,1005,z+17),[("Port",Nat.repr (sourceOutputNumber j))]⟩,
   .place (bankNode c j), .connect ⟨i,1,bankName c j,1⟩ false] ++
  (if c.n > 0 then
    [.connect ⟨bankName c j,1,"barrel_switcher",sourceBarrelInputNumber c j⟩ false,
     .connect ⟨"barrel_switcher",sourceBarrelOutputNumber c j,o,1⟩ false]
   else [.connect ⟨bankName c j,1,o,1⟩ false]) ++
  (if c.async then [.connect ⟨"en_delay0",1,bankName c j,3⟩ false] else []) ++ carryOps c j

def sideOps (c : RuntimeConfig) : List DrawOp :=
  let y := 230 + lanes c * 70
  if c.async then
    [.place ⟨"en","built-in/Inport",(15,y+28,45,y+42),[("Port",Nat.repr (sourceEnableNumber c))]⟩,
     .place ⟨"dvalid","built-in/Outport",(975,y+28,1005,y+42),[("Port",Nat.repr (sourceValidNumber c))]⟩,
     .connect ⟨"en",1,"en_delay0",1⟩ false] ++
    (if c.n > 0 then
      [.connect ⟨"valid",1,"barrel_switcher",lanes c+3⟩ false,
       .connect ⟨"barrel_switcher",lanes c+2,"dvalid",1⟩ false]
     else [.connect ⟨"valid",1,"dvalid",1⟩ false])
  else []

def laneLoop (c : RuntimeConfig) (k : Nat) : List DrawOp :=
  (List.range k).flatMap (laneOps c)

def drawing (c : RuntimeConfig) : List DrawOp :=
  inputOps c ++ clippingOps c ++ barrelOps c ++ enableOps c ++ laneLoop c (lanes c) ++ sideOps c

def generatedNodes (c : RuntimeConfig) : List Node :=
  (drawing c).filterMap fun op => match op with
    | .place v => some v
    | .connect .. => none

def generatedWires (c : RuntimeConfig) : List Wire :=
  (drawing c).filterMap fun op => match op with
    | .place _ => none
    | .connect w _ => some w

inductive Child where
  | sp (name : String) (circuit : Casper.DelayBramProg.Circuit)
  | dp (name : String) (cfg : CasperLean.DelayBramProgDp.Config)
      (request : CasperLean.DelayBramProgDp.Source.RawParameters)
      (graph : CasperLean.DelayBramProgDp.Source.Graph)
  | barrel (cfg : Casper.Blocks.BarrelSwitcher.Config) (nodes : List Node) (wires : List Wire)

def bankChild (c : RuntimeConfig) (j : Nat) : Child :=
  if c.singlePort then .sp (bankName c j) (Casper.DelayBramProg.draw (spConfig c))
  else
    let request : CasperLean.DelayBramProgDp.Source.RawParameters := ⟨c.ramBits,c.bramLatency,modeText c⟩
    .dp (bankName c j) (dpConfig c) request (CasperLean.DelayBramProgDp.Source.construction request)

def childInventory (c : RuntimeConfig) : List Child :=
  (if c.n > 0 then [.barrel (barrelConfig c) (Casper.Blocks.BarrelSwitcher.generatedNodes c.n c.async)
    (Casper.Blocks.BarrelSwitcher.generatedWires c.n c.async)] else []) ++
  (List.range (lanes c)).map (bankChild c)

structure Drawing where
  nodes : List Node
  wires : List Wire
  children : List Child

def generatedGraph (c : RuntimeConfig) : Drawing :=
  ⟨generatedNodes c, generatedWires c, childInventory c⟩

/-! Exact parameter and routing contracts, down to the leaves of the loop. -/
theorem modeText_exact (c : RuntimeConfig) :
    modeText c = (if c.async then "on" else "off") := rfl

theorem constantParams_exact (value bits : Nat) :
    constantParams value bits = (
      [("const",Nat.repr value), ("gui_display_data_type","Fixed-point"),
       ("arith_type","Unsigned"), ("n_bits",Nat.repr bits), ("bin_pt","0"),
       ("explicit_period","on"), ("period","1")]) := rfl

theorem sliceParams_exact (bits bit0 : Nat) :
    sliceParams bits bit0 = (
      [("mode","Lower Bit Location + Width"), ("nbits",Nat.repr bits),
       ("bit0",Nat.repr bit0), ("base0","LSB of Input")]) := rfl

theorem inputOps_exact (c : RuntimeConfig) :
    inputOps c = (
      [.place ⟨"sync","built-in/Inport",(15,218,45,232),[("Port","1")]⟩,
       .place ⟨"sync_delay","xbsIndex_r4/Delay",(705,211,745,239),
         [("reg_retiming","on"),("latency",Nat.repr (syncLatency c))]⟩,
       .place ⟨"sync_out","built-in/Outport",(975,158,1005,172),[("Port","1")]⟩,
       .connect ⟨"sync",1,"sync_delay",1⟩ false,
       .place ⟨"delay","built-in/Inport",(15,273,45,287),[("Port","2")]⟩,
       .place ⟨"ld_delay","built-in/Inport",(15,303,45,317),[("Port","3")]⟩,
       .place ⟨"delay_reg","xbsIndex_r4/Register",(105,266,160,324),[("en","on")]⟩,
       .connect ⟨"delay",1,"delay_reg",1⟩ true,
       .connect ⟨"ld_delay",1,"delay_reg",2⟩ true,
       .place ⟨"bram_rd_addrs","xbsIndex_r4/Slice",(420,282,450,308),sliceParams c.ramBits c.n⟩]) := rfl

theorem clippingOps_exact (c : RuntimeConfig) :
    clippingOps c = (
      if c.singlePort then
        [.place ⟨"delay_offset","xbsIndex_r4/Constant",(230,333,255,357),
           constantParams (offset c) (c.ramBits + c.n)⟩,
         .place ⟨"delay_adder","xbsIndex_r4/AddSub",(310,266,345,319),
           [("en","off"),("latency","1"),("mode","Addition")]⟩,
         .connect ⟨"delay_offset",1,"delay_adder",2⟩ true,
         .connect ⟨"delay_adder",1,"bram_rd_addrs",1⟩ true,
         .place ⟨"max_delay","xbsIndex_r4/Constant",(115,230,145,250),
           constantParams (cap c) (c.ramBits + c.n)⟩,
         .place ⟨"max_delay_chk","xbsIndex_r4/Relational",(185,234,225,276),
           [("latency","0"),("mode","a<=b")]⟩,
         .connect ⟨"delay_reg",1,"max_delay_chk",1⟩ true,
         .connect ⟨"max_delay",1,"max_delay_chk",2⟩ true,
         .place ⟨"mux_delay","xbsIndex_r4/Mux",(250,245,275,315),[("inputs","2"),("latency","0")]⟩,
         .connect ⟨"mux_delay",1,"delay_adder",1⟩ true,
         .connect ⟨"max_delay_chk",1,"mux_delay",1⟩ true,
         .connect ⟨"max_delay",1,"mux_delay",2⟩ true,
         .connect ⟨"delay_reg",1,"mux_delay",3⟩ true]
      else
        [.place ⟨"max_delay","xbsIndex_r4/Constant",(115,230,145,250),
           constantParams (cap c) (c.ramBits + c.n)⟩,
         .place ⟨"max_delay_chk","xbsIndex_r4/Relational",(185,234,225,276),
           [("latency","0"),("mode","a<=b")]⟩,
         .connect ⟨"delay_reg",1,"max_delay_chk",1⟩ true,
         .connect ⟨"max_delay",1,"max_delay_chk",2⟩ true,
         .place ⟨"mux_delay","xbsIndex_r4/Mux",(250,245,275,315),[("inputs","2"),("latency","0")]⟩,
         .connect ⟨"max_delay_chk",1,"mux_delay",1⟩ true,
         .connect ⟨"max_delay",1,"mux_delay",2⟩ true,
         .connect ⟨"delay_reg",1,"mux_delay",3⟩ true,
         .connect ⟨"mux_delay",1,"bram_rd_addrs",1⟩ true]) := rfl

theorem barrelOps_exact (c : RuntimeConfig) :
    barrelOps c = (
      if c.n > 0 then
        [.place ⟨"barrel_switcher","casper_library_reorder/barrel_switcher",
           (825,127,910,127+62*(2+lanes c)),[("async",modeText c),("n_inputs",Nat.repr c.n)]⟩,
         .connect ⟨"sync_delay",1,"barrel_switcher",2⟩ false,
         .connect ⟨"barrel_switcher",1,"sync_out",1⟩ false,
         .place ⟨"shift_sel","xbsIndex_r4/Slice",(190,153,220,177),sliceParams c.n 0⟩,
         .connect ⟨if c.singlePort then "delay_adder" else "mux_delay",1,"shift_sel",1⟩ c.singlePort,
         .place ⟨"delay_sel","xbsIndex_r4/Delay",(705,152,745,178),
           [("latency",Nat.repr (selectorLatency c)),("reg_retiming","on"),("en",modeText c)]⟩,
         .connect ⟨"shift_sel",1,"delay_sel",1⟩ false,
         .connect ⟨"delay_sel",1,"barrel_switcher",1⟩ false]
      else [.connect ⟨"sync_delay",1,"sync_out",1⟩ false]) := rfl

theorem enableOps_exact (c : RuntimeConfig) :
    enableOps c = (
      let y := 230 + lanes c * 70
      if c.async then
        [.place ⟨"en_delay0","xbsIndex_r4/Delay",(565,y+21,605,y+49),
           [("reg_retiming","on"),("latency","0")]⟩,
         .place ⟨"en_delay1","xbsIndex_r4/Delay",(705,y+21,745,y+49),
           [("latency",Nat.repr (syncLatency c)),("reg_retiming","on"),("en","on")]⟩,
         .connect ⟨"en_delay0",1,"en_delay1",1⟩ false,
     .connect ⟨"en_delay0",1,"en_delay1",2⟩ false] ++
    (if c.n > 0 then [.connect ⟨"en_delay0",1,"delay_sel",2⟩ false] else []) ++
    [.place ⟨"valid","xbsIndex_r4/Logical",(765,y+15,800,y+55),
       [("logical_function","AND"),("inputs","2"),("latency","0")]⟩,
     .connect ⟨"en_delay1",1,"valid",1⟩ false,
     .connect ⟨"en_delay0",1,"valid",2⟩ false]
      else []) := rfl

theorem bankName_exact (c : RuntimeConfig) (j : Nat) :
    bankName c j = (
      (if c.singlePort then "delay_sp" else "delay_dp") ++ Nat.repr j) := rfl

theorem bankNode_exact (c : RuntimeConfig) (j : Nat) :
    bankNode c j = (
      let y := 260 + 60*j
      let pos := (705,y+5,745,y+45)
      if c.singlePort then
        ⟨bankName c j,"casper_library_delays/delay_bram_prog",pos,
         [("MaxDelay",Nat.repr c.ramBits),("bram_latency",Nat.repr c.bramLatency)]⟩
      else
        ⟨bankName c j,"casper_library_delays/delay_bram_prog_dp",pos,
         [("ram_bits",Nat.repr c.ramBits),("async",modeText c),("bram_latency",Nat.repr c.bramLatency)]⟩) := rfl

theorem carryOps_exact (c : RuntimeConfig) (j : Nat) :
    carryOps c j = (
      let y := 260 + 60*j
      let k := "Constant" ++ Nat.repr j
      let rel := "Relational" ++ Nat.repr j
      let conv := "Convert" ++ Nat.repr j
      let add := "AddSub" ++ Nat.repr j
      if j > 0 then
        [.place ⟨k,"xbsIndex_r4/Constant",(295,y+41,310,y+59),constantParams (lanes c-1-j) c.n⟩,
         .place ⟨rel,"xbsIndex_r4/Relational",(335,y+35,380,y+55),[("latency","0"),("mode","a>b")]⟩,
         .connect ⟨"shift_sel",1,rel,1⟩ false,
         .connect ⟨k,1,rel,2⟩ false,
         .place ⟨conv,"xbsIndex_r4/Convert",(420,y+35,450,y+55),
           [("arith_type","Unsigned"),("n_bits","1"),("bin_pt","0"),("latency","0")]⟩,
         .connect ⟨rel,1,conv,1⟩ false,
         .place ⟨add,"xbsIndex_r4/AddSub",(515,y+17,550,y+53),
           [("en","off"),("mode","Addition"),("arith_type","Unsigned"),("precision","User Defined"),("n_bits",Nat.repr c.ramBits),
            ("bin_pt","0"),("quantization","Truncate"),("overflow","Wrap"),("latency","0")]⟩,
         .connect ⟨"bram_rd_addrs",1,add,1⟩ false,
         .connect ⟨conv,1,add,2⟩ false,
         .connect ⟨add,1,bankName c j,2⟩ false]
      else [.connect ⟨"bram_rd_addrs",1,bankName c j,2⟩ false]) := rfl

theorem laneOps_exact (c : RuntimeConfig) (j : Nat) :
    laneOps c j = (
      let i := "data_in" ++ Nat.repr j
      let o := "data_out" ++ Nat.repr j
      let y := 260 + 60*j
      let z := 230 + 70*j
      [.place ⟨i,"built-in/Inport",(570,y+8,600,y+22),[("Port",Nat.repr (sourceInputNumber j))]⟩,
       .place ⟨o,"built-in/Outport",(975,z+3,1005,z+17),[("Port",Nat.repr (sourceOutputNumber j))]⟩,
       .place (bankNode c j), .connect ⟨i,1,bankName c j,1⟩ false] ++
      (if c.n > 0 then
        [.connect ⟨bankName c j,1,"barrel_switcher",sourceBarrelInputNumber c j⟩ false,
         .connect ⟨"barrel_switcher",sourceBarrelOutputNumber c j,o,1⟩ false]
       else [.connect ⟨bankName c j,1,o,1⟩ false]) ++
      (if c.async then [.connect ⟨"en_delay0",1,bankName c j,3⟩ false] else []) ++ carryOps c j) := rfl

theorem sideOps_exact (c : RuntimeConfig) :
    sideOps c = (
      let y := 230 + lanes c * 70
      if c.async then
        [.place ⟨"en","built-in/Inport",(15,y+28,45,y+42),[("Port",Nat.repr (sourceEnableNumber c))]⟩,
         .place ⟨"dvalid","built-in/Outport",(975,y+28,1005,y+42),[("Port",Nat.repr (sourceValidNumber c))]⟩,
         .connect ⟨"en",1,"en_delay0",1⟩ false] ++
        (if c.n > 0 then
          [.connect ⟨"valid",1,"barrel_switcher",lanes c+3⟩ false,
           .connect ⟨"barrel_switcher",lanes c+2,"dvalid",1⟩ false]
         else [.connect ⟨"valid",1,"dvalid",1⟩ false])
      else []) := rfl

theorem laneLoop_exact (c : RuntimeConfig) (k : Nat) :
    laneLoop c k = (
      (List.range k).flatMap (laneOps c)) := rfl

theorem drawing_exact (c : RuntimeConfig) :
    drawing c = (
      inputOps c ++ clippingOps c ++ barrelOps c ++ enableOps c ++ laneLoop c (lanes c) ++ sideOps c) := rfl

theorem generatedNodes_exact (c : RuntimeConfig) :
    generatedNodes c = (
      (drawing c).filterMap fun op => match op with
        | .place v => some v
        | .connect .. => none) := rfl

theorem generatedWires_exact (c : RuntimeConfig) :
    generatedWires c = (
      (drawing c).filterMap fun op => match op with
        | .place _ => none
        | .connect w _ => some w) := rfl

theorem bankChild_exact (c : RuntimeConfig) (j : Nat) :
    bankChild c j = (
      if c.singlePort then .sp (bankName c j) (Casper.DelayBramProg.draw (spConfig c))
      else .dp (bankName c j) (dpConfig c) ⟨c.ramBits,c.bramLatency,modeText c⟩
        (CasperLean.DelayBramProgDp.Source.construction ⟨c.ramBits,c.bramLatency,modeText c⟩)) := rfl

theorem childInventory_exact (c : RuntimeConfig) :
    childInventory c = (
      (if c.n > 0 then [.barrel (barrelConfig c) (Casper.Blocks.BarrelSwitcher.generatedNodes c.n c.async)
        (Casper.Blocks.BarrelSwitcher.generatedWires c.n c.async)] else []) ++
      (List.range (lanes c)).map (bankChild c)) := rfl

theorem generatedGraph_exact (c : RuntimeConfig) :
    generatedGraph c = (
      ⟨generatedNodes c, generatedWires c, childInventory c⟩) := rfl

theorem lane_loop_inventory (c : RuntimeConfig) (k : Nat) :
    laneLoop c 0 = [] ∧ laneLoop c (k+1) = laneLoop c k ++ laneOps c k := by
  simp [laneLoop, List.range_succ]

theorem source_barrel_names_injective (i j k m : Nat) :
    Casper.Blocks.BarrelSwitcher.muxIndex i j = "Mux" ++ Nat.repr i ++ "_" ++ Nat.repr j ∧
    (Casper.Blocks.BarrelSwitcher.muxIndex i j = Casper.Blocks.BarrelSwitcher.muxIndex k m ↔
      i = k ∧ j = m) := ⟨rfl, Casper.Blocks.BarrelSwitcher.mux_names_collision_free ..⟩

theorem source_lane_inventory (c : RuntimeConfig) (j : Nat) (hj : j < lanes c) :
    bankNode c j ∈ (generatedGraph c).nodes ∧
    bankChild c j ∈ (generatedGraph c).children ∧
    (⟨"data_in" ++ Nat.repr j,1,bankName c j,1⟩ : Wire) ∈ (generatedGraph c).wires ∧
    (⟨if c.n > 0 then "barrel_switcher" else bankName c j,
      if c.n > 0 then sourceBarrelOutputNumber c j else 1,"data_out" ++ Nat.repr j,1⟩ : Wire)
      ∈ (generatedGraph c).wires := by
  have incl : ∀ op, op ∈ laneOps c j → op ∈ drawing c := by
    intro op mem
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨j, List.mem_range.mpr hj, mem⟩))
  refine ⟨List.mem_filterMap.mpr ⟨.place (bankNode c j), incl _ ?_, rfl⟩,
    List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
    List.mem_filterMap.mpr ⟨.connect _ false, incl _ ?_, rfl⟩,
    List.mem_filterMap.mpr ⟨.connect _ false, incl _ ?_, rfl⟩⟩
  · simp [laneOps]
  · simp [laneOps]
  · by_cases hn : c.n > 0 <;> simp [laneOps, hn]

theorem single_lane_graph (c : RuntimeConfig) (hn : c.n = 0) :
    (generatedGraph c).children = [bankChild c 0] ∧
    bankNode c 0 ∈ (generatedGraph c).nodes ∧
    (⟨bankName c 0,1,"data_out0",1⟩ : Wire) ∈ (generatedGraph c).wires ∧
    (⟨"sync_delay",1,"sync_out",1⟩ : Wire) ∈ (generatedGraph c).wires ∧
    (c.async = true → (⟨"valid",1,"dvalid",1⟩ : Wire) ∈ (generatedGraph c).wires) := by
  have h := source_lane_inventory c 0 (by simp [lanes, hn])
  refine ⟨?_, h.1, ?_, ?_, ?_⟩
  · simp [generatedGraph, childInventory, lanes, hn]
  · have hw := h.2.2.2
    simp only [hn, Nat.lt_irrefl, ↓reduceIte] at hw
    exact hw
  · refine List.mem_filterMap.mpr ⟨.connect _ false, ?_, rfl⟩
    simp [drawing, barrelOps, hn]
  · intro a
    refine List.mem_filterMap.mpr ⟨.connect _ false, ?_, rfl⟩
    simp [drawing, sideOps, a, hn]

theorem barrel_child_present (c : RuntimeConfig) (hn : 0 < c.n) :
    Child.barrel ⟨c.n,c.async,c.n⟩ (Casper.Blocks.BarrelSwitcher.generatedNodes c.n c.async)
      (Casper.Blocks.BarrelSwitcher.generatedWires c.n c.async) ∈ (generatedGraph c).children := by
  simp [generatedGraph, childInventory, hn, barrelConfig]

/-! A parent hit leaves every child untouched. On redraw the host provides
one direct-child search and the old mask state of each retained handle.
An add or replacement starts with the library's empty key. -/
def dpArgs (c : RuntimeConfig) : List Value :=
  [textValue "defaults",cellRow [textValue "drawing_revision",number 3,textValue "ram_bits",number 10,
    textValue "bram_latency",number 2,textValue "async",textValue "off"],
   textValue "ram_bits",number c.ramBits,textValue "bram_latency",number c.bramLatency,
   textValue "async",textValue (modeText c)]

def barrelArgs (c : RuntimeConfig) : List Value :=
  [textValue "n_inputs",number c.n,textValue "async",textValue (modeText c)]

structure Host where
  lines : List Nat
  search : Search
  previous : Nat → Cache
  childMask : Nat → String

inductive ChildAction where
  | primitive | fixedBank | conflict | maskError | retained
  | redraw (expired next : Cache)

/-- Normalized checkbox arguments after child mask evaluation. A matching
key preserves the existing drawing without asserting that it is fresh. -/
def childDecision (r : SourceRawConfig) (c : RuntimeConfig) (node : Node)
    (mask : String) (old : Cache) : ChildAction :=
  if node.template = "casper_library_delays/delay_bram_prog_dp" then
    let key := dpArgs c
    if mask ≠ "delay_bram_prog_dp" then .maskError
    else if cacheMatch r.hash old (cellRow key) then .retained
    else .redraw (Casper.Blocks.BarrelSwitcher.invalidate old) (saved r.hash r.library (cellRow key) key)
  else if node.template = "casper_library_reorder/barrel_switcher" then
    let key := Casper.Blocks.BarrelSwitcher.serialized (barrelArgs c)
    if cacheMatch r.hash old (cellRow key) then .retained
    else if mask ≠ "barrel_switcher" then .maskError
    else .redraw (Casper.Blocks.BarrelSwitcher.invalidate old) (saved r.hash r.library (cellRow key) key)
  else if node.template = "casper_library_delays/delay_bram_prog" then .fixedBank
  else .primitive

def childAction (r : SourceRawConfig) (c : RuntimeConfig) (h : Host) (op : Reuse) : ChildAction :=
  match op with
  | .multiple => .conflict
  | .configure k node => childDecision r c node (h.childMask k) (h.previous k)
  | .replace _ _ node | .add _ node =>
    childDecision r c node (if node.name = "barrel_switcher" then "barrel_switcher"
      else "delay_bram_prog_dp") {}

inductive Event where
  | clearUserData
  | munge (args : List Value)
  | expire (cache : Cache)
  | readLines
  | deleteLine (handle : Nat)
  | request (op : Reuse) (child : ChildAction) (forwardedAsync : Option Value)
  | connect (wire : Wire) (autoroute : Bool)
  | clean
  | save (action : SaveAction) (cache : Cache)

def drawEvent (r : SourceRawConfig) (h : Host) (op : DrawOp) : Event :=
  match op with
  | .place node =>
    let action := reuseBlock h.search node
    .request action (childAction r (sourceRuntimeConfig r) h action)
      (if node.parameters.any (fun p => p.1 == "async") then some (parameter r "async") else none)
  | .connect w route => .connect w route

/-- A list of attempted operations. A host failure stops before the next event.
UserData is cleared before even the munge call. The ordinary save path always
uses the expanded state key, including the timing pair. -/
def redraw (r : SourceRawConfig) (h : Host) (ops : List DrawOp) : List Event :=
  let result := saveState r.hash {} .blank r.library (stateArgs r)
  [.clearUserData, .munge r.args, .expire (Casper.Blocks.BarrelSwitcher.invalidate {}), .readLines] ++
  h.lines.map Event.deleteLine ++ ops.map (drawEvent r h) ++ [.clean, .save result.1 result.2]

def callback (r : SourceRawConfig) (h : Host) : List Event :=
  match sourceClassify r with
  | .empty => redraw r h []
  | .populated => redraw r h (drawing (sourceRuntimeConfig r))
  | _ => []

theorem no_effects (r : SourceRawConfig) (h : Host)
    (stopped : sourceClassify r ≠ .empty) (notDrawn : sourceClassify r ≠ .populated) :
    callback r h = [] := by
  unfold callback
  cases e : sourceClassify r <;> simp_all

theorem save_after_clean (r : SourceRawConfig) (h : Host) (ops : List DrawOp)
    (even : r.args.length % 2 = 0) :
    redraw r h ops =
      [.clearUserData, .munge r.args, .expire {}, .readLines] ++ h.lines.map Event.deleteLine ++
      ops.map (drawEvent r h) ++ [.clean, .save .write
        (saved r.hash r.library (cellRow (stateArgs r)) (stateArgs r))] := by
  have hv : saveState r.hash {} .blank r.library (stateArgs r) =
      (.write, saved r.hash r.library (cellRow (stateArgs r)) (stateArgs r)) := by
    simp [saveState, Casper.Blocks.BarrelSwitcher.saveKey, stateArgs, serialized, textValue,
      Nat.add_mod, even]
  rw [redraw, hv]
  rfl

theorem source_handles (s : Search) (node : Node) :
    (Casper.Blocks.BarrelSwitcher.handles s.fullName node.name s.found).Pairwise (· < ·) ∧
    (∀ k, k ∈ Casper.Blocks.BarrelSwitcher.handles s.fullName node.name s.found ↔
      ∃ f ∈ s.found, (f.isBlock = true ∧ f.name = node.name) ∧
        f.parent = s.fullName ∧ f.handle = k) :=
  Casper.Blocks.BarrelSwitcher.handle_inventory ..

theorem source_empty_redraw (r : SourceRawConfig) (h : Host) (empty : sourceClassify r = .empty) :
    callback r h = redraw r h [] ∧ sourceInterface r = some ([], []) := by
  exact ⟨by simp [callback, empty], source_empty_interface r empty⟩

theorem barrelArgs_exact (c : RuntimeConfig) :
    barrelArgs c = (
      [textValue "n_inputs",number c.n,textValue "async",textValue (modeText c)]) := rfl

theorem childAction_exact (r : SourceRawConfig) (c : RuntimeConfig) (h : Host) (op : Reuse) :
    childAction r c h op = (
      match op with
      | .multiple => .conflict
      | .configure k node => childDecision r c node (h.childMask k) (h.previous k)
      | .replace _ _ node | .add _ node =>
        childDecision r c node (if node.name = "barrel_switcher" then "barrel_switcher"
          else "delay_bram_prog_dp") {}) := rfl

theorem drawEvent_exact (r : SourceRawConfig) (h : Host) (op : DrawOp) :
    drawEvent r h op = (
      match op with
      | .place node =>
        let action := reuseBlock h.search node
        .request action (childAction r (sourceRuntimeConfig r) h action)
          (if node.parameters.any (fun p => p.1 == "async") then some (parameter r "async") else none)
      | .connect w route => .connect w route) := rfl

theorem callback_exact (r : SourceRawConfig) (h : Host) :
    callback r h = (
      match sourceClassify r with
      | .empty => redraw r h []
      | .populated => redraw r h (drawing (sourceRuntimeConfig r))
      | _ => []) := rfl

theorem sourceRamBits_exact (maximum laneBits : Nat) :
    sourceRamBits maximum laneBits = (
      sourceRamSearch maximum maximum (2 ^ laneBits)) := rfl

theorem bankDepth_exact (m n : Nat) :
    bankDepth m n = ((m + (2^n - 1)) / 2^n) := rfl

theorem numericField_exact (r : SourceRawConfig) (key : String) :
    numericField r key = (
      (readNatural (parameter r key)).getD (2^53+1)) := rfl

theorem sourceInputNames_exact (c : RuntimeConfig) :
    sourceInputNames c = (
      ["sync", "delay", "ld_delay"] ++
        (List.range (lanes c)).map (fun n => "data_in" ++ toString n) ++
        (if c.async then ["en"] else [])) := rfl

theorem sourceOutputNames_exact (c : RuntimeConfig) :
    sourceOutputNames c = (
      ["sync_out"] ++ (List.range (lanes c)).map (fun n => "data_out" ++ toString n) ++
        (if c.async then ["dvalid"] else [])) := rfl

theorem sourceInterface_exact (raw : SourceRawConfig) :
    sourceInterface raw = (
      if sourceClassify raw = .empty then some ([], [])
      else if sourceClassify raw = .populated then
        some (sourceInputNames (sourceRuntimeConfig raw), sourceOutputNames (sourceRuntimeConfig raw))
      else none) := rfl

theorem sourceInputNumber_exact (lane : Nat) :
    sourceInputNumber lane = (lane + 4) := rfl

theorem sourceOutputNumber_exact (lane : Nat) :
    sourceOutputNumber lane = (lane + 2) := rfl

theorem sourceEnableNumber_exact (c : RuntimeConfig) :
    sourceEnableNumber c = (lanes c + 4) := rfl

theorem sourceValidNumber_exact (c : RuntimeConfig) :
    sourceValidNumber c = (lanes c + 2) := rfl

theorem sourceBarrelInputNumber_exact (c : RuntimeConfig) (lane : Nat) :
    sourceBarrelInputNumber c lane = (lanes c - lane + 2) := rfl

theorem sourceBarrelOutputNumber_exact (c : RuntimeConfig) (lane : Nat) :
    sourceBarrelOutputNumber c lane = (lanes c - lane + 1) := rfl

theorem sourceReverse_exact (c : RuntimeConfig) (lane : Nat) :
    sourceReverse c lane = (lanes c - 1 - lane) := rfl

theorem dpArgs_exact (c : RuntimeConfig) :
    dpArgs c = (
      [textValue "defaults",cellRow [textValue "drawing_revision",number 3,textValue "ram_bits",number 10,
        textValue "bram_latency",number 2,textValue "async",textValue "off"],
       textValue "ram_bits",number c.ramBits,textValue "bram_latency",number c.bramLatency,
       textValue "async",textValue (modeText c)]) := rfl

theorem childDecision_exact (r : SourceRawConfig) (c : RuntimeConfig) (node : Node)
    (mask : String) (old : Cache) :
    childDecision r c node mask old = (
      if node.template = "casper_library_delays/delay_bram_prog_dp" then
        let key := dpArgs c
        if mask ≠ "delay_bram_prog_dp" then .maskError
        else if cacheMatch r.hash old (cellRow key) then .retained
        else .redraw (Casper.Blocks.BarrelSwitcher.invalidate old) (saved r.hash r.library (cellRow key) key)
      else if node.template = "casper_library_reorder/barrel_switcher" then
        let key := Casper.Blocks.BarrelSwitcher.serialized (barrelArgs c)
        if cacheMatch r.hash old (cellRow key) then .retained
        else if mask ≠ "barrel_switcher" then .maskError
        else .redraw (Casper.Blocks.BarrelSwitcher.invalidate old) (saved r.hash r.library (cellRow key) key)
      else if node.template = "casper_library_delays/delay_bram_prog" then .fixedBank
      else .primitive) := rfl

theorem redraw_exact (r : SourceRawConfig) (h : Host) (ops : List DrawOp) :
    redraw r h ops = (
      let result := saveState r.hash {} .blank r.library (stateArgs r)
      [.clearUserData, .munge r.args, .expire (Casper.Blocks.BarrelSwitcher.invalidate {}), .readLines] ++
      h.lines.map Event.deleteLine ++ ops.map (drawEvent r h) ++ [.clean, .save result.1 result.2]) := rfl

theorem singleMode_exact (v : Value) :
    singleMode v = match v with
      | .cell [1,1] [x] => textMatches x "Single Port"
      | x => textMatches x "Single Port" := rfl

theorem source_legal_exact (c : RuntimeConfig) :
    SourceLegal c ↔ c.n ≤ 52 ∧ c.n+c.ramBits ≤ 53 ∧ 0 < c.ramBits ∧
      0 < c.bramLatency ∧ c.bramLatency < 2^53 ∧
      (c.singlePort = true → c.async = false ∧ c.bramLatency + 1 < 2^c.ramBits) := Iff.rfl

theorem one_frame_rejected (r : SourceRawConfig) (h : r.mask = "delay_wideband_prog")
    (m : 0 < maxRequest r) (bound : maxRequest r ≤ 2^53)
    (n : (sourceRuntimeConfig r).n ≤ 52) (l : 0 < (sourceRuntimeConfig r).bramLatency)
    (lat : (sourceRuntimeConfig r).bramLatency < 2^53)
    (dp : (sourceRuntimeConfig r).singlePort = false)
    (frame : maxRequest r ≤ lanes (sourceRuntimeConfig r)) :
    sourceClassify r = .dualPortCapacityBoundary := by
  rw [ordered_cases]
  simp [SourceOutcomeMeaning, h, dp, Nat.ne_of_gt m, Nat.not_lt.mpr bound,
    Nat.not_lt.mpr n, Nat.ne_of_gt l, Nat.not_le.mpr lat, frame]

theorem timing_fields (r : SourceRawConfig) :
    fields (stateArgs r) = fields (serialized r.args ++
      [textValue "exact_bram_timing", exactTiming r]) ∧
    (saved r.hash false (cellRow (stateArgs r)) (stateArgs r)).snapshot =
      some (cellRow (stateArgs r)) ∧
    (saved r.hash true (cellRow (stateArgs r)) (stateArgs r)).state = none := ⟨rfl,rfl,rfl⟩

/-- The enabled DP initializer is instantiated for *every* selected bank.
Expand the symbolic graph here so that dropping a child parameter or a RAM pin
also breaks the parent's certificate. -/
theorem dp_child_inventory (c : RuntimeConfig) (hc : SourceLegal c)
    (dp : c.singlePort = false) (j : Nat) :
    let split := c.async && CasperLean.DelayBramProgDp.Source.hasTrailingStages c.bramLatency
    bankChild c j = Child.dp ("delay_dp" ++ Nat.repr j) ⟨c.ramBits,c.bramLatency,c.async⟩
      ⟨c.ramBits,c.bramLatency,modeText c⟩
      { nodes :=
          [⟨.din,.inport,[(.port,.integer 1),(.position,.rectangle 235 43 265 57)]⟩,
           ⟨.delay,.inport,[(.port,.integer 2),(.position,.rectangle 115 83 145 97)]⟩] ++
          (if c.async then
             [⟨.en,.inport,[(.port,.integer 3),(.position,.rectangle 15 28 45 42)]⟩] else []) ++
          [⟨.writeAddress,.counter,[(.nBits,.ramBits),(.startCount,.integer 1),(.useBehavioralHDL,.text "on"),
             (.useRpm,.text "on"),(.enable,.async),(.position,.rectangle 75 18 110 52)]⟩,
           ⟨.subtract,.addSub,[(.mode,.text "Subtraction"),(.latency,.integer 1),
             (.precision,.text "User Defined"),(.nBits,.ramBits),(.binPoint,.integer 0),
             (.arithType,.text "Unsigned"),(.overflow,.text "Wrap"),(.enable,.async),
             (.useBehavioralHDL,.text "on"),(.useRpm,.text "on"),(.position,.rectangle 175 52 225 103)]⟩] ++
          (if c.async then [] else [⟨.writeEnable,.constant,[(.guiDataType,.text "Boolean"),(.arithType,.text "Boolean"),
             (.constValue,.integer 1),(.nBits,.integer 1),(.binPoint,.integer 0),(.explicitPeriod,.text "on"),
             (.position,.rectangle 285 56 300 74)]⟩]) ++
          [⟨.readDisable,.constant,[(.guiDataType,.text "Boolean"),(.arithType,.text "Boolean"),
             (.constValue,.integer 0),(.nBits,.integer 1),(.binPoint,.integer 0),
             (.explicitPeriod,.text "on"),(.position,.rectangle 285 102 300 118)]⟩,
           ⟨.ram,.dualPortRam,[(.depth,.twoPowRamBits),(.initVector,.integer 0),
             (.enA,.async),(.enB,.async),(.latency,if split then .integer 1 else .bramLatency),
             (.writeModeA,.text "Read Before Write"),(.writeModeB,.text "Read Before Write"),
             (.optimize,.text "Area"),(.position,.rectangle 315 26 385 119)]⟩,
           ⟨.terminator,.terminator,[(.position,.rectangle 420 40 440 60)]⟩] ++
          (if split then
             [⟨.doutDelay,.delay,[(.latency,.bramLatencyMinusOne),(.enable,.text "on"),
               (.regRetiming,.text "on"),(.position,.rectangle 405 82 440 108)]⟩] else []) ++
          [⟨.dout,.outport,[(.port,.integer 1),
             (.position,if split then .rectangle 465 88 495 102 else .rectangle 415 88 445 102)]⟩]
        wires :=
          (if c.async then [⟨⟨.en,1⟩,⟨.writeAddress,1⟩⟩] else []) ++
          [⟨⟨.delay,1⟩,⟨.subtract,2⟩⟩,⟨⟨.writeAddress,1⟩,⟨.subtract,1⟩⟩] ++
          (if c.async then [⟨⟨.en,1⟩,⟨.subtract,3⟩⟩] else []) ++
          [⟨⟨.din,1⟩,⟨.ram,2⟩⟩,⟨⟨.din,1⟩,⟨.ram,5⟩⟩,
           ⟨⟨.writeAddress,1⟩,⟨.ram,1⟩⟩,⟨⟨.subtract,1⟩,⟨.ram,4⟩⟩,
           ⟨⟨if c.async then .en else .writeEnable,1⟩,⟨.ram,3⟩⟩,⟨⟨.readDisable,1⟩,⟨.ram,6⟩⟩] ++
          (if c.async then [⟨⟨.en,1⟩,⟨.ram,7⟩⟩,⟨⟨.en,1⟩,⟨.ram,8⟩⟩] else []) ++
          [⟨⟨.ram,1⟩,⟨.terminator,1⟩⟩] ++
          (if split then
             [⟨⟨.ram,2⟩,⟨.doutDelay,1⟩⟩,⟨⟨.en,1⟩,⟨.doutDelay,2⟩⟩,⟨⟨.doutDelay,1⟩,⟨.dout,1⟩⟩]
           else [⟨⟨.ram,2⟩,⟨.dout,1⟩⟩]) } := by
  have w := hc.2.2.1
  have ne := Nat.ne_of_gt w
  have eq : CasperLean.DelayBramProgDp.Source.construction ⟨c.ramBits,c.bramLatency,modeText c⟩ =
      CasperLean.DelayBramProgDp.Source.nonemptyGraph c.async
        (CasperLean.DelayBramProgDp.Source.hasTrailingStages c.bramLatency) := by
    cases m : c.async <;> simp [modeText, m, CasperLean.DelayBramProgDp.Source.construction,
      CasperLean.DelayBramProgDp.Source.nonemptyGraph, ne]
  dsimp only
  rw [bankChild_exact, eq, bankName, dp]
  unfold dpConfig
  cases c.async <;> cases CasperLean.DelayBramProgDp.Source.hasTrailingStages c.bramLatency <;> rfl

theorem sp_child_inventory (c : RuntimeConfig) (sp : c.singlePort = true) (j : Nat) :
    bankChild c j = Child.sp ("delay_sp" ++ Nat.repr j)
      ⟨⟨c.ramBits,c.bramLatency⟩,
       [.din,.delay,.addSub,.constant1,.constant2,.counter,.relational,.ram,.dout],
       [⟨.constant1,1,.addSub,2⟩,⟨.addSub,1,.relational,2⟩,⟨.delay,1,.addSub,1⟩,
        ⟨.relational,1,.counter,1⟩,⟨.ram,1,.dout,1⟩,⟨.counter,1,.relational,1⟩,
        ⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩,⟨.constant2,1,.ram,3⟩]⟩ := by
  rw [bankChild, bankName, sp]
  rfl

/-- Constant hashes deliberately force collisions. A typed class-only change
and an independently stale exact timing field each force a redraw. -/
theorem cache_examples :
    let r : SourceRawConfig := {args := [textValue "bram_latency", number 2]}
    let key := stateArgs r
    let old := saved r.hash false (cellRow key) key
    sourceClassify {r with old := old} = .cached ∧
    sourceClassify {r with old := {old with parameters := some [(textValue "exact_bram_timing",number 0)]}} = .populated ∧
    sourceClassify {r with old := old, args := [textValue "bram_latency",scalar .uint8 (.finite 2)]} =
      .populated ∧
    sourceClassify {r with old := old, mask := "wrong"} = .maskMismatch := by decide +kernel

/-- At every collision-free dual-port command `d <= cap c` (`(2^ramBits - 2)*N`),
the serial output index is the input index plus d, apart from the common bank
and barrel pipeline latency, while preserving stock `2^ramBits` BRAM depth. -/
theorem advertised_serial_delay (r : SourceRawConfig) (h : sourceClassify r = .populated)
    (zero : α) (seed : Seed α) (xs : Nat → Input α) (d event j : Nat)
    (hd : d ≤ cap (sourceRuntimeConfig r)) (dp : (sourceRuntimeConfig r).singlePort = false)
    (continuous : Continuous (sourceRuntimeConfig r) xs)
    (hj : j < lanes (sourceRuntimeConfig r))
    (cmd : registerSpec seed.control xs (event + frameDelay (sourceRuntimeConfig r) d j) = d) :
    let c := sourceRuntimeConfig r
    let request := event + frameDelay c d j
    (outputAt c zero seed xs (request + (c.bramLatency + 1) + c.n)).data (destination c d j) =
      some (inputSample xs event j) ∧
    lanes c * request + destination c d j = lanes c * event + j + d := by
  let c := sourceRuntimeConfig r
  let request := event + frameDelay c d j
  have ha : ∀ t, CasperLean.DelayBramProgDp.advances (dpConfig c)
      (dpInputSpec c seed xs j t) = true := continuous
  have count := CasperLean.DelayBramProgDp.advanceCount_every_clock _ _ ha
  have service := CasperLean.DelayBramProgDp.sampleClock_continuous _ _ ha
    (request + (c.bramLatency + 1)) (c.bramLatency + 1)
  have serviced : CasperLean.DelayBramProgDp.sampleClock (dpConfig c) (dpInputSpec c seed xs j)
      (request + (c.bramLatency + 1)) (c.bramLatency + 1) = some request := by
    simp [service]
  have result := dual_coherent_delivery c (source_productive_runtime_legal r h) dp zero seed xs
    event request _ d j hj cmd hd (continuous event) serviced
    (by simp only [count]; rfl)
  simpa only [count] using result

/-- Public entry from raw resolved source classification to the entire
executable family contract. No child refinement or desired output is assumed. -/
theorem source_full_contract (raw : SourceRawConfig) (h : Host)
    (populated : sourceClassify raw = .populated) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) :
    SourceLegal (sourceRuntimeConfig raw) ∧
    callback raw h = redraw raw h (drawing (sourceRuntimeConfig raw)) ∧
    (∀ j, j < lanes (sourceRuntimeConfig raw) →
      bankNode (sourceRuntimeConfig raw) j ∈ (generatedGraph (sourceRuntimeConfig raw)).nodes) ∧
    controlRun (sourceRuntimeConfig raw) seed.control xs t =
      controlSpec (sourceRuntimeConfig raw) seed.control xs t ∧
    (∀ lane, bankOutput (sourceRuntimeConfig raw) zero seed xs t lane =
      bankSpec (sourceRuntimeConfig raw) zero seed xs t lane) ∧
    (outputAt (sourceRuntimeConfig raw) zero seed xs t).sync =
      (contract (sourceRuntimeConfig raw) zero seed xs t).sync ∧
    (outputAt (sourceRuntimeConfig raw) zero seed xs t).valid =
      (contract (sourceRuntimeConfig raw) zero seed xs t).valid ∧
    ∀ lane, lane < lanes (sourceRuntimeConfig raw) →
      (outputAt (sourceRuntimeConfig raw) zero seed xs t).data lane =
        (contract (sourceRuntimeConfig raw) zero seed xs t).data lane :=
  ⟨source_productive_runtime_legal raw populated, by simp [callback, populated],
   fun j hj => (source_lane_inventory _ j hj).1,
   full_contract (sourceRuntimeConfig raw) (source_productive_runtime_legal raw populated)
     zero seed xs t⟩

end Casper.DelayWidebandProg
