/-
Exact rational resolved-parameter adapter for m2025a twiddle_coeff_0.

The initializer does not require n_inputs or individual latency components to
be integers. Every nonzero rational n_inputs selects the same graph. Fractional
latency components are retained when their sum is a nonnegative integer.
Negative or nonintegral aggregate delays are explicit Lean primitive-domain
errors, not claims about MATLAB/vendor diagnostic text or validation order.
-/
import CasperLean.Blocks.TwiddleCoeffZeroProperties

namespace Casper.Blocks.TwiddleCoeffZero
open Casper.HW Casper.HW.Netlist

/-- All finite exact rational scalar values, after raw frontend resolution.
Nonfinite, complex, array and malformed values stay outside this adapter. -/
structure NumericConfig where
  nInputs : ℚ := 1
  addLatency : ℚ := 1
  multLatency : ℚ := 2
  bramLatency : ℚ := 2
  convLatency : ℚ := 2
  async : String := "off"
  deriving DecidableEq, Repr

def NumericConfig.latency (p : NumericConfig) : ℚ :=
  1 + p.multLatency + p.addLatency + p.convLatency

def NumericConfig.delay (p : NumericConfig) : Nat := p.latency.num.toNat

def NumericConfig.asyncOn (p : NumericConfig) : Bool := p.async == "on"

def numericSourceDefaults : NumericConfig := {}
def numericMaskDefaults : NumericConfig := {nInputs := 0}

/-- Exactly the numerical domain of the represented natural-latency Delay child. -/
def NumericConfig.admissible (p : NumericConfig) : Prop :=
  0 ≤ p.latency ∧ p.latency.den = 1

def nonintegerLatencyError : String :=
  "twiddle_coeff_0: noninteger resolved Delay latency"

/-- Empty success precedes the two explicitly modeled primitive-domain errors.
Only the aggregate is checked; individual components and nonzero nInputs may be fractional. -/
def generateNumeric (p : NumericConfig) : Except String (Netlist Node) := do
  if p.nInputs = 0 then return empty
  if p.latency < 0 then throw negativeLatencyError
  if p.latency.den ≠ 1 then throw nonintegerLatencyError
  return (drawing p.delay p.asyncOn).clean

/-- Actual generated-netlist execution, preserving the error/empty distinction. -/
def executeNumeric (p : NumericConfig) (ins : Streams) (T : Nat) : Except String Streams :=
  (generateNumeric p).map fun nl => nl.run ins T

/-- Independent whole-family contract for the rational adapter. The successful
branch is the input-sample specification, not a call to a primitive or runner. -/
def numericContract (p : NumericConfig) (ins : Streams) (T : Nat) : Except String Streams :=
  if p.nInputs = 0 then .ok #[]
  else if p.latency < 0 then .error negativeLatencyError
  else if p.latency.den ≠ 1 then .error nonintegerLatencyError
  else .ok (spec p.delay p.asyncOn ins T)

/-- Exhaustive configuration partition, including fractional and negative nInputs,
negative/fractional aggregate delays, cancellation, all strings and empty priority. -/
theorem numeric_generation_partition (p : NumericConfig) :
    generateNumeric p = if p.nInputs = 0 then .ok empty
      else if p.latency < 0 then .error negativeLatencyError
      else if p.latency.den ≠ 1 then .error nonintegerLatencyError
      else .ok (drawing p.delay p.asyncOn) := by
  unfold generateNumeric
  split_ifs <;> (try rw [drawing_clean]) <;> rfl

/-- The actual Netlist.run equals the independent contract for every represented
rational configuration, horizon and arbitrary optional input history. -/
theorem numeric_complete_contract (p : NumericConfig) (ins : Streams) (T : Nat) :
    executeNumeric p ins T = numericContract p ins T := by
  rw [executeNumeric,numeric_generation_partition]
  unfold numericContract
  split_ifs <;> simp [Except.map,empty_run,drawing_run_spec]

theorem numeric_empty_priority (p : NumericConfig) (hz : p.nInputs = 0)
    (ins : Streams) (T : Nat) :
    generateNumeric p = .ok empty ∧ executeNumeric p ins T = .ok #[] := by
  simp [numeric_generation_partition,numeric_complete_contract,numericContract,hz]

theorem numeric_negative_aggregate (p : NumericConfig) (hn : p.nInputs ≠ 0)
    (hl : p.latency < 0) : generateNumeric p = .error negativeLatencyError := by
  simp [numeric_generation_partition,hn,hl]

theorem numeric_noninteger_aggregate (p : NumericConfig) (hn : p.nInputs ≠ 0)
    (hl : 0 ≤ p.latency) (hi : p.latency.den ≠ 1) :
    generateNumeric p = .error nonintegerLatencyError := by
  simp [numeric_generation_partition,hn,not_lt.mpr hl,hi]

theorem numeric_generated_nonempty (p : NumericConfig) (hn : p.nInputs ≠ 0)
    (h : p.admissible) : generateNumeric p = .ok (drawing p.delay p.asyncOn) := by
  rcases h with ⟨hl,hi⟩
  simp [numeric_generation_partition,hn,not_lt.mpr hl,hi]

/-- The admissible aggregate is represented exactly; there is no truncation,
flooring or rounding of a fractional sum into an accepted natural latency. -/
theorem numeric_delay_exact (p : NumericConfig) (h : p.admissible) :
    (p.delay : ℚ) = 1 + p.multLatency + p.addLatency + p.convLatency ∧
    (p.nInputs ≠ 0 → generateNumeric p = .ok (drawing p.delay p.asyncOn)) := by
  refine ⟨?_, fun hn => numeric_generated_nonempty p hn h⟩
  rcases h with ⟨hl,hi⟩
  have hn : 0 ≤ p.latency.num := Rat.num_nonneg.mpr hl
  have hc : (p.delay : Int) = p.latency.num := by
    simp [NumericConfig.delay,Int.toNat_of_nonneg hn]
  calc
    (p.delay : ℚ) = ((p.delay : Int) : ℚ) := by simp
    _ = (p.latency.num : ℚ) := by rw [hc]
    _ = p.latency := Rat.coe_int_num_of_den_eq_one hi

/-- The aggregate condition is exactly existence of a natural latency, rather
than a restriction on any individual numeric parameter. -/
theorem numeric_admissible_iff (p : NumericConfig) :
    p.admissible ↔ ∃ L : Nat, (L : ℚ) = p.latency := by
  constructor
  · intro h
    exact ⟨p.delay,(numeric_delay_exact p h).1⟩
  · rintro ⟨L,hL⟩
    constructor
    · rw [← hL]
      positivity
    · rw [← hL]
      exact Rat.den_natCast L

/-- Equivalent integer-numerator/denominator classification of the Delay domain. -/
theorem numeric_admissible_num_den (p : NumericConfig) :
    p.admissible ↔ 0 ≤ p.latency.num ∧ p.latency.den = 1 := by
  simp only [NumericConfig.admissible,Rat.num_nonneg]

theorem numeric_async_exact (p : NumericConfig) : p.asyncOn = true ↔ p.async = "on" := by
  simp [NumericConfig.asyncOn]

theorem numeric_source_default_latency : numericSourceDefaults.latency = 6 := by
  norm_num [numericSourceDefaults, NumericConfig.latency]

theorem numeric_mask_default_empty (ins : Streams) (T : Nat) :
    executeNumeric numericMaskDefaults ins T = .ok #[] := by
  exact (numeric_empty_priority numericMaskDefaults rfl ins T).2

theorem numeric_bram_irrelevant (p : NumericConfig) (b : ℚ) :
    generateNumeric {p with bramLatency := b} = generateNumeric p := by rfl

theorem numeric_nonzero_inputs_irrelevant (p : NumericConfig) (n : ℚ)
    (hp : p.nInputs ≠ 0) (hn : n ≠ 0) :
    generateNumeric {p with nInputs := n} = generateNumeric p := by
  simp [numeric_generation_partition,hp,hn,NumericConfig.delay,
    NumericConfig.latency,NumericConfig.asyncOn]
  rfl

/-- All parameter interactions reduce to source emptiness, exact aggregate
latency and the exact async classifier, even for fractional components. -/
theorem numeric_configuration_extensionality (p q : NumericConfig)
    (hz : p.nInputs = 0 ↔ q.nInputs = 0) (hL : p.latency = q.latency)
    (ha : p.asyncOn = q.asyncOn) : generateNumeric p = generateNumeric q := by
  have hd : p.delay = q.delay := congrArg (fun r : ℚ => r.num.toNat) hL
  rw [numeric_generation_partition,numeric_generation_partition,hd,hL,ha]
  by_cases hp : p.nInputs = 0
  · have hq := hz.mp hp
    simp [hp,hq]
  · have hq : q.nInputs ≠ 0 := fun h => hp (hz.mpr h)
    simp [hp,hq]

/-- Construct every natural latency with fractional components, any rational
nonzero input discriminator and any ignored rational BRAM setting. -/
def numericLatencyConfig (n bram : ℚ) (L : Nat) (async : Bool) : NumericConfig :=
  {nInputs := n,addLatency := -1/2,multLatency := (L : ℚ)-1/2,convLatency := 0,
    bramLatency := bram,async := if async then "on" else "off"}

theorem numericLatencyConfig_generate (n bram : ℚ) (L : Nat) (async : Bool) (hn : n ≠ 0) :
    generateNumeric (numericLatencyConfig n bram L async) = .ok (drawing L async) := by
  have hL : (numericLatencyConfig n bram L async).latency = (L : ℚ) := by
    simp only [numericLatencyConfig,NumericConfig.latency]
    ring
  have hd : (numericLatencyConfig n bram L async).delay = L := by
    simp [NumericConfig.delay,hL]
  have ha : (numericLatencyConfig n bram L async).asyncOn = async := by
    cases async <;> rfl
  have hdom : (numericLatencyConfig n bram L async).admissible := by
    constructor
    · rw [hL]
      positivity
    · rw [hL]
      exact Rat.den_natCast L
  rw [numeric_generated_nonempty (numericLatencyConfig n bram L async) hn hdom,hd,ha]

/-- Existing signed-integer configurations embed without changing any behavior. -/
def NumericConfig.ofConfig (p : Config) : NumericConfig where
  nInputs := p.nInputs
  addLatency := p.addLatency
  multLatency := p.multLatency
  bramLatency := p.bramLatency
  convLatency := p.convLatency
  async := p.async

theorem numeric_integer_latency (p : Config) :
    (NumericConfig.ofConfig p).latency = (p.latency : ℚ) := by
  simp [NumericConfig.ofConfig,NumericConfig.latency,Config.latency]

theorem numeric_integer_delay (p : Config) :
    (NumericConfig.ofConfig p).delay = p.delay := by
  simp [NumericConfig.delay,numeric_integer_latency,Config.delay]

theorem numeric_integer_async (p : Config) :
    (NumericConfig.ofConfig p).asyncOn = p.asyncOn := by rfl

/-- The rational generator is a conservative extension of the whole signed
integer generator, including negative rejection and successful emptiness. -/
theorem numeric_integer_generation (p : Config) :
    generateNumeric (NumericConfig.ofConfig p) = generate p := by
  simp only [numeric_generation_partition,generation_partition,numeric_integer_latency,
    Rat.den_intCast,numeric_integer_delay,numeric_integer_async]
  simp [NumericConfig.ofConfig]

theorem numeric_integer_execution (p : Config) (ins : Streams) (T : Nat) :
    executeNumeric (NumericConfig.ofConfig p) ins T = execute p ins T := by
  simp [executeNumeric,numeric_integer_generation,execute]

theorem numeric_integer_contract (p : Config) (ins : Streams) (T : Nat) :
    numericContract (NumericConfig.ofConfig p) ins T = contract p ins T := by
  rw [← numeric_complete_contract,numeric_integer_execution,complete_contract]

/-- Every nonempty admissible rational configuration has nonzero useful
operation at every source clock, with no assumed output or child correctness. -/
theorem numeric_productive_witness (p : NumericConfig) (hn : p.nInputs ≠ 0)
    (h : p.admissible) (s : Nat) :
    ∃ ins outs : Streams, executeNumeric p ins (s+p.delay) = .ok outs ∧
      sample outs 0 (s+p.delay) = some one := by
  let ins := physicalInputs p.asyncOn (s+p.delay) (fun _ _ => one)
  refine ⟨ins,(drawing p.delay p.asyncOn).run ins (s+p.delay),?_,?_⟩
  · simp [executeNumeric,numeric_generated_nonempty p hn h,Except.map]
  · exact physical_progress p.delay p.asyncOn (s+p.delay) 0 s (fun _ _ => one)
      (by cases p.asyncOn <;> simp [portCount]) (by omega)

/-- Fractional n_inputs does not become zero and does not control bus dimensions. -/
theorem fractional_ninputs_witness :
    generateNumeric {nInputs := 1/2} = .ok (drawing 6 false) := by
  rw [numeric_generation_partition]
  norm_num [NumericConfig.latency,NumericConfig.delay,NumericConfig.asyncOn]

def fractionalConfig : NumericConfig :=
  {nInputs := 1/2,addLatency := 1/2,multLatency := 1/2,
    bramLatency := -3/7,convLatency := 0,async := "on"}

/-- Fractional components are retained when their aggregate is an integer. -/
theorem fractional_cancellation_witness :
    generateNumeric fractionalConfig = .ok (drawing 2 true) ∧
      fractionalConfig.delay = 2 ∧ fractionalConfig.admissible := by
  norm_num [numeric_generation_partition,fractionalConfig,NumericConfig.latency,
    NumericConfig.delay,NumericConfig.asyncOn,NumericConfig.admissible]

/-- A concrete productive rational example connects the fractional configuration
to actual runner output, rather than witnessing only successful generation. -/
theorem fractional_productive_witness (s : Nat) :
    ∃ ins outs : Streams, executeNumeric fractionalConfig ins (s+2) = .ok outs ∧
      sample outs 0 (s+2) = some one := by
  have h := numeric_productive_witness fractionalConfig (by norm_num [fractionalConfig])
    fractional_cancellation_witness.2.2 s
  simpa [fractional_cancellation_witness.2.1] using h

/-- Signed fractional cancellation can also produce a legal zero-latency graph. -/
theorem fractional_zero_latency_witness :
    generateNumeric {nInputs := -1/2,addLatency := -1/2,multLatency := -1/2,
                     bramLatency := 5/3,convLatency := 0,async := "on"} = .ok (drawing 0 true) := by
  rw [numeric_generation_partition]
  norm_num [NumericConfig.latency,NumericConfig.delay,NumericConfig.asyncOn]

/-- A noninteger aggregate is rejected instead of silently rounded to a natural. -/
theorem fractional_aggregate_rejection_witness :
    generateNumeric {nInputs := 1/2,addLatency := 1/2,multLatency := 0,
                     convLatency := 0} = .error nonintegerLatencyError := by
  rw [numeric_generation_partition]
  norm_num [NumericConfig.latency,NumericConfig.delay,NumericConfig.asyncOn]
  intro h
  have hq : ((3 / 2 : ℚ).num : ℚ) = 3 / 2 := by
    have hnd := Rat.num_div_den (3 / 2 : ℚ)
    rw [h] at hnd
    simpa using hnd
  have hi : (2 : ℚ) * ((3 / 2 : ℚ).num : ℚ) = 3 := by rw [hq]; norm_num
  have hz : (2 : ℤ) * (3 / 2 : ℚ).num = 3 := by exact_mod_cast hi
  omega

/-- Empty generation has priority even over a negative fractional aggregate. -/
theorem fractional_empty_priority_witness (ins : Streams) (T : Nat) :
    executeNumeric {nInputs := 0,addLatency := -9/2,multLatency := 0,
                    convLatency := 0} ins T = .ok #[] := by
  exact (numeric_empty_priority _ rfl ins T).2

end Casper.Blocks.TwiddleCoeffZero
