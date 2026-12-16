import CasperLean.Blocks.HilbertFamily

/-!
Facts connecting the resolved input parameters to the represented circuit.
These proofs inspect the actual `resolve` definition. They do not introduce a
second resolver, assert execution of MATLAB, or turn a model-domain boundary
into a claimed System Generator error.
-/
namespace Casper.Blocks.HilbertFamily.Resolved

/-- The successful path's ten guards, in the initializer/model order.
The cache and mask fields are explicit supplied frontend outcomes. -/
structure CircuitGuards (p : Parameters) : Prop where
  notCached : p.cached = false
  maskMatches : p.maskMatches = true
  lanesNonzero : p.nInputs ≠ 0
  lanesNonnegative : ¬ p.nInputs < 0
  floatingBoolean : ¬ (p.floatingPoint ≠ 0 ∧ p.floatingPoint ≠ 1)
  widthPositive : ¬ resolvedWidth p ≤ 0
  fixedBinaryPoint : ¬ (p.floatingPoint = 0 ∧ p.bitWidth < p.binaryPoint)
  addNonnegative : ¬ p.addLatency < 0
  fixedConvNonnegative : ¬ (p.floatingPoint = 0 ∧ p.convLatency < 0)
  floatFormatPositive : ¬ (p.floatingPoint = 1 ∧ p.floatType = 2 ∧ (p.expWidth < 2 ∨ p.fracWidth < 2))

/-- Every output field is tied to the corresponding evaluated input expression.
Single mode resets both parent and child to 8/24. -/
structure CircuitFields (p : Parameters) (c : Config) : Prop where
  lanes : c.lanes = p.nInputs.toNat
  width : c.width = (resolvedWidth p).toNat
  binaryPoint : c.binaryPoint = if p.floatingPoint = 1 then 0 else p.binaryPoint
  mode : c.mode = selectedMode p
  expWidth : c.expWidth = if p.floatType = 2 then p.expWidth.toNat else 8
  precision : c.precision = if p.floatType = 2 then p.fracWidth.toNat else 24
  addLatency : c.addLatency = p.addLatency.toNat
  convLatency : c.convLatency = if p.floatingPoint = 0 then p.convLatency.toNat else 0
  misc : c.misc = (p.misc == "on")

theorem successful_conditions (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) : CircuitGuards p ∧ CircuitFields p c := by
  have hCache : p.cached = false := by
    cases hc : p.cached with
    | false => rfl
    | true => rw [cached_priority p hc] at h; cases h
  have hMask : p.maskMatches = true := by
    cases hm : p.maskMatches with
    | false => rw [mask_priority p hCache hm] at h; cases h
    | true => rfl
  simp only [resolve, hCache, hMask, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have hZero : p.nInputs ≠ 0 := by
    intro hz
    rw [ite_eq_left hz] at h
    cases h
  rw [ite_eq_right hZero] at h
  have hNegative : ¬ p.nInputs < 0 := by
    intro hn
    rw [ite_eq_left hn] at h
    cases h
  rw [ite_eq_right hNegative] at h
  have hBoolean : ¬ (p.floatingPoint ≠ 0 ∧ p.floatingPoint ≠ 1) := by
    intro hf
    rw [ite_eq_left hf] at h
    cases h
  rw [ite_eq_right hBoolean] at h
  have hWidth : ¬ resolvedWidth p ≤ 0 := by
    intro hw
    rw [ite_eq_left hw] at h
    cases h
  rw [ite_eq_right hWidth] at h
  have hPoint : ¬ (p.floatingPoint = 0 ∧ p.bitWidth < p.binaryPoint) := by
    intro hb
    rw [ite_eq_left hb] at h
    cases h
  rw [ite_eq_right hPoint] at h
  have hAdd : ¬ p.addLatency < 0 := by
    intro ha
    rw [ite_eq_left ha] at h
    cases h
  rw [ite_eq_right hAdd] at h
  have hConv : ¬ (p.floatingPoint = 0 ∧ p.convLatency < 0) := by
    intro hd
    rw [ite_eq_left hd] at h
    cases h
  rw [ite_eq_right hConv] at h
  have hFormat : ¬ (p.floatingPoint = 1 ∧ p.floatType = 2 ∧ (p.expWidth < 2 ∨ p.fracWidth < 2)) := by
    intro hf
    rw [ite_eq_left hf] at h
    cases h
  rw [ite_eq_right hFormat] at h
  injection h with hConfig
  subst c
  constructor
  · exact ⟨hCache, hMask, hZero, hNegative, hBoolean, hWidth, hPoint, hAdd,
      hConv, hFormat⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem successful_of_conditions (p : Parameters) (c : Config)
    (g : CircuitGuards p) (f : CircuitFields p c) : resolve p = .circuit c := by
  simp only [resolve, g.notCached, g.maskMatches, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_eq_right g.lanesNonzero, ite_eq_right g.lanesNonnegative,
    ite_eq_right g.floatingBoolean, ite_eq_right g.widthPositive, ite_eq_right g.fixedBinaryPoint,
    ite_eq_right g.addNonnegative, ite_eq_right g.fixedConvNonnegative,
    ite_eq_right g.floatFormatPositive]
  cases c
  rcases f with ⟨hlanes, hwidth, hpoint, hmode, hexp, hprec, hadd, hconv, hmisc⟩
  simp_all only

/-- A necessary and sufficient configuration characterization, not merely a
case split on the result datatype. -/
theorem successful_iff (p : Parameters) (c : Config) :
    resolve p = .circuit c ↔ CircuitGuards p ∧ CircuitFields p c := by
  constructor
  · exact successful_conditions p c
  · intro h
    exact successful_of_conditions p c h.1 h.2

theorem positive_dimensions (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    0 < p.nInputs ∧ 0 < resolvedWidth p ∧ 0 < c.lanes ∧ 0 < c.width := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hn := g.lanesNonzero
  have hn' := g.lanesNonnegative
  have hw := g.widthPositive
  have hl := f.lanes
  have hwidth := f.width
  omega

theorem exact_integer_fields (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    (c.lanes : Int) = p.nInputs ∧ (c.width : Int) = resolvedWidth p ∧
    (c.addLatency : Int) = p.addLatency := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hn := g.lanesNonnegative
  have hw := g.widthPositive
  have ha := g.addNonnegative
  have hl := f.lanes
  have hwidth := f.width
  have hadd := f.addLatency
  omega

theorem floating_boolean (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) : p.floatingPoint = 0 ∨ p.floatingPoint = 1 := by
  have g := (successful_conditions p c h).1.floatingBoolean
  omega

theorem fixed_mode_iff (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) : c.mode = .fixed ↔ p.floatingPoint = 0 := by
  have f := (successful_conditions p c h).2
  rw [f.mode]
  by_cases hf : p.floatingPoint = 0 <;> by_cases ht : p.floatType = 2 <;>
    simp [selectedMode, hf, ht]

theorem single_mode_iff (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    c.mode = .single ↔ p.floatingPoint = 1 ∧ p.floatType ≠ 2 := by
  have f := (successful_conditions p c h).2
  rw [f.mode]
  rcases floating_boolean p c h with hf | hf <;>
    by_cases ht : p.floatType = 2 <;> simp [selectedMode, hf, ht]

theorem custom_mode_iff (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    c.mode = .custom ↔ p.floatingPoint = 1 ∧ p.floatType = 2 := by
  have f := (successful_conditions p c h).2
  rw [f.mode]
  rcases floating_boolean p c h with hf | hf <;>
    by_cases ht : p.floatType = 2 <;> simp [selectedMode, hf, ht]

theorem fixed_metadata (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) (hm : c.mode = .fixed) :
    (c.width : Int) = p.bitWidth ∧ c.binaryPoint = p.binaryPoint ∧
    p.binaryPoint ≤ (c.width : Int) ∧ (c.convLatency : Int) = p.convLatency ∧
    0 ≤ p.convLatency ∧ latency c = c.addLatency + c.convLatency := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hf := (fixed_mode_iff p c h).mp hm
  have hw : (c.width : Int) = p.bitWidth := by
    simpa [resolvedWidth, hf] using (exact_integer_fields p c h).2.1
  have hb : c.binaryPoint = p.binaryPoint := by simp [f.binaryPoint, hf]
  have hpoint := g.fixedBinaryPoint
  have hconv := g.fixedConvNonnegative
  have hd : c.convLatency = p.convLatency.toNat := by simp [f.convLatency, hf]
  refine ⟨hw, hb, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · simp [latency, hm]

theorem single_metadata (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) (hm : c.mode = .single) :
    c.width = 32 ∧ c.expWidth = 8 ∧ c.precision = 24 ∧
    c.width = c.expWidth + c.precision ∧ resolvedWidth p = 32 ∧
    c.binaryPoint = 0 ∧ c.convLatency = 0 ∧ latency c = c.addLatency := by
  obtain ⟨_, f⟩ := successful_conditions p c h
  obtain ⟨hf, ht⟩ := (single_mode_iff p c h).mp hm
  have hw : resolvedWidth p = 32 := by simp [resolvedWidth, hf, ht]
  have hcwidth : c.width = 32 := by simp [f.width, hw]
  have hexp : c.expWidth = 8 := by simp [f.expWidth, ht]
  have hprec : c.precision = 24 := by simp [f.precision, ht]
  refine ⟨hcwidth, hexp, hprec, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hcwidth, hexp, hprec]
  · exact hw
  · simp [f.binaryPoint, hf]
  · simp [f.convLatency, hf]
  · simp [latency, hm]

theorem custom_metadata (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) (hm : c.mode = .custom) :
    (c.expWidth : Int) = p.expWidth ∧ (c.precision : Int) = p.fracWidth ∧
    2 ≤ c.expWidth ∧ 2 ≤ c.precision ∧ c.width = c.expWidth + c.precision ∧
    c.binaryPoint = 0 ∧ c.convLatency = 0 ∧ latency c = c.addLatency := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  obtain ⟨hf, ht⟩ := (custom_mode_iff p c h).mp hm
  have hformat := g.floatFormatPositive
  have he : 0 < p.expWidth := by omega
  have hp : 0 < p.fracWidth := by omega
  have hexp : c.expWidth = p.expWidth.toNat := by simp [f.expWidth, ht]
  have hprec : c.precision = p.fracWidth.toNat := by simp [f.precision, ht]
  have hwidth : (c.width : Int) = p.expWidth + p.fracWidth := by
    simpa [resolvedWidth, hf, ht] using (exact_integer_fields p c h).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp [f.binaryPoint, hf]
  · simp [f.convLatency, hf]
  · simp [latency, hm]

/-- Every successful input belongs to a mode with its actual raw parameter
conditions. In single mode, equality of the parent's and child's widths is
proved; in custom mode, the positive input format sizes are preserved. -/
theorem live_configuration_partition (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    (p.floatingPoint = 0 ∧ c.mode = .fixed ∧
      (c.width : Int) = p.bitWidth ∧ p.binaryPoint ≤ (c.width : Int)) ∨
    (p.floatingPoint = 1 ∧ p.floatType ≠ 2 ∧ c.mode = .single ∧
      c.width = 32 ∧ c.expWidth = 8 ∧ c.precision = 24) ∨
    (p.floatingPoint = 1 ∧ p.floatType = 2 ∧ c.mode = .custom ∧
      2 ≤ c.expWidth ∧ 2 ≤ c.precision ∧ c.width = c.expWidth + c.precision) := by
  cases hm : c.mode with
  | fixed =>
    have hf := (fixed_mode_iff p c h).mp hm
    have md := fixed_metadata p c h hm
    exact Or.inl ⟨hf, rfl, md.1, md.2.2.1⟩
  | single =>
    have hf := (single_mode_iff p c h).mp hm
    have md := single_metadata p c h hm
    exact Or.inr (Or.inl ⟨hf.1, hf.2, rfl, md.1, md.2.1, md.2.2.1⟩)
  | custom =>
    have hf := (custom_mode_iff p c h).mp hm
    have md := custom_metadata p c h hm
    exact Or.inr (Or.inr ⟨hf.1, hf.2, rfl, md.2.2.1, md.2.2.2.1, md.2.2.2.2.1⟩)

/-- The concrete predicate of each model-domain rejection. The partition below
also records the actual result, retaining precedence between overlapping bad
parameters. These classifications do not assert MATLAB exception behavior. -/
def FailureReason (p : Parameters) : Boundary → Prop
  | .negativeLanes => p.nInputs < 0
  | .nonBooleanFloating => p.floatingPoint ≠ 0 ∧ p.floatingPoint ≠ 1
  | .nonpositiveWidth => resolvedWidth p ≤ 0
  | .binaryPointAboveWidth => p.floatingPoint = 0 ∧ p.bitWidth < p.binaryPoint
  | .negativeAddLatency => p.addLatency < 0
  | .negativeConversionLatency => p.floatingPoint = 0 ∧ p.convLatency < 0
  | .nonpositiveFloatFormat => p.floatingPoint = 1 ∧ p.floatType = 2 ∧ (p.expWidth < 2 ∨ p.fracWidth < 2)

theorem after_prefix_partition (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (hn : p.nInputs ≠ 0) :
    (∃ b, FailureReason p b ∧ resolve p = .outside b) ∨
    (∃ c, resolve p = .circuit c) := by
  simp only [resolve, hc, hm, Bool.not_true, Bool.false_eq_true, ite_false, ite_eq_right hn]
  by_cases hneg : p.nInputs < 0
  · exact Or.inl ⟨.negativeLanes, hneg, by rw [ite_eq_left hneg]⟩
  simp only [ite_eq_right hneg]
  by_cases hbool : p.floatingPoint ≠ 0 ∧ p.floatingPoint ≠ 1
  · exact Or.inl ⟨.nonBooleanFloating, hbool, by rw [ite_eq_left hbool]⟩
  simp only [ite_eq_right hbool]
  by_cases hw : resolvedWidth p ≤ 0
  · exact Or.inl ⟨.nonpositiveWidth, hw, by rw [ite_eq_left hw]⟩
  simp only [ite_eq_right hw]
  by_cases hb : p.floatingPoint = 0 ∧ p.bitWidth < p.binaryPoint
  · exact Or.inl ⟨.binaryPointAboveWidth, hb, by rw [ite_eq_left hb]⟩
  simp only [ite_eq_right hb]
  by_cases ha : p.addLatency < 0
  · exact Or.inl ⟨.negativeAddLatency, ha, by rw [ite_eq_left ha]⟩
  simp only [ite_eq_right ha]
  by_cases hd : p.floatingPoint = 0 ∧ p.convLatency < 0
  · exact Or.inl ⟨.negativeConversionLatency, hd, by rw [ite_eq_left hd]⟩
  simp only [ite_eq_right hd]
  by_cases hf : p.floatingPoint = 1 ∧ p.floatType = 2 ∧ (p.expWidth < 2 ∨ p.fracWidth < 2)
  · exact Or.inl ⟨.nonpositiveFloatFormat, hf, by rw [ite_eq_left hf]⟩
  simp only [ite_eq_right hf]
  exact Or.inr ⟨_, rfl⟩

/-- Exhaustive classification by actual parameter conditions, including every
rejection reason and all fields of every successful circuit. -/
theorem configuration_partition (p : Parameters) :
    (p.cached = true ∧ resolve p = .unchanged) ∨
    (p.cached = false ∧ p.maskMatches = false ∧ resolve p = .maskError) ∨
    (p.cached = false ∧ p.maskMatches = true ∧ p.nInputs = 0 ∧ resolve p = .empty) ∨
    (p.cached = false ∧ p.maskMatches = true ∧ p.nInputs ≠ 0 ∧
      ∃ b, FailureReason p b ∧ resolve p = .outside b) ∨
    (∃ c, resolve p = .circuit c ∧ CircuitGuards p ∧ CircuitFields p c) := by
  cases hc : p.cached with
  | true => exact Or.inl ⟨rfl, cached_priority p hc⟩
  | false =>
    cases hm : p.maskMatches with
    | false => exact Or.inr (Or.inl ⟨rfl, rfl, mask_priority p hc hm⟩)
    | true =>
      by_cases hn : p.nInputs = 0
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hn, empty_priority p hc hm hn⟩))
      · rcases after_prefix_partition p hc hm hn with rejected | live
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hn, rejected⟩)))
        · obtain ⟨c, h⟩ := live
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, h, successful_conditions p c h⟩)))

theorem input_port_iff (c : Config) (name : String) (port : Nat) :
    (name, port) ∈ inputPorts c ↔ c.lanes ≠ 0 ∧
      ((name = "a" ∧ port = 1) ∨ (name = "b" ∧ port = 2) ∨
       (c.misc = true ∧ name = "misci" ∧ port = 3)) := by
  by_cases hn : c.lanes = 0 <;> cases hm : c.misc <;>
    simp [inputPorts, hn, hm, Prod.mk.injEq]

theorem output_port_iff (c : Config) (name : String) (port : Nat) :
    (name, port) ∈ outputPorts c ↔ c.lanes ≠ 0 ∧
      ((name = "even" ∧ port = 1) ∨ (name = "odd" ∧ port = 2) ∨
       (c.misc = true ∧ name = "misco" ∧ port = 3)) := by
  by_cases hn : c.lanes = 0 <;> cases hm : c.misc <;>
    simp [outputPorts, hn, hm, Prod.mk.injEq]

/-- No control name is hidden at another port number. -/
theorem no_control_ports (c : Config) : ∀ port : Nat,
    ("reset", port) ∉ inputPorts c ∧ ("en", port) ∉ inputPorts c ∧
    ("enable", port) ∉ inputPorts c ∧ ("valid", port) ∉ inputPorts c ∧
    ("ready", port) ∉ inputPorts c ∧ ("stall", port) ∉ inputPorts c ∧
    ("sync", port) ∉ inputPorts c ∧ ("backpressure", port) ∉ inputPorts c ∧
    ("reset", port) ∉ outputPorts c ∧ ("en", port) ∉ outputPorts c ∧
    ("valid", port) ∉ outputPorts c ∧ ("ready", port) ∉ outputPorts c ∧
    ("sync", port) ∉ outputPorts c ∧ ("overflow", port) ∉ outputPorts c := by
  intro port
  by_cases hn : c.lanes = 0 <;> cases hm : c.misc <;>
    simp [inputPorts, outputPorts, hn, hm]

theorem exact_misc_flag (p : Parameters) (c : Config) (h : resolve p = .circuit c) :
    c.misc = true ↔ p.misc = "on" := by
  rw [(successful_conditions p c h).2.misc]
  simp

theorem every_positive_fixed_class (n w a d : Nat) (b : Int)
    (hn : 0 < n) (hw : 0 < w) (hb : b ≤ (w : Int)) (misc : Bool) :
    ∃ p, resolve p = .circuit ⟨n, w, b, .fixed, 8, 24, a, d, misc⟩ := by
  have hn' : n - 1 + 1 = n := by omega
  have hw' : w - 1 + 1 = w := by omega
  have hb' : b ≤ ((w-1 : Nat) : Int) + 1 := by omega
  exact ⟨_, by simpa only [hn', hw'] using fixed_resolver_witness (n-1) (w-1) a d b hb' misc⟩

theorem every_positive_single_class (n a : Nat) (d : Int) (hn : 0 < n) (misc : Bool) :
    ∃ p, resolve p = .circuit ⟨n, 32, 0, .single, 8, 24, a, 0, misc⟩ ∧ p.convLatency = d := by
  have hn' : n - 1 + 1 = n := by omega
  refine ⟨{
    nInputs := n, floatingPoint := 1, addLatency := a,
    convLatency := d, misc := if misc then "on" else "off" }, ?_, rfl⟩
  simpa only [hn'] using single_resolver_witness (n-1) a d misc

theorem every_positive_custom_class (n e pr a : Nat) (d : Int)
    (hn : 0 < n) (he : 2 ≤ e) (hp : 2 ≤ pr) (misc : Bool) :
    ∃ p, resolve p = .circuit ⟨n, e+pr, 0, .custom, e, pr, a, 0, misc⟩ ∧ p.convLatency = d := by
  have hn' : n - 1 + 1 = n := by omega
  have he' : e - 2 + 2 = e := by omega
  have hp' : pr - 2 + 2 = pr := by omega
  refine ⟨{
    nInputs := n, floatingPoint := 1, floatType := 2, expWidth := e,
    fracWidth := pr, addLatency := a, convLatency := d,
    misc := if misc then "on" else "off" }, ?_, rfl⟩
  simpa only [hn', he', hp'] using custom_resolver_witness (n-1) (e-2) (pr-2) a d misc

theorem component_bus_width_mismatch (n w : Nat) (hn : 0 < n) (hw : w ≠ 32) :
    n * w ≠ n * 32 ∧ (4 * n) * w ≠ (4 * n) * 32 := by
  constructor
  · intro heq
    exact hw (Nat.mul_left_cancel hn heq)
  · intro heq
    have hn4 : 0 < 4 * n := by omega
    exact hw (Nat.mul_left_cancel hn4 heq)

theorem single_bus_dimensions (p : Parameters) (hf : p.floatingPoint = 1)
    (ht : p.floatType ≠ 2) :
    selectedMode p = .single ∧
    p.nInputs.toNat * (resolvedWidth p).toNat = p.nInputs.toNat * 32 ∧
    (4 * p.nInputs.toNat) * (resolvedWidth p).toNat = (4 * p.nInputs.toNat) * 32 := by
  simp [selectedMode, resolvedWidth, hf, ht]

theorem single_after_custom (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (hn : 0 < p.nInputs) (hf : p.floatingPoint = 1)
    (ht : p.floatType ≠ 2) (ha : 0 ≤ p.addLatency) :
    resolve p = .circuit ⟨p.nInputs.toNat, 32, 0, .single, 8, 24, p.addLatency.toNat, 0,
      p.misc == "on"⟩ := by
  simp [resolve, selectedMode, resolvedWidth, hc, hm, hf, ht, Int.ne_of_gt hn,
    Int.not_lt.mpr (Int.le_of_lt hn), Int.not_lt.mpr ha]

theorem negative_lanes_before_other_bad_parameters (p : Parameters)
    (hc : p.cached = false) (hm : p.maskMatches = true) (hn : p.nInputs < 0) :
    resolve p = .outside .negativeLanes := by
  have hn0 : p.nInputs ≠ 0 := by omega
  simp [resolve, hc, hm, hn0, hn]

theorem nonboolean_before_width_and_latency (p : Parameters)
    (hc : p.cached = false) (hm : p.maskMatches = true) (hn : 0 < p.nInputs)
    (hf0 : p.floatingPoint ≠ 0) (hf1 : p.floatingPoint ≠ 1) :
    resolve p = .outside .nonBooleanFloating := by
  have hn0 : p.nInputs ≠ 0 := by omega
  have hnn : ¬ p.nInputs < 0 := by omega
  simp [resolve, hc, hm, hn0, hnn, hf0, hf1]

theorem early_return_witnesses :
    resolve {
      cached := true, maskMatches := false, nInputs := -1,
      bitWidth := -9, floatingPoint := 7, addLatency := -4 } = .unchanged ∧
    resolve {
      maskMatches := false, nInputs := 0, bitWidth := -9,
      floatingPoint := 7, addLatency := -4 } = .maskError ∧
    resolve {
      nInputs := 0, bitWidth := -9, floatingPoint := 7, expWidth := -3,
      fracWidth := -4, addLatency := -4, convLatency := -5, misc := "on" } = .empty := by decide

end Casper.Blocks.HilbertFamily.Resolved

/-! Evaluated MATLAB arrays, ordered name/value cells and the Hilbert callback. -/
namespace Casper.Blocks.HilbertFamily.Mask

inductive Class where
  | double | single | logical | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

/-- Exact values after storage in the indicated MATLAB class. -/
inductive Part where
  | finite (x : Rat) | posInf | negInf | nan
  deriving DecidableEq

structure Number where
  re : Part
  im : Option Part := none

inductive Value where
  | numeric (kind : Class) (dims : List Nat) (values : List Number)
  | text (s : String)
  | chars (dims : List Nat) (units : List UInt16)
  | strings (dims : List Nat) (values : List String)
  | cell (dims : List Nat) (values : List Value)

def utf16 (s : String) : List UInt16 := s.toList.flatMap fun ch =>
  let n := ch.toNat
  if n < 65536 then [n.toUInt16]
  else [(55296 + (n-65536)/1024).toUInt16, (56320 + (n-65536)%1024).toUInt16]

def row (n : Nat) : List Nat := if n = 0 then [0,0] else [1,n]

def shape : Value → List Nat
  | .numeric _ d _ | .chars d _ | .strings d _ | .cell d _ => d
  | .text s => row (utf16 s).length

def empty (x : Value) : Bool := (shape x).contains 0

def scalar (c : Class) (r : Part) (i : Option Part := none) : Value :=
  .numeric c [1,1] [⟨r,i⟩]

def num (n : Int) : Value := scalar .double (.finite n)

def vector (xs : List Value) : Value := .cell [1,xs.length] xs

def charUnits : Value → Option (List UInt16)
  | .text s => some (utf16 s)
  | .chars _ us => some us
  | _ => none

def numbers : Value → Option (List Number)
  | .numeric _ _ ns => some ns
  | v => (charUnits v).map fun us => us.map fun u => ⟨.finite u.toNat, none⟩

def sameClass : Value → Value → Bool
  | .numeric a _ _, .numeric b _ _ => a == b
  | .strings .., .strings .. | .cell .., .cell .. => true
  | a,b => (charUnits a).isSome && (charUnits b).isSome

def partEq (nanEqual : Bool) (a b : Part) : Bool :=
  a == b && (nanEqual || a != .nan)

def numberEq (nanEqual : Bool) (a b : Number) : Bool :=
  partEq nanEqual a.re b.re &&
  partEq nanEqual (a.im.getD (.finite 0)) (b.im.getD (.finite 0))

def pairsEqual (cmp : α → α → Bool) (xs ys : List α) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun p => cmp p.1 p.2

/-- Fuel strictly exceeds cell nesting depth at the public entry points. -/
def equalAt (typed nanEqual : Bool) : Nat → Value → Value → Bool
  | 0, _, _ => false
  | k+1, a, b =>
    shape a == shape b && (!typed || sameClass a b) &&
    match a,b with
    | .cell _ xs, .cell _ ys => pairsEqual (equalAt typed nanEqual k) xs ys
    | .strings _ xs, .strings _ ys => xs == ys
    | _,_ =>
      match numbers a, numbers b with
      | some xs, some ys => pairsEqual (numberEq nanEqual) xs ys
      | _,_ => false

mutual
def depth : Value → Nat
  | .cell _ xs => depths xs + 1
  | _ => 1

def depths : List Value → Nat
  | [] => 0
  | v :: vs => max (depth v) (depths vs)
end

def isequal (a b : Value) : Bool := equalAt false false (depth a) a b
def isequaln (a b : Value) : Bool := equalAt false true (depth a) a b
def sameValues (a b : Value) : Bool := equalAt true true (depth a) a b

def word : Value → Option (List UInt16)
  | .strings [1,1] [s] => some (utf16 s)
  | v => (charUnits v).bind fun us =>
    if shape v = row us.length then some us else none

def strcmp (v : Value) (s : String) : Bool :=
  match v with
  | .cell [1,1] [x] => word x == some (utf16 s)
  | x => word x == some (utf16 s)

def lower (u : UInt16) : UInt16 := if 65 ≤ u && u ≤ 90 then u + 32 else u

/-- The format helper guards strcmpi with ischar/isstring. -/
def keyword (x : Value) (s : String) : Bool :=
  (word x).map (List.map lower) == some (utf16 s)

def enabled (x : Value) : Bool :=
  match x with
  | .numeric .. => isequal x (num 1)
  | _ => keyword x "on"

def custom (x : Value) : Bool :=
  match x with
  | .numeric c _ _ => c != .logical && isequal x (num 2)
  | _ => keyword x "custom"

def integral : Value → Option Int
  | .numeric _ [1,1] [⟨.finite r, none⟩] => if r.den = 1 then some r.num else none
  | _ => none

def lookup (name : String) : List Value → Option Value
  | key :: value :: more =>
    if word key == some (utf16 name) then some value else lookup name more
  | _ => none

def missing : Value := scalar .double .nan

def getAt (name : String) : Nat → List Value → Value
  | 0, _ => missing
  | k+1, xs =>
    match lookup name xs with
    | some x => x
    | none =>
      match lookup "defaults" xs with
      | some (.cell _ d) => getAt name k d
      | _ => missing

def getVar (name : String) (args : List Value) : Value := getAt name (depths args + 1) args

def defaults : List Value :=
  [.text "n_inputs", num 1, .text "BitWidth", num 18, .text "bin_pt_in", .text "BitWidth-1",
   .text "floating_point", .text "off", .text "float_type", .text "single",
   .text "exp_width", num 8, .text "frac_width", num 24,
   .text "add_latency", num 1, .text "conv_latency", num 1, .text "misc", .text "off"]

def maskArgs : List Value :=
  [.text "n_inputs", num 0, .text "BitWidth", num 18, .text "bin_pt_in", num 17,
   .text "floating_point", num 0, .text "float_type", num 1,
   .text "exp_width", num 8, .text "frac_width", num 24,
   .text "add_latency", num 1, .text "conv_latency", num 1, .text "misc", .text "off"]

def arguments (xs : List Value) : List Value := [.text "defaults", vector defaults] ++ xs

def key (xs : List Value) : List Value :=
  [.text "defaults", vector defaults, .text "draw_version", num 4,
   .text "vmc_parameter_version", num 1] ++ xs

structure Saved where
  version : Option Value
  hash : Option Nat
  snapshot : Option Value
  parameters : List (List UInt16 × Value)
  persistent : Bool

def fields : List Value → List (List UInt16 × Value)
  | name :: v :: rest =>
    let tail := fields rest
    let k := (word name).getD []
    if tail.any (fun p => p.1 == k) then tail else (k,v)::tail
  | _ => []

def save (library : Bool) (hashcell : List Value → Nat) (xs : List Value) : Saved :=
  if library then ⟨none,none,none,fields xs,true⟩
  else ⟨some (num 3),some (hashcell xs),some (vector xs),fields xs,true⟩

def hit (old : Saved) (hashcell : List Value → Nat) (xs : List Value) : Bool :=
  match old.version, old.hash, old.snapshot with
  | some v, some h, some snap =>
      isequal v (num 3) && h == hashcell xs && sameValues snap (vector xs)
  | _,_,_ => false

def exactFields (ps : List (List UInt16 × Value)) : List Value → Bool
  | [] => true
  | n :: v :: more =>
    match ps.lookup ((word n).getD []) with
    | some x => sameClass x v && isequaln x v && exactFields ps more
    | none => false
  | _ => false

def exactHit (old : Saved) (hashcell : List Value → Nat) (xs : List Value) : Bool :=
  hit old hashcell xs && 2 * old.parameters.length == xs.length && exactFields old.parameters xs

/-- Raw mask expression and outcome of eval_param when the evaluated value is empty. -/
inductive Probe where
  | blank | evaluatedEmpty | evaluatedNonempty | threw
  deriving DecidableEq

def evaluatedNames : List String :=
  ["n_inputs","BitWidth","bin_pt_in","floating_point","float_type","exp_width",
   "frac_width","add_latency","conv_latency"]

def validateEmpty (evaluated : List String) (probe : List UInt16 → Probe) : List Value → Bool
  | [] => true
  | n :: v :: more =>
    let k := (word n).getD []
    (!empty v || !(evaluated.any (fun s => utf16 s == k)) ||
      (probe k == .blank || probe k == .evaluatedEmpty)) && validateEmpty evaluated probe more
  | _ => false

structure Context where
  old : Saved
  hashcell : List Value → Nat
  probe : List UInt16 → Probe
  maskType : Value
  library : Bool

inductive Result where
  | emptyError | unchanged | maskError | invalid (name : String) | outside (b : Boundary)
  | emptyDrawing (saved : Saved) | live (c : Config) (saved : Saved)

/-- Limits of fresh descendants, including the signed widened bus before conversion. -/
def childValid (c : Config) : Bool :=
  2*c.lanes ≤ 1024 && 4*c.lanes*(if c.mode = .fixed then c.width+1 else c.width) ≤ 2^53

def finish (ctx : Context) (xs : List Value) (p : Parameters) : Result :=
  match resolve p with
  | .outside b => .outside b
  | .circuit c => if childValid c then .live c (save ctx.library ctx.hashcell (key xs))
                  else .invalid "child dimensions"
  | _ => .invalid "unexpected prefix"

def redraw (ctx : Context) (xs : List Value) : Result :=
  let read := fun name => getVar name (arguments xs)
  match integral (read "n_inputs") with
  | none => .invalid "n_inputs"
  | some n =>
    if n = 0 then .emptyDrawing (save ctx.library ctx.hashcell (key xs))
    else
      let fp := enabled (read "floating_point")
      let cust := custom (read "float_type")
      let e := if cust then integral (read "exp_width") else some 8
      let f := if cust then integral (read "frac_width") else some 24
      let a := integral (read "add_latency")
      let d := integral (read "conv_latency")
      let w := integral (read "BitWidth")
      let bp := read "bin_pt_in"
      let b := if word bp == some (utf16 "BitWidth-1") then w.map (· - 1) else integral bp
      if fp && e.getD 0 ≤ 0 then .invalid "exp_width"
      else if fp && f.getD 0 ≤ 0 then .invalid "frac_width"
      else if fp && e.getD 0 < 2 then .invalid "exp_width"
      else if fp && f.getD 0 < 2 then .invalid "frac_width"
      else if fp && a.getD (-1) < 0 then .invalid "add_latency"
      else if !fp && w.isNone then .invalid "BitWidth"
      else if !fp && b.isNone then .invalid "bin_pt_in"
      else if !fp && a.isNone then .invalid "add_latency"
      else if !fp && d.isNone then .invalid "conv_latency"
      else finish ctx xs {
        nInputs := n, bitWidth := w.getD 0, binaryPoint := b.getD 0,
        floatingPoint := if fp then 1 else 0, floatType := if cust then 2 else 1,
        expWidth := e.getD 0, fracWidth := f.getD 0, addLatency := a.getD 0,
        convLatency := d.getD 0, misc := if strcmp (read "misc") "on" then "on" else "off" }

def initializeMask (ctx : Context) (xs : List Value) : Result :=
  if !validateEmpty evaluatedNames ctx.probe (key xs) then .emptyError
  else if hit ctx.old ctx.hashcell (key xs) then .unchanged
  else if !strcmp ctx.maskType "hilbert" then .maskError
  else redraw ctx xs

def cold : Context :=
  ⟨⟨none,none,none,[],false⟩, fun _ => 0, fun _ => .blank, .text "hilbert", false⟩

theorem direct_off_default :
    initializeMask cold [] =
      .live ⟨1,18,17,.fixed,8,24,1,1,false⟩ (save false cold.hashcell (key [])) := by rfl

theorem library_mask_empty :
    initializeMask cold maskArgs = .emptyDrawing (save false cold.hashcell (key maskArgs)) := by rfl

theorem validation_priority (ctx : Context) (xs : List Value)
    (h : validateEmpty evaluatedNames ctx.probe (key xs) = false) :
    initializeMask ctx xs = .emptyError := by simp [initializeMask, h]

theorem validated_hit (ctx : Context) (xs : List Value)
    (hv : validateEmpty evaluatedNames ctx.probe (key xs) = true)
    (hh : hit ctx.old ctx.hashcell (key xs) = true) :
    initializeMask ctx xs = .unchanged := by simp [initializeMask, hv, hh]

theorem redraw_priority (ctx : Context) (xs : List Value)
    (hv : validateEmpty evaluatedNames ctx.probe (key xs) = true)
    (hh : hit ctx.old ctx.hashcell (key xs) = false)
    (hm : strcmp ctx.maskType "hilbert" = true) :
    initializeMask ctx xs = redraw ctx xs := by simp [initializeMask, hv, hh, hm]

def formatUpdates (format : Value) : List (String × Bool) :=
  [("exp_width",strcmp format "custom"),("frac_width",strcmp format "custom")]

def floatingUpdates (flag format : Value) : List (String × Bool) :=
  let on := strcmp flag "on"
  [("float_type",on)] ++
    (if on then formatUpdates format else [("exp_width",false),("frac_width",false)]) ++
    [("BitWidth",!on),("bin_pt_in",!on)]

structure Match where
  parent : String
  name : String
  handle : Rat

def insertHandle (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y::ys => if x = y then y::ys else if x < y then x::y::ys else y::insertHandle x ys

theorem insert_order (x y : Rat) (ys : List Rat) :
    insertHandle x (y::ys) =
      if x = y then y::ys else if x < y then x::y::ys else y::insertHandle x ys := by rfl

def handles (parent name : String) (found : List Match) : List Rat :=
  ((found.filter fun b => b.parent == parent && b.name == name).map Match.handle).foldr insertHandle []

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | implicitLink (ancestor blockType : String)
  | unlinked (blockType : String)
  | unknown

def builtin (kind : String) : String :=
  if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind

def source : Link → String
  | .inactive a | .resolved a => a
  | .implicitLink a t => if a.isEmpty then builtin t else a
  | .unlinked t => builtin t
  | .unknown => ""

inductive Reuse where
  | add (path : String) | multiple | replace (h : Rat) (path : String) | keep (h : Rat)
  deriving DecidableEq

def reuse (parent name ref : String) (found : List Match) (link : Rat → Link) (force : Bool) : Reuse :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  match handles parent name found with
  | [] => .add path
  | [h] =>
    if (source (link h) |>.replace "\n" " " |>.toLower) == ref.toLower || force then .keep h
    else .replace h path
  | _ => .multiple

abbrev ParamMap := List (String × String)

def setParam (ps : ParamMap) (k v : String) : ParamMap :=
  match ps with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setParam rest k v

def applyParams (base updates : ParamMap) : ParamMap :=
  updates.foldl (fun acc kv => setParam acc kv.1 kv.2) base

def reuseParams (parent name ref : String) (found : List Match) (link : Rat → Link) (force : Bool)
    (existing libraryDefaults updates : ParamMap) : Option ParamMap :=
  match reuse parent name ref found link force with
  | .multiple => none
  | .keep _ => some (applyParams existing updates)
  | .add _ | .replace _ _ => some (applyParams libraryDefaults updates)

theorem setParam_lookup_other (ps : ParamMap) (k v q : String) (hne : q ≠ k) :
    (setParam ps k v).lookup q = ps.lookup q := by
  induction ps with
  | nil =>
    have hq : (q == k) = false := beq_false_of_ne hne
    simp [setParam, List.lookup, hq]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases hkk : k' = k
    · subst hkk
      have hq : (q == k') = false := beq_false_of_ne hne
      simp [setParam, List.lookup, hq]
    · have hkf : (k' == k) = false := beq_false_of_ne hkk
      by_cases hqk : q = k'
      · subst hqk
        simp [setParam, hkf, List.lookup]
      · have hqf : (q == k') = false := beq_false_of_ne hqk
        simp [setParam, hkf, List.lookup, hqf, ih]

theorem applyParams_preserves_omitted (base updates : ParamMap) (q : String)
    (hom : ∀ kv ∈ updates, kv.1 ≠ q) :
    (applyParams base updates).lookup q = base.lookup q := by
  induction updates generalizing base with
  | nil => rfl
  | cons hd tl ih =>
    simp only [applyParams, List.foldl_cons]
    have hhead : q ≠ hd.1 := Ne.symm (hom hd (List.mem_cons_self ..))
    have htail : ∀ kv ∈ tl, kv.1 ≠ q := fun kv hmem => hom kv (List.mem_cons_of_mem hd hmem)
    change (applyParams (setParam base hd.1 hd.2) tl).lookup q = base.lookup q
    rw [ih (setParam base hd.1 hd.2) htail, setParam_lookup_other base hd.1 hd.2 q hhead]

theorem reuse_preserves_omitted (parent name ref : String) (found : List Match)
    (link : Rat → Link) (force : Bool) (h : Rat)
    (hkeep : reuse parent name ref found link force = .keep h)
    (existing libraryDefaults updates : ParamMap) (q : String)
    (hom : ∀ kv ∈ updates, kv.1 ≠ q) :
    (reuseParams parent name ref found link force existing libraryDefaults updates).map (·.lookup q) =
      some (existing.lookup q) := by
  simp [reuseParams, hkeep, applyParams_preserves_omitted existing updates q hom]

theorem reuse_replace_resets_omitted (parent name ref : String) (found : List Match)
    (link : Rat → Link) (force : Bool) (h : Rat) (path : String)
    (hrep : reuse parent name ref found link force = .replace h path)
    (existing libraryDefaults updates : ParamMap) (q : String)
    (hom : ∀ kv ∈ updates, kv.1 ≠ q) :
    (reuseParams parent name ref found link force existing libraryDefaults updates).map (·.lookup q) =
      some (libraryDefaults.lookup q) := by
  simp [reuseParams, hrep, applyParams_preserves_omitted libraryDefaults updates q hom]

theorem reuse_omitted_witness (h : Rat) (path : String) (parent name ref : String)
    (found : List Match) (linkKeep linkReplace : Rat → Link) (force : Bool)
    (hkeep : reuse parent name ref found linkKeep force = .keep h)
    (hrep : reuse parent name ref found linkReplace force = .replace h path) :
    let existing : ParamMap := [("opmode", "0"), ("async", "on"), ("pipeline_en", "on")]
    let lib : ParamMap := [("opmode", "0"), ("async", "off"), ("pipeline_en", "off")]
    let updates : ParamMap := [("opmode", "1"), ("csp_latency", "2")]
    reuseParams parent name ref found linkKeep force existing lib updates =
      some [("opmode", "1"), ("async", "on"), ("pipeline_en", "on"), ("csp_latency", "2")] ∧
    reuseParams parent name ref found linkReplace force existing lib updates =
      some [("opmode", "1"), ("async", "off"), ("pipeline_en", "off"), ("csp_latency", "2")] := by
  simp [reuseParams, hkeep, hrep, applyParams, setParam]

theorem direct_unique_sorted :
    handles "p" "x" [⟨"p","x",4⟩,⟨"q","x",3⟩,⟨"p","x",2⟩,⟨"p","x",4⟩,⟨"p","y",1⟩] =
      [2,4] := by decide +kernel

theorem recursive_first_key :
    integral (getVar "x" [.text "other",.text "x",.text "defaults",
      vector [.text "defaults",vector [.text "x",num 2,.text "x",num 1]],
      .text "defaults",vector [.text "x",num 3]]) = some 2 := by rfl

theorem class_equality (c : Class) :
    isequal (scalar c (.finite 1)) (num 1) = true ∧
    isequaln (scalar c .nan) (scalar .double .nan) = true ∧
    sameValues (scalar c (.finite 1)) (num 1) = (c == .double) := by
  cases c <;> exact ⟨rfl,rfl,rfl⟩

theorem utf16_contract :
    utf16 "a😀" = [97,55357,56832] ∧
    isequal (.text "😀") (.numeric .uint16 [1,2] [⟨.finite 55357,none⟩,⟨.finite 56832,none⟩]) = true ∧
    sameValues (.text "😀") (.chars [1,2] [55357,56832]) = true ∧
    enabled (.chars [1,2] [79,78]) = true ∧
    strcmp (.cell [1,1] [.chars [1,2] [111,110]]) "on" = true ∧
    enabled (.cell [1,1] [.text "on"]) = false ∧
    custom (.chars [1,6] [67,117,115,116,111,109]) = true := by decide +kernel

theorem shape_contract :
    sameValues (num 1) (.numeric .double [1,1] [⟨.finite 1,none⟩]) = true ∧
    isequal (.numeric .double [0,0] []) (.numeric .double [0,2] []) = false ∧
    isequaln (.chars [0,2] []) (.chars [2,0] []) = false ∧
    sameValues (vector [.cell [2,0] []]) (vector [.cell [3,0,2] []]) = false ∧
    empty (.numeric .int8 [3,0,2] []) = true ∧
    isequaln (.numeric .int64 [3,0,2] []) (.numeric .uint8 [3,0,2] []) = true ∧
    sameValues (vector [vector [num 1]]) (vector [vector [scalar .logical (.finite 1)]]) = false := by
  decide +kernel

theorem complex_contract :
    isequal (num 1) (scalar .single (.finite 1) (some (.finite 0))) = true ∧
    sameValues (num 1) (scalar .double (.finite 1) (some (.finite 0))) = true ∧
    isequal (scalar .double .posInf) (scalar .single .negInf) = false ∧
    isequaln (scalar .double .negInf) (scalar .double .posInf) = false ∧
    isequaln (scalar .double (.finite 1) (some .nan)) (scalar .single (.finite 1) (some .nan)) = true ∧
    isequal (scalar .double (.finite 1) (some .nan)) (scalar .double (.finite 1) (some .nan)) = false ∧
    isequaln (scalar .double (.finite 1) (some .nan)) (num 1) = false ∧
    integral (scalar .double (.finite 2) (some (.finite 0))) = none := by decide +kernel

theorem collision_miss (s : Saved) (f : List Value → Nat) (xs : List Value) (snap : Value)
    (hs : s.snapshot = some snap) (hd : sameValues snap (vector xs) = false) :
    hit s f xs = false := by
  cases hv : s.version <;> cases hh : s.hash <;> simp [hit,hv,hh,hs,hd]

theorem library_miss (f : List Value → Nat) (xs ys : List Value) :
    hit (save true f xs) f ys = false := by rfl

theorem version_three_key (xs : List Value) :
    key xs = [.text "defaults", vector defaults, .text "draw_version", num 4,
      .text "vmc_parameter_version", num 1] ++ xs ∧
    (save false cold.hashcell (key xs)).persistent = true := ⟨rfl,rfl⟩

def badEmpty : List Value := [.text "exp_width",.numeric .single [3,0,2] []]

theorem invalid_before_hit :
    hit (save false cold.hashcell (key badEmpty)) cold.hashcell (key badEmpty) = true ∧
    initializeMask { cold with
      old := save false cold.hashcell (key badEmpty),
      probe := fun _ => .evaluatedNonempty } badEmpty = .emptyError := by exact ⟨rfl,rfl⟩

theorem stale_single_typed :
    initializeMask cold [.text "floating_point",.text "ON",.text "exp_width",missing,
      .text "frac_width",num (-7),.text "misc",vector [.text "on"]] =
    .live ⟨1,32,0,.single,8,24,1,0,true⟩ (save false cold.hashcell
      (key [.text "floating_point",.text "ON",.text "exp_width",missing,
        .text "frac_width",num (-7),.text "misc",vector [.text "on"]])) := by rfl

theorem typed_validation :
    initializeMask cold [.text "floating_point",num 1,.text "float_type",num 2,
      .text "exp_width",num 1,.text "frac_width",num 0] = .invalid "frac_width" ∧
    initializeMask cold [.text "floating_point",num 1,.text "float_type",.text "Custom",
      .text "exp_width",scalar .double .posInf] = .invalid "exp_width" ∧
    initializeMask cold [.text "floating_point",num 1,.text "add_latency",
      scalar .single (.finite ⟨1,2,by decide,by decide⟩)] = .invalid "add_latency" := by exact ⟨rfl,rfl,rfl⟩

/- Exact source equations for the represented operations and all ordered parameters. -/
theorem utf16_equation (s : String) :
    utf16 s = (
    s.toList.flatMap fun ch =>
      let n := ch.toNat
      if n < 65536 then [n.toUInt16]
      else [(55296 + (n-65536)/1024).toUInt16, (56320 + (n-65536)%1024).toUInt16]) := rfl

theorem row_equation (n : Nat) :
    row n = (if n = 0 then [0,0] else [1,n]) := rfl

theorem empty_equation (x : Value) :
    empty x = ((shape x).contains 0) := rfl

theorem num_equation (n : Int) :
    num n = (scalar .double (.finite n)) := rfl

theorem vector_equation (xs : List Value) :
    vector xs = (.cell [1,xs.length] xs) := rfl

theorem partEq_equation (nanEqual : Bool) (a b : Part) :
    partEq nanEqual a b = (a == b && (nanEqual || a != .nan)) := rfl

theorem numberEq_equation (nanEqual : Bool) (a b : Number) :
    numberEq nanEqual a b = (
      partEq nanEqual a.re b.re &&
      partEq nanEqual (a.im.getD (.finite 0)) (b.im.getD (.finite 0))) := rfl

theorem pairsEqual_equation (cmp : α → α → Bool) (xs ys : List α) :
    pairsEqual cmp xs ys = (xs.length == ys.length && (xs.zip ys).all fun p => cmp p.1 p.2) := rfl

theorem isequal_equation (a b : Value) :
    isequal a b = (equalAt false false (depth a) a b) := rfl

theorem isequaln_equation (a b : Value) :
    isequaln a b = (equalAt false true (depth a) a b) := rfl

theorem sameValues_equation (a b : Value) :
    sameValues a b = (equalAt true true (depth a) a b) := rfl

theorem strcmp_equation (v : Value) (s : String) :
    strcmp v s = (
      match v with
      | .cell [1,1] [x] => word x == some (utf16 s)
      | x => word x == some (utf16 s)) := rfl

theorem lower_equation (u : UInt16) :
    lower u = (if 65 ≤ u && u ≤ 90 then u + 32 else u) := rfl

theorem keyword_equation (x : Value) (s : String) :
    keyword x s = ((word x).map (List.map lower) == some (utf16 s)) := rfl

theorem enabled_equation (x : Value) :
    enabled x = (
      match x with
      | .numeric .. => isequal x (num 1)
      | _ => keyword x "on") := rfl

theorem custom_equation (x : Value) :
    custom x = (
      match x with
      | .numeric c _ _ => c != .logical && isequal x (num 2)
      | _ => keyword x "custom") := rfl

theorem getVar_equation (name : String) (args : List Value) :
    getVar name args = (getAt name (depths args + 1) args) := rfl

theorem defaults_equation :
    defaults  = (
      [.text "n_inputs", num 1, .text "BitWidth", num 18, .text "bin_pt_in", .text "BitWidth-1",
       .text "floating_point", .text "off", .text "float_type", .text "single",
       .text "exp_width", num 8, .text "frac_width", num 24,
       .text "add_latency", num 1, .text "conv_latency", num 1, .text "misc", .text "off"]) := rfl

theorem maskArgs_equation :
    maskArgs  = (
      [.text "n_inputs", num 0, .text "BitWidth", num 18, .text "bin_pt_in", num 17,
       .text "floating_point", num 0, .text "float_type", num 1,
       .text "exp_width", num 8, .text "frac_width", num 24,
       .text "add_latency", num 1, .text "conv_latency", num 1, .text "misc", .text "off"]) := rfl

theorem arguments_equation (xs : List Value) :
    arguments xs = ([.text "defaults", vector defaults] ++ xs) := rfl

theorem key_equation (xs : List Value) :
    key xs = (
      [.text "defaults", vector defaults, .text "draw_version", num 4,
       .text "vmc_parameter_version", num 1] ++ xs) := rfl

theorem save_equation (library : Bool) (hashcell : List Value → Nat) (xs : List Value) :
    save library hashcell xs = (
      if library then ⟨none,none,none,fields xs,true⟩
      else ⟨some (num 3),some (hashcell xs),some (vector xs),fields xs,true⟩) := rfl

theorem hit_equation (old : Saved) (hashcell : List Value → Nat) (xs : List Value) :
    hit old hashcell xs = (
      match old.version, old.hash, old.snapshot with
      | some v, some h, some snap =>
          isequal v (num 3) && h == hashcell xs && sameValues snap (vector xs)
      | _,_,_ => false) := rfl

theorem exactHit_equation (old : Saved) (hashcell : List Value → Nat) (xs : List Value) :
    exactHit old hashcell xs = (hit old hashcell xs && 2 * old.parameters.length == xs.length && exactFields old.parameters xs) := rfl

theorem childValid_equation (c : Config) :
    childValid c = (2*c.lanes ≤ 1024 && 4*c.lanes*(if c.mode = .fixed then c.width+1 else c.width) ≤ 2^53) := rfl

theorem finish_equation (ctx : Context) (xs : List Value) (p : Parameters) :
    finish ctx xs p = (
      match resolve p with
      | .outside b => .outside b
      | .circuit c => if childValid c then .live c (save ctx.library ctx.hashcell (key xs))
                      else .invalid "child dimensions"
      | _ => .invalid "unexpected prefix") := rfl

theorem redraw_equation (ctx : Context) (xs : List Value) :
    redraw ctx xs = (
      let read := fun name => getVar name (arguments xs)
      match integral (read "n_inputs") with
      | none => .invalid "n_inputs"
      | some n =>
        if n = 0 then .emptyDrawing (save ctx.library ctx.hashcell (key xs))
        else
          let fp := enabled (read "floating_point")
          let cust := custom (read "float_type")
          let e := if cust then integral (read "exp_width") else some 8
          let f := if cust then integral (read "frac_width") else some 24
          let a := integral (read "add_latency")
          let d := integral (read "conv_latency")
          let w := integral (read "BitWidth")
          let bp := read "bin_pt_in"
          let b := if word bp == some (utf16 "BitWidth-1") then w.map (· - 1) else integral bp
          if fp && e.getD 0 ≤ 0 then .invalid "exp_width"
          else if fp && f.getD 0 ≤ 0 then .invalid "frac_width"
          else if fp && e.getD 0 < 2 then .invalid "exp_width"
          else if fp && f.getD 0 < 2 then .invalid "frac_width"
          else if fp && a.getD (-1) < 0 then .invalid "add_latency"
          else if !fp && w.isNone then .invalid "BitWidth"
          else if !fp && b.isNone then .invalid "bin_pt_in"
          else if !fp && a.isNone then .invalid "add_latency"
          else if !fp && d.isNone then .invalid "conv_latency"
          else finish ctx xs {
            nInputs := n, bitWidth := w.getD 0, binaryPoint := b.getD 0,
            floatingPoint := if fp then 1 else 0, floatType := if cust then 2 else 1,
            expWidth := e.getD 0, fracWidth := f.getD 0, addLatency := a.getD 0,
            convLatency := d.getD 0, misc := if strcmp (read "misc") "on" then "on" else "off" }) := rfl

theorem initializeMask_equation (ctx : Context) (xs : List Value) :
    initializeMask ctx xs = (
      if !validateEmpty evaluatedNames ctx.probe (key xs) then .emptyError
      else if hit ctx.old ctx.hashcell (key xs) then .unchanged
      else if !strcmp ctx.maskType "hilbert" then .maskError
      else redraw ctx xs) := rfl

theorem formatUpdates_equation (format : Value) :
    formatUpdates format = ([("exp_width",strcmp format "custom"),("frac_width",strcmp format "custom")]) := rfl

theorem floatingUpdates_equation (flag format : Value) :
    floatingUpdates flag format = (
      let on := strcmp flag "on"
      [("float_type",on)] ++
        (if on then formatUpdates format else [("exp_width",false),("frac_width",false)]) ++
        [("BitWidth",!on),("bin_pt_in",!on)]) := rfl

theorem handles_equation (parent name : String) (found : List Match) :
    handles parent name found = (((found.filter fun b => b.parent == parent && b.name == name).map Match.handle).foldr insertHandle []) := rfl

theorem builtin_equation (kind : String) :
    builtin kind = (if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind) := rfl

theorem reuse_equation (parent name ref : String) (found : List Match) (link : Rat → Link) (force : Bool) :
    reuse parent name ref found link force = (
      let path := parent ++ "/" ++ name.replace "/" "//"
      match handles parent name found with
      | [] => .add path
      | [h] =>
        if (source (link h) |>.replace "\n" " " |>.toLower) == ref.toLower || force then .keep h
        else .replace h path
      | _ => .multiple) := rfl

theorem setParam_equation (ps : ParamMap) (k v : String) :
    setParam ps k v = (
      match ps with
      | [] => [(k, v)]
      | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setParam rest k v) := by
  cases ps <;> rfl

theorem applyParams_equation (base updates : ParamMap) :
    applyParams base updates = (updates.foldl (fun acc kv => setParam acc kv.1 kv.2) base) := rfl

theorem reuseParams_equation (parent name ref : String) (found : List Match) (link : Rat → Link) (force : Bool)
    (existing libraryDefaults updates : ParamMap) :
    reuseParams parent name ref found link force existing libraryDefaults updates = (
      match reuse parent name ref found link force with
      | .multiple => none
      | .keep _ => some (applyParams existing updates)
      | .add _ | .replace _ _ => some (applyParams libraryDefaults updates)) := rfl

theorem serialized_lookup (name : String) (k v : Value) (rest : List Value) :
    lookup name (k::v::rest) =
      if word k == some (utf16 name) then some v else lookup name rest := by rfl

theorem defaults_recursion (name : String) (k : Nat) (xs : List Value) :
    getAt name (k+1) xs =
    (match lookup name xs with
     | some v => v
     | none => match lookup "defaults" xs with
       | some (.cell _ ys) => getAt name k ys
       | _ => missing) := by rfl

theorem cells_recursive (typed nans : Bool) (k : Nat) (d e : List Nat) (xs ys : List Value) :
    equalAt typed nans (k+1) (.cell d xs) (.cell e ys) =
      ((d == e) && pairsEqual (equalAt typed nans k) xs ys) := by
  simp [equalAt,shape,sameClass]

theorem empty_validation_step (names : List String) (probe : List UInt16 → Probe)
    (n v : Value) (more : List Value) :
    validateEmpty names probe (n::v::more) =
      (let k := (word n).getD []
       (!empty v || !(names.any (fun s => utf16 s == k)) ||
        (probe k == .blank || probe k == .evaluatedEmpty)) && validateEmpty names probe more) := by rfl

end Casper.Blocks.HilbertFamily.Mask
