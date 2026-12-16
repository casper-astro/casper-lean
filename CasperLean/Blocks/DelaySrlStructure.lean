/-
  Source topology, complete configuration partition, CASPER-006/418/419 positive
  contracts, MATLAB equality/validation/cache/reuse/short-circuit proofs, and
  native-child bridge for `casper_library_delays/delay_srl` at 6989d899e.
-/
import CasperLean.Blocks.DelaySrl

namespace Casper.Blocks.DelaySrl

open Casper.HW

/-- This child is connected to the native executable synchronous Delay runner,
not assumed to implement a reference recurrence. -/
theorem syncSem_eq_native (L : ℕ) (hL : L ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    syncSem L ins T = (delaySlrSync L).run ins T := by
  exact (delaySlrSync_run L hL ins T).symm

@[simp] theorem child_kind (async : Bool) (L : ℕ) (r : Bool) :
    (child async L r).kind = "xbsIndex_r4/Delay" := rfl

@[simp] theorem child_params (async : Bool) (L : ℕ) (r : Bool) :
    (child async L r).params = childParams async L r := rfl

@[simp] theorem child_arity (async : Bool) (L : ℕ) (r : Bool) :
    (child async L r).arity = if async then 2 else 1 := rfl

@[simp] theorem child_outPorts (async : Bool) (L : ℕ) (r : Bool) :
    (child async L r).outPorts = 1 := rfl

/-- The source writes no retiming value for the first register. -/
theorem ff_parameters (async : Bool) :
    (child async 1 false).params = [("en", Prim.onOff async), ("latency", "1")] := by
  simp [childParams]
  rw [Nat.repr_of_lt (by decide)]
  decide

/-- The source explicitly permits retiming of the remaining SRL delay. -/
theorem sr_parameters (async : Bool) (L : ℕ) :
    (child async L true).params =
      [("en", Prim.onOff async), ("latency", toString L), ("reg_retiming", "on")] := by
  simp [childParams]

@[simp] theorem drawing_negative (p : Config) (h : p.delayLen < 0) :
    drawing p = empty := by
  simp [drawing, h]

theorem drawing_nonnegative (p : Config) (h : 0 ≤ p.delayLen) :
    drawing p = active p.delayLen.toNat p.async := by
  simp [drawing, not_lt.mpr h]

@[simp] theorem drawing_nat (D : ℕ) (async : Bool) :
    drawing ⟨(D : ℤ), async⟩ = active D async := by
  simp [drawing]

theorem max_delay_len_exact :
    maxDelayLen = 2147483647 ∧ maxDelayLen < 2 ^ 53 := by
  decide

theorem resolve_success (p : Config) (hmax : p.delayLen ≤ (maxDelayLen : ℤ)) :
    resolve p = .ok (drawing p) := by
  by_cases hn : p.delayLen < 0
  · simp [resolve, drawing, hn]
  · simp [resolve, drawing, hn, hmax]

theorem resolve_negative_success (p : Config) (h : p.delayLen < 0) :
    resolve p = .ok empty := by
  simp [resolve, h]

theorem resolve_above_max (p : Config) (h : (maxDelayLen : ℤ) < p.delayLen) :
    resolve p = .error delayLenRangeError := by
  have hn : ¬ p.delayLen < 0 := by
    have : (0 : ℤ) ≤ maxDelayLen := by decide
    omega
  have hle : ¬ p.delayLen ≤ (maxDelayLen : ℤ) := by omega
  simp [resolve, hn, hle]

/-- Restated complete integer configuration partition at 6989d899e (CASPER-418 & CASPER-419).
Negative integers return the empty library drawing; `0`, `1`, and `2 ≤ D ≤ 2147483647`
return the active drawings with explicit `in` Port 1 and `en` Port 2 (when enabled);
every integer above `maxDelayLen = 2147483647` is rejected before redraw. -/
theorem configuration_partition (p : Config) :
    (p.delayLen < 0 ∧ resolve p = .ok empty) ∨
    (p.delayLen = 0 ∧ resolve p = .ok (active 0 p.async)) ∨
    (p.delayLen = 1 ∧ resolve p = .ok (active 1 p.async)) ∨
    (∃ L : ℕ, L + 2 ≤ maxDelayLen ∧ p.delayLen = (L + 2 : ℕ) ∧
      resolve p = .ok (active (L + 2) p.async)) ∨
    ((maxDelayLen : ℤ) < p.delayLen ∧ resolve p = .error delayLenRangeError) := by
  by_cases hn : p.delayLen < 0
  · exact Or.inl ⟨hn, resolve_negative_success p hn⟩
  · by_cases hmax : p.delayLen ≤ (maxDelayLen : ℤ)
    · have hnonneg : 0 ≤ p.delayLen := by omega
      have hres : resolve p = .ok (active p.delayLen.toNat p.async) := by
        rw [resolve_success p hmax, drawing_nonnegative p hnonneg]
      have hnat : (p.delayLen.toNat : ℤ) = p.delayLen := Int.toNat_of_nonneg hnonneg
      cases hD : p.delayLen.toNat with
      | zero => exact Or.inr (Or.inl ⟨by omega, by simpa [hD] using hres⟩)
      | succ D =>
        cases D with
        | zero => exact Or.inr (Or.inr (Or.inl ⟨by omega, by simpa [hD] using hres⟩))
        | succ L =>
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨L, ?_, by omega, by simpa [hD] using hres⟩)))
          omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, resolve_above_max p (by omega)⟩)))

@[simp] theorem library_default_empty : drawing libraryDefault = empty := rfl

@[simp] theorem initializer_default_single :
    drawing initializerDefault = active 1 false := rfl

theorem defaults_differ : libraryDefault ≠ initializerDefault := by decide

/-- The block set is unique in every configuration. -/
theorem active_nodes_nodup (D : ℕ) (async : Bool) :
    ((active D async).blocks.map Prod.fst).Nodup := by
  cases D with
  | zero => cases async <;> simp [active]
  | succ D =>
    cases D with
    | zero => cases async <;> simp [active]
    | succ L => cases async <;> simp [active]

theorem drawing_nodes_nodup (p : Config) :
    ((drawing p).blocks.map Prod.fst).Nodup := by
  by_cases h : p.delayLen < 0
  · simp [drawing, h, empty]
  · simpa [drawing, h] using active_nodes_nodup p.delayLen.toNat p.async

/-- Source-visible input names and explicit port assignments (`in` Port 1, `en` Port 2). -/
theorem active_data_port (D : ℕ) (async : Bool) :
    (active D async).prim .din = some (.inport 1) := by
  cases D with
  | zero => cases async <;> rfl
  | succ D =>
    cases D with
    | zero => cases async <;> rfl
    | succ L => cases async <;> rfl

theorem active_enable_port (D : ℕ) :
    (active D true).prim .en = some (.inport 2) := by
  cases D with
  | zero => rfl
  | succ D => cases D <;> rfl

theorem active_no_enable_port (D : ℕ) :
    (active D false).prim .en = none := by
  cases D with
  | zero => rfl
  | succ D => cases D <;> rfl

theorem active_output_port (D : ℕ) (async : Bool) :
    (active D async).prim .dout = some (.outport 1) := by
  cases D with
  | zero => cases async <;> rfl
  | succ D =>
    cases D with
    | zero => cases async <;> rfl
    | succ L => cases async <;> rfl

/-- Zero delay connects data directly; the enable is terminated separately. -/
theorem zero_output_driver (async : Bool) :
    (active 0 async).driver .dout 1 = some (.din, 1) := by
  cases async <;> rfl

theorem zero_enable_terminated :
    (active 0 true).prim .arnold = some (.sink "Terminator" []) ∧
      (active 0 true).driver .arnold 1 = some (.en, 1) := by
  constructor <;> rfl

/-- Unit length has exactly the FF child between data and output. -/
theorem one_topology (async : Bool) :
    (active 1 async).prim .ff = some (child async 1 false) ∧
    (active 1 async).prim .sr = none ∧
    (active 1 async).driver .ff 1 = some (.din, 1) ∧
    (active 1 async).driver .dout 1 = some (.ff, 1) := by
  cases async <;> simp [active, Netlist.prim, Netlist.driver]

/-- Every larger length has exactly the source's two children and data path. -/
theorem split_topology (L : ℕ) (async : Bool) :
    (active (L+2) async).prim .ff = some (child async 1 false) ∧
    (active (L+2) async).prim .sr = some (child async (L+1) true) ∧
    (active (L+2) async).driver .ff 1 = some (.din, 1) ∧
    (active (L+2) async).driver .sr 1 = some (.ff, 1) ∧
    (active (L+2) async).driver .dout 1 = some (.sr, 1) := by
  cases async <;> simp [active, Netlist.prim, Netlist.driver]

theorem one_enable_driver :
    (active 1 true).driver .ff 2 = some (.en, 1) := rfl

theorem split_shared_enable (L : ℕ) :
    (active (L+2) true).driver .ff 2 = some (.en, 1) ∧
      (active (L+2) true).driver .sr 2 = some (.en, 1) := by
  constructor <;> rfl

/-- Complete named wiring specification, including absent and out-of-range
ports. It contains no lookup into the executable drawing. -/
def expectedDriver (D : ℕ) (async : Bool) (n : Node) (j : ℕ) :
    Option (Node × ℕ) :=
  match n with
  | .din | .en => none
  | .ff =>
      if D = 0 then none
      else if j = 1 then some (.din, 1)
      else if async = true ∧ j = 2 then some (.en, 1) else none
  | .sr =>
      if D < 2 then none
      else if j = 1 then some (.ff, 1)
      else if async = true ∧ j = 2 then some (.en, 1) else none
  | .dout =>
      if j = 1 then
        some ((if D = 0 then .din else if D = 1 then .ff else .sr), 1)
      else none
  | .arnold => if D = 0 ∧ async = true ∧ j = 1 then some (.en, 1) else none

/-- Every node and every port of the drawing has precisely the source driver;
this also rules out extra reset, valid, ready, or other sideband connections. -/
theorem active_all_drivers (D : ℕ) (async : Bool) (n : Node) (j : ℕ) :
    (active D async).driver n j = expectedDriver D async n j := by
  by_cases h1 : j = 1 <;> by_cases h2 : j = 2
  all_goals
    cases D with
    | zero =>
      cases async <;> cases n <;>
        simp [active, Netlist.driver, expectedDriver, h1, h2, eq_comm]
    | succ D =>
      cases D with
      | zero =>
        cases async <;> cases n <;>
          simp [active, Netlist.driver, expectedDriver, h1, h2, eq_comm]
      | succ L =>
        cases async <;> cases n <;>
          simp [active, Netlist.driver, expectedDriver, h1, h2, eq_comm]

theorem drawing_all_drivers (p : Config) (n : Node) (j : ℕ) :
    (drawing p).driver n j =
      if p.delayLen < 0 then none else expectedDriver p.delayLen.toNat p.async n j := by
  by_cases h : p.delayLen < 0
  · simp [drawing, h, empty, Netlist.driver]
  · simpa only [drawing, ite_eq_right h] using active_all_drivers p.delayLen.toNat p.async n j

def inputPorts (nl : Netlist Node) : List ℕ :=
  nl.blocks.filterMap fun (_, p) => match p with
    | .inport k => some k
    | _ => none

def outputPorts (nl : Netlist Node) : List ℕ :=
  nl.blocks.filterMap fun (_, p) => match p with
    | .outport k => some k
    | _ => none

/-- Exact public input interface of every nonnegative configuration. -/
theorem active_input_ports (D : ℕ) (async : Bool) :
    inputPorts (active D async) = if async then [1, 2] else [1] := by
  cases D with
  | zero => cases async <;> rfl
  | succ D =>
    cases D with
    | zero => cases async <;> rfl
    | succ L => cases async <;> rfl

/-- There is one data output and no sideband output. -/
theorem active_output_ports (D : ℕ) (async : Bool) :
    outputPorts (active D async) = [1] := by
  cases D with
  | zero => cases async <;> rfl
  | succ D =>
    cases D with
    | zero => cases async <;> rfl
    | succ L => cases async <;> rfl

theorem negative_interface (p : Config) (h : p.delayLen < 0) :
    inputPorts (drawing p) = [] ∧ outputPorts (drawing p) = [] := by
  rw [drawing_negative p h]
  constructor <;> rfl

theorem drawing_interface (p : Config) :
    inputPorts (drawing p) =
      (if p.delayLen < 0 then [] else if p.async then [1, 2] else [1]) ∧
    outputPorts (drawing p) = (if p.delayLen < 0 then [] else [1]) := by
  by_cases h : p.delayLen < 0
  · simpa only [ite_eq_left h] using negative_interface p h
  · simp only [drawing, ite_eq_right h]
    exact ⟨active_input_ports p.delayLen.toNat p.async,
      active_output_ports p.delayLen.toNat p.async⟩

/-- Source cleanup removes none of the canonical generated blocks. -/
theorem active_clean (D : ℕ) (async : Bool) :
    (active D async).clean = active D async := by
  cases D with
  | zero => cases async <;> rfl
  | succ D =>
    cases D with
    | zero => cases async <;> rfl
    | succ L => cases async <;> rfl

theorem drawing_clean (p : Config) : (drawing p).clean = drawing p := by
  by_cases h : p.delayLen < 0
  · simp [drawing, h, empty, Netlist.clean]
  · simpa [drawing, h] using active_clean p.delayLen.toNat p.async

/-! ### Rational, Scalar, and Numeric-Array Validation Partition at 6989d899e -/

theorem rational_nonintegral (q : ℚ) (async : Bool) (h : q.den ≠ 1) :
    resolveRational q async = .error nonintegralDelayLenError := by
  simp [resolveRational, h]

theorem rational_above_max (q : ℚ) (async : Bool) (hi : q.den = 1)
    (hmax : (maxDelayLen : ℤ) < q.num) :
    resolveRational q async = .error delayLenRangeError := by
  simp [resolveRational, hi, hmax]

theorem rational_negative (q : ℚ) (async : Bool) (hi : q.den = 1) (hn : q.num < 0) :
    resolveRational q async = .ok empty := by
  have hmax : ¬ (maxDelayLen : ℤ) < q.num := by
    have : (0 : ℤ) ≤ maxDelayLen := by decide
    omega
  simp [resolveRational, hi, hmax, hn]

theorem rational_zero (async : Bool) :
    resolveRational 0 async = .ok (active 0 async) := by
  simp [resolveRational, maxDelayLen]

theorem rational_integral_active (q : ℚ) (async : Bool) (hi : q.den = 1)
    (h0 : 0 ≤ q.num) (hmax : q.num ≤ (maxDelayLen : ℤ)) :
    resolveRational q async = .ok (active q.num.toNat async) := by
  simp [resolveRational, hi, not_lt.mpr h0, not_lt.mpr hmax]

/-- Exhaustive finite-rational outcomes at 6989d899e under `validateattributes`. -/
theorem rational_partition (q : ℚ) (async : Bool) :
    (q.den ≠ 1 ∧ resolveRational q async = .error nonintegralDelayLenError) ∨
    (q.den = 1 ∧ (maxDelayLen : ℤ) < q.num ∧
      resolveRational q async = .error delayLenRangeError) ∨
    (q.den = 1 ∧ q.num < 0 ∧ resolveRational q async = .ok empty) ∨
    (q.den = 1 ∧ 0 ≤ q.num ∧ q.num ≤ (maxDelayLen : ℤ) ∧
      resolveRational q async = .ok (active q.num.toNat async)) := by
  by_cases hi : q.den = 1
  · by_cases hmax : (maxDelayLen : ℤ) < q.num
    · exact Or.inr (Or.inl ⟨hi, hmax, rational_above_max q async hi hmax⟩)
    · by_cases hn : q.num < 0
      · exact Or.inr (Or.inr (Or.inl ⟨hi, hn, rational_negative q async hi hn⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hi, by omega, by omega,
          rational_integral_active q async hi (by omega) (by omega)⟩))
  · exact Or.inl ⟨hi, rational_nonintegral q async hi⟩

/-- The rational adapter agrees exactly with `resolve` on every integer. -/
theorem rational_integer (D : ℤ) (async : Bool) :
    resolveRational (D : ℚ) async = resolve ⟨D, async⟩ := by
  by_cases hn : D < 0
  · have hmax : ¬ (maxDelayLen : ℤ) < D := by
      have : (0 : ℤ) ≤ maxDelayLen := by decide
      omega
    simp [resolveRational, resolve, hn, hmax]
  · by_cases hmax : D ≤ (maxDelayLen : ℤ)
    · simp [resolveRational, resolve, hn, hmax, not_lt.mpr hmax]
    · simp [resolveRational, resolve, hn, hmax, show (maxDelayLen : ℤ) < D by omega]

theorem rational_large_exact_length (q : ℚ) (hq : 1 < q) (hi : q.den = 1) :
    (q.num.toNat : ℚ) = q ∧ 2 ≤ q.num.toNat := by
  have he := Rat.coe_int_num_of_den_eq_one hi
  have hp : (1 : ℤ) < q.num := by exact_mod_cast (show (1 : ℚ) < q.num by simpa [he] using hq)
  have hn : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (by omega)
  constructor
  · have hc : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast hn
    exact hc.trans he
  · omega

theorem finite_srl_latency (q : ℚ) (h1 : 1 < q) (hi : q.den = 1) :
    ((q.num.toNat - 1 : ℕ) : ℚ) = q - 1 := by
  obtain ⟨hq, htwo⟩ := rational_large_exact_length q h1 hi
  rw [Nat.cast_sub (show 1 ≤ q.num.toNat by omega), Nat.cast_one, hq]

theorem scalar_finite (q : ℚ) (async : Bool) :
    resolveScalar (.finite q) async = resolveRational q async := rfl

theorem scalar_nonfinite_rejected (async : Bool) :
    resolveScalar .nan async = .error nonfiniteDelayLenError ∧
    resolveScalar .posInf async = .error nonfiniteDelayLenError ∧
    resolveScalar .negInf async = .error nonfiniteDelayLenError := ⟨rfl, rfl, rfl⟩

/-- Every nonintegral rational (including `1/2`, `-1/2`, `3/2`) is now rejected
by `validateattributes(..., {'integer'})`. -/
theorem fractional_rejected_witnesses (async : Bool) :
    resolveRational (1/2) async = .error nonintegralDelayLenError ∧
    resolveRational (3/2) async = .error nonintegralDelayLenError ∧
    resolveRational (-1/2) async = .error nonintegralDelayLenError := by
  refine ⟨?_, ?_, ?_⟩
  · apply rational_nonintegral; rw [Rat.div_def']; norm_num [Rat.den_divInt]
  · apply rational_nonintegral; rw [Rat.div_def']; norm_num [Rat.den_divInt]; decide
  · apply rational_nonintegral; rw [Rat.div_def']; norm_num [Rat.den_divInt]

theorem over_max_rejected_witnesses (async : Bool) :
    resolve ⟨(maxDelayLen : ℤ) + 1, async⟩ = .error delayLenRangeError ∧
    resolve ⟨2 ^ 53, async⟩ = .error delayLenRangeError ∧
    resolve ⟨2 ^ 53 + 2, async⟩ = .error delayLenRangeError := by
  refine ⟨resolve_above_max _ (by change (maxDelayLen : ℤ) < (maxDelayLen : ℤ) + 1; omega),
    resolve_above_max _ (by change (maxDelayLen : ℤ) < 2 ^ 53; decide),
    resolve_above_max _ (by change (maxDelayLen : ℤ) < 2 ^ 53 + 2; decide)⟩

theorem numeric_shape (a : NumericArray) : a.values.length = a.dims.prod := a.size_eq

/-- Independent validation-error classification for `NumericArray` at 6989d899e. -/
def NumericValidationError (a : NumericArray) (error : String) : Prop :=
  match a.values with
  | [⟨re, im⟩] =>
      (im ≠ .finite 0 ∧ error = nonrealDelayLenError) ∨
      (im = .finite 0 ∧
        match re with
        | .finite q =>
            (q.den ≠ 1 ∧ error = nonintegralDelayLenError) ∨
            (q.den = 1 ∧ (maxDelayLen : ℤ) < q.num ∧ error = delayLenRangeError)
        | .nan | .posInf | .negInf => error = nonfiniteDelayLenError)
  | _ => error = nonscalarDelayLenError

theorem numeric_error_iff (a : NumericArray) (async : Bool) (error : String) :
    resolveNumeric a async = .error error ↔ NumericValidationError a error := by
  cases hv : a.values with
  | nil => simp [resolveNumeric, NumericValidationError, hv, eq_comm]
  | cons x xs =>
    cases xs with
    | cons y ys => simp [resolveNumeric, NumericValidationError, hv, eq_comm]
    | nil =>
      cases x with
      | mk re im =>
        by_cases him : im = .finite 0
        · subst him
          cases re with
          | finite q =>
            by_cases hd : q.den = 1
            · by_cases hm : (maxDelayLen : ℤ) < q.num
              · simp [resolveNumeric, resolveScalar, resolveRational,
                  NumericValidationError, hv, hd, hm, eq_comm]
              · by_cases hn : q.num < 0
                · simp [resolveNumeric, resolveScalar, resolveRational,
                    NumericValidationError, hv, hd, hm, hn]
                · simp [resolveNumeric, resolveScalar, resolveRational,
                    NumericValidationError, hv, hd, hm, hn]
            · simp [resolveNumeric, resolveScalar, resolveRational,
                NumericValidationError, hv, hd, eq_comm]
          | nan | posInf | negInf =>
            simp [resolveNumeric, resolveScalar, NumericValidationError, hv, eq_comm]
        · simp [resolveNumeric, NumericValidationError, hv, him, eq_comm]

theorem numeric_scalar (value : Scalar) (async : Bool) :
    resolveNumeric (numericSingleton value) async = resolveScalar value async := by
  simp [resolveNumeric, numericSingleton, numericVector]

theorem numeric_partition (a : NumericArray) (async : Bool) :
    (∃ q : ℚ, a.values = [⟨.finite q, .finite 0⟩] ∧ q.den = 1 ∧ q.num < 0 ∧
      resolveNumeric a async = .ok empty) ∨
    (∃ q : ℚ, a.values = [⟨.finite q, .finite 0⟩] ∧ q.den = 1 ∧
      0 ≤ q.num ∧ q.num ≤ (maxDelayLen : ℤ) ∧
      resolveNumeric a async = .ok (active q.num.toNat async)) ∨
    (∃ error, NumericValidationError a error ∧ resolveNumeric a async = .error error) := by
  cases hr : resolveNumeric a async with
  | error e => exact Or.inr (Or.inr ⟨e, (numeric_error_iff a async e).mp hr, rfl⟩)
  | ok nl =>
    cases hv : a.values with
    | nil => simp [resolveNumeric, hv] at hr
    | cons x xs =>
      cases xs with
      | cons y ys => simp [resolveNumeric, hv] at hr
      | nil =>
        cases x with
        | mk re im =>
          by_cases him : im = .finite 0
          · subst him
            cases re with
            | finite q =>
              simp only [resolveNumeric, resolveScalar, resolveRational, hv, ne_eq,
                not_true_eq_false, ↓reduceIte] at hr
              split_ifs at hr with hd hm hn
              · exact Or.inl ⟨q, rfl, hd, hn, by
                  have := Except.ok.inj hr; subst this; rfl⟩
              · exact Or.inr (Or.inl ⟨q, rfl, hd, by omega, by omega, by
                  have := Except.ok.inj hr; subst this; rfl⟩)
            | nan | posInf | negInf => simp [resolveNumeric, resolveScalar, hv] at hr
          · simp [resolveNumeric, hv, him] at hr

theorem numeric_success (a : NumericArray) (async : Bool) (nl : Netlist Node)
    (h : resolveNumeric a async = .ok nl) :
    (∃ q : ℚ, a.values = [⟨.finite q, .finite 0⟩] ∧ q.den = 1 ∧ q.num < 0 ∧ nl = empty) ∨
    (∃ q : ℚ, a.values = [⟨.finite q, .finite 0⟩] ∧ q.den = 1 ∧
      0 ≤ q.num ∧ q.num ≤ (maxDelayLen : ℤ) ∧ nl = active q.num.toNat async) := by
  rcases numeric_partition a async with
    ⟨q, hv, hd, hn, hok⟩ | ⟨q, hv, hd, h0, hm, hok⟩ | ⟨e, _, herr⟩
  · exact Or.inl ⟨q, hv, hd, hn, (Except.ok.inj (h.symm.trans hok))⟩
  · exact Or.inr ⟨q, hv, hd, h0, hm, (Except.ok.inj (h.symm.trans hok))⟩
  · rw [herr] at h; cases h

theorem numeric_rejected_array_and_complex_witnesses (async : Bool) :
    resolveNumeric (numericVector []) async = .error nonscalarDelayLenError ∧
    resolveNumeric (numericVector [⟨.finite 1, .finite 0⟩, ⟨.finite (-1), .finite 0⟩]) async =
      .error nonscalarDelayLenError ∧
    resolveNumeric (numericVector [⟨.finite 0, .finite 0⟩, ⟨.finite (-1), .finite 0⟩]) async =
      .error nonscalarDelayLenError ∧
    resolveNumeric (numericVector [⟨.finite 2, .finite 0⟩, ⟨.finite 3, .finite 0⟩]) async =
      .error nonscalarDelayLenError ∧
    resolveNumeric (numericSingleton (.finite (1/2)) (.finite 3)) async =
      .error nonrealDelayLenError ∧
    resolveNumeric (numericSingleton (.finite 2) (.finite 1)) async =
      .error nonrealDelayLenError ∧
    resolveNumeric (numericSingleton (.finite (3/2)) (.finite 1)) async =
      .error nonrealDelayLenError ∧
    resolveNumeric (numericSingleton (.finite 2) .nan) async =
      .error nonrealDelayLenError := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [resolveNumeric, numericSingleton, numericVector]

/-! ### Exact Binary64 Conversion & CASPER-418 Positive Contracts -/

theorem doubleRound_exact (z : ℤ) (h : z.natAbs ≤ 2 ^ 53) : doubleRound z = z := by
  unfold doubleRound doubleMagnitude
  simp only [h, ↓reduceIte]
  split <;> omega

theorem doubleRound_neg (z : ℤ) (h : z < 0) : doubleRound z < 0 := by
  have hpos : 0 < z.natAbs := by omega
  have hmag : 0 < doubleMagnitude z.natAbs := by
    unfold doubleMagnitude
    split
    · exact hpos
    · rename_i hgt
      have hgt' : 2 ^ 53 < z.natAbs := by omega
      have hlog : 53 ≤ Nat.log2 z.natAbs := by
        rw [Nat.le_log2 (by omega)]
        exact Nat.le_of_lt hgt'
      have hpow : 2 ^ (Nat.log2 z.natAbs - 52) ≤ z.natAbs := by
        have h1 : Nat.log2 z.natAbs - 52 ≤ Nat.log2 z.natAbs := Nat.sub_le _ _
        have h2 : 2 ^ (Nat.log2 z.natAbs - 52) ≤ 2 ^ Nat.log2 z.natAbs :=
          Nat.pow_le_pow_right (by decide) h1
        have h3 : 2 ^ Nat.log2 z.natAbs ≤ z.natAbs := Nat.log2_self_le (by omega)
        exact le_trans h2 h3
      have hstep_pos : 0 < 2 ^ (Nat.log2 z.natAbs - 52) := Nat.pow_pos (by decide)
      have hq_pos : 0 < z.natAbs / 2 ^ (Nat.log2 z.natAbs - 52) :=
        Nat.div_pos hpow hstep_pos
      dsimp only
      split
      · exact Nat.mul_pos (by omega) hstep_pos
      · exact Nat.mul_pos hq_pos hstep_pos
  simp [doubleRound, h]
  omega

theorem doubleRound_ties_even :
    doubleRound 9007199254740993 = 9007199254740992 ∧
    doubleRound 9007199254740995 = 9007199254740996 ∧
    doubleRound (-9007199254740995) = -9007199254740996 := by
  decide

/-- CASPER-418 positive contract: for every accepted `2 ≤ D ≤ maxDelayLen`,
`double(D)` is exact, `double(D - 1)` is exact, `1 + (D - 1) = D`, and the
`delay_sr` child receives exact decimal `toString (D - 1)` with `reg_retiming = "on"`. -/
theorem large_delay_subtraction_exact (cls : NumericClass) (hcls : cls ≠ .logical)
    (D : ℕ) (h2 : 2 ≤ D) (hmax : D ≤ maxDelayLen) (async : Bool) :
    validateDelayLen (numScalar cls (.finite D)) = .ok (D : ℤ) ∧
    doubleRound ((D : ℤ) - 1) = (D : ℤ) - 1 ∧
    1 + (D - 1) = D ∧
    (active D async).prim .ff = some (child async 1 false) ∧
    (active D async).prim .sr = some (child async (D - 1) true) ∧
    (child async (D - 1) true).params =
      [("en", Prim.onOff async), ("latency", toString (D - 1)), ("reg_retiming", "on")] := by
  have hle53 : (D : ℤ).natAbs ≤ 2 ^ 53 := by
    have : maxDelayLen = 2147483647 := rfl
    omega
  have hle53' : ((D : ℤ) - 1).natAbs ≤ 2 ^ 53 := by
    have : maxDelayLen = 2147483647 := rfl
    omega
  have hval : validateDelayLen (numScalar cls (.finite D)) = .ok (D : ℤ) := by
    have hnotmax : ¬ (maxDelayLen : ℤ) < (D : ℤ) := by omega
    simp [validateDelayLen, numScalar, normalizeDims, stripTrailingOnes, hcls,
      MatlabAtom.isReal, hnotmax, doubleRound_exact (D : ℤ) hle53]
  have hd : ∃ L, D = L + 2 := ⟨D - 2, by omega⟩
  obtain ⟨L, rfl⟩ := hd
  refine ⟨hval, doubleRound_exact _ hle53', by omega, ?_, ?_, ?_⟩
  · exact (split_topology L async).1
  · simpa using (split_topology L async).2.1
  · exact sr_parameters async (L + 1)

/-! ### Exact MATLAB `isequal`, `isequaln`, UTF-16, Shapes, `get_var`, and `same_state` (CASPER-006) -/

theorem init_defaults_exact :
    initDefaults = [("DelayLen", numDouble 1), ("async", charVec "off"),
      ("block_version", numDouble 1)] := rfl

theorem saved_mask_args_exact :
    savedMaskArgs = [("DelayLen", numDouble (-1)), ("async", charVec "off")] := rfl

theorem getVar_first_key (pre post : MaskArgs) (name : String) (v : MatlabValue)
    (h : name ∉ pre.map Prod.fst) :
    getVar name (pre ++ (name, v) :: post) = v := by
  have hlook : lookupFirstKey name (pre ++ (name, v) :: post) = some v := by
    induction pre with
    | nil => simp [lookupFirstKey]
    | cons p ps ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [lookupFirstKey, beq_eq_false_iff_ne.mpr (Ne.symm h.1), ih h.2]
  simp [getVar, hlook]

theorem getVar_fallback_default :
    getVar "DelayLen" [] = numDouble 1 ∧
    getVar "async" [] = charVec "off" ∧
    getVar "block_version" [] = numDouble 1 ∧
    getVar "missing_key" [] = numScalar .double .nan :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rawGetVar_ignores_value_slot :
    rawGetVar "DelayLen" [charVec "other", charVec "DelayLen", charVec "DelayLen", numDouble 5] =
      some (numDouble 5) ∧
    rawGetVar "DelayLen" [cellVec [charVec "DelayLen"], numDouble 5] = none ∧
    rawGetVar "DelayLen" [cellVec [cellVec [charVec "DelayLen"]], numDouble 5] = none ∧
    rawGetVar "DelayLen" [strScalar "DelayLen", numDouble 5] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem utf16_boundaries :
    utf16Char (Char.ofNat 0) = [0] ∧
    utf16Char (Char.ofNat 3) = [3] ∧
    utf16Char (Char.ofNat 65535) = [65535] ∧
    utf16Char (Char.ofNat 65536) = [55296, 56320] ∧
    utf16Char (Char.ofNat 1114111) = [56319, 57343] := by
  decide

theorem utf16_roundtrip (c : Char) :
    decodeUtf16Char (utf16Char c) = c.toNat := by
  unfold utf16Char
  dsimp only
  split
  · rfl
  · rename_i h
    change 0x10000 + (0xD800 + (c.toNat - 0x10000) / 1024 - 0xD800) * 1024 +
        (0xDC00 + (c.toNat - 0x10000) % 1024 - 0xDC00) = c.toNat
    omega

theorem utf16_case_sensitive :
    utf16Units "on" ≠ utf16Units "ON" ∧
    utf16Units "off" ≠ utf16Units "OFF" ∧
    matlabIsequaln (charVec "on") (charVec "ON") = false := by
  decide

theorem normalizeDims_contract :
    normalizeDims [] = [0, 0] ∧
    normalizeDims [0] = [1, 0] ∧
    normalizeDims [3] = [1, 3] ∧
    normalizeDims [0, 0] = [0, 0] ∧
    normalizeDims [1, 0] = [1, 0] ∧
    normalizeDims [0, 1] = [0, 1] ∧
    normalizeDims [0, 2, 0] = [0, 2, 0] ∧
    normalizeDims [1, 1, 1] = [1, 1] ∧
    normalizeDims [2, 1, 1] = [2, 1] ∧
    normalizeDims [1, 2, 1] = [1, 2] ∧
    normalizeDims [0, 0, 1] = [0, 0] ∧
    normalizeDims [1, 0, 1] = [1, 0] ∧
    normalizeDims [0, 1, 1] = [0, 1] ∧
    normalizeDims [0, 0] ≠ normalizeDims [1, 0] ∧
    normalizeDims [0, 0] ≠ normalizeDims [0, 1] ∧
    normalizeDims [1, 0] ≠ normalizeDims [0, 1] ∧
    normalizeDims [1, 2] ≠ normalizeDims [2, 1] := by
  decide

/-- Cross-class `isequal(v, 3)` used by `same_state.m` for `state_snapshot_version`:
accepts all 10 numeric classes at value 3 (including `complex(3,0)`) and UTF-16 `char(3)`,
and rejects `logical`, `'3'` (UTF-16 51), `"3"`, `NaN`, `±Inf`, `complex(3, NaN)`,
`complex(3, 1)`, non-scalars, and cells. -/
theorem isequal_version3_all_classes :
    (∀ c : NumericClass, c ≠ .logical →
      matlabIsequal (numScalar c (.finite 3)) (numDouble 3) = true) ∧
    matlabIsequal (numScalar .double (.finite 3) (.finite 0) true) (numDouble 3) = true ∧
    matlabIsequal (.charArr [1, 1] [3]) (numDouble 3) = true ∧
    matlabIsequal (boolScalar true) (numDouble 3) = false ∧
    matlabIsequal (boolScalar false) (numDouble 3) = false ∧
    matlabIsequal (charVec "3") (numDouble 3) = false ∧
    matlabIsequal (strScalar "3") (numDouble 3) = false ∧
    matlabIsequal (numScalar .double .nan) (numDouble 3) = false ∧
    matlabIsequal (numScalar .double .posInf) (numDouble 3) = false ∧
    matlabIsequal (numScalar .double .negInf) (numDouble 3) = false ∧
    matlabIsequal (numScalar .double (.finite 3) .nan true) (numDouble 3) = false ∧
    matlabIsequal (numScalar .double (.finite 3) (.finite 1) true) (numDouble 3) = false ∧
    matlabIsequal (.num .double [1, 2] [⟨.finite 3, .finite 0, false⟩, ⟨.finite 3, .finite 0, false⟩])
      (numDouble 3) = false ∧
    matlabIsequal (cellVec [numDouble 3]) (numDouble 3) = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro c _
  cases c <;> decide

/-- Exact MATLAB `isequal` vs `isequaln` on `±∞`, `NaN`, separate real/imag `NaN`,
and string `<missing>`. -/
theorem isequaln_complex_nan_and_inf :
    matlabIsequal (numScalar .double .nan) (numScalar .double .nan) = false ∧
    matlabIsequaln (numScalar .double .nan) (numScalar .double .nan) = true ∧
    matlabIsequaln (numScalar .double (.finite 1) .nan true)
      (numScalar .double (.finite 1) .nan true) = true ∧
    matlabIsequaln (numScalar .double (.finite 1) .nan true)
      (numScalar .double (.finite 2) .nan true) = false ∧
    matlabIsequaln (numScalar .double (.finite 1) .nan true)
      (numScalar .double .nan (.finite 1) true) = false ∧
    matlabIsequaln (numScalar .double (.finite 1) .nan true)
      (numScalar .double .nan) = false ∧
    matlabIsequal (numScalar .double (.finite 1) .nan true)
      (numScalar .double (.finite 1) .nan true) = false ∧
    matlabIsequal (numScalar .double .posInf) (numScalar .double .posInf) = true ∧
    matlabIsequal (numScalar .double .negInf) (numScalar .double .negInf) = true ∧
    matlabIsequal (numScalar .double .posInf) (numScalar .double .negInf) = false ∧
    matlabIsequaln (numScalar .double .posInf) (numScalar .double .negInf) = false ∧
    matlabIsequal (.strArr [1, 1] [none]) (.strArr [1, 1] [none]) = false ∧
    matlabIsequaln (.strArr [1, 1] [none]) (.strArr [1, 1] [none]) = true := by
  decide

theorem NumericClass.className_inj {c d : NumericClass}
    (h : c.className = d.className) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

/-- `same_values` is strictly class-exact and shape-exact across all 11 numeric/logical
classes, `char`, `string`, empty shapes, and recursive `cell` entries, while using
`isequaln` on matching-class leaves. -/
theorem sameValues_class_and_shape_strict :
    (∀ c d : NumericClass, c ≠ d →
      sameValues (numScalar c (.finite 1)) (numScalar d (.finite 1)) = false) ∧
    sameValues (numDouble 1) (.charArr [1, 1] [1]) = false ∧
    sameValues (charVec "on") (strScalar "on") = false ∧
    sameValues (.num .double [0, 0] []) (.num .double [1, 0] []) = false ∧
    sameValues (.num .double [0, 0] []) (.num .double [0, 1] []) = false ∧
    sameValues (.num .double [1, 0] []) (.num .double [0, 1] []) = false ∧
    sameValues (.num .double [1, 2] [⟨.finite 1, .finite 0, false⟩, ⟨.finite 2, .finite 0, false⟩])
      (.num .double [2, 1] [⟨.finite 1, .finite 0, false⟩, ⟨.finite 2, .finite 0, false⟩]) = false ∧
    sameValues (cellVec [numDouble 1]) (cellVec [numScalar .single (.finite 1)]) = false ∧
    sameValues (.cellArr [0, 0] []) (.cellArr [1, 0] []) = false ∧
    sameValues (.cellArr [1, 2] [numDouble 1, numDouble 2])
      (.cellArr [2, 1] [numDouble 1, numDouble 2]) = false ∧
    sameValues (numScalar .double (.finite 1) .nan true)
      (numScalar .double (.finite 1) .nan true) = true ∧
    sameValues (numScalar .double (.finite 1) .nan true)
      (numScalar .double (.finite 2) .nan true) = false ∧
    sameValues (.num .double [1, 1, 1] [⟨.finite 5, .finite 0, false⟩])
      (numDouble 5) = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro c d hcd
  have hne : c.className ≠ d.className := fun h => hcd (NumericClass.className_inj h)
  simp [sameValues, numScalar, matlabClass, bne_iff_ne, hne]

theorem sameState_iff (hash : HashFn) (ud : CacheState) (args : MaskArgs) :
    sameStateCheck hash ud args = true ↔
      ∃ v h snap, ud.version = some v ∧ ud.state = some h ∧ ud.snapshot = some snap ∧
        matlabIsequal v (numDouble 3) = true ∧ h = hash (stateKeyCell args) ∧
        sameValues snap (stateKeyCell args) = true := by
  cases hv : ud.version <;> cases hs : ud.state <;> cases hsn : ud.snapshot <;>
    simp [sameStateCheck, hv, hs, hsn, and_assoc]
  tauto

/-- CASPER-006 positive contract: even under an arbitrary 27-bit hash collision
(for ANY hash function, including a constant hash), a snapshot difference forces a miss. -/
theorem collision_miss (hash : HashFn) (ud : CacheState) (args : MaskArgs)
    (hdiff : ∀ snap, ud.snapshot = some snap → sameValues snap (stateKeyCell args) = false) :
    sameStateCheck hash ud args = false := by
  cases hv : ud.version <;> cases hs : ud.state <;> cases hsn : ud.snapshot
  all_goals simp [sameStateCheck, hv, hs, hsn]
  rename_i snap
  simp [hdiff snap hsn]

theorem sameValues_refl_atomList (xs : List MatlabAtom) : atomListEq true xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hre : scalarEq true x.re x.re = true := by cases x.re <;> simp [scalarEq]
    have him : scalarEq true x.im x.im = true := by cases x.im <;> simp [scalarEq]
    simp [atomListEq, atomEq, hre, him, ih]

theorem sameValues_refl_strList (xs : List (Option String)) : strListEq true xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [strListEq, strOptEq, ih]

theorem sameValues_refl : ∀ (v : MatlabValue), sameValues v v = true := by
  intro v
  match v with
  | .num cls dims vals =>
      simp [sameValues, matlabIsequaln, matlabEq, toNumericAtoms?, sameValues_refl_atomList]
  | .charArr dims units =>
      simp [sameValues, matlabIsequaln, matlabEq, toNumericAtoms?, sameValues_refl_atomList]
  | .strArr dims vals =>
      simp [sameValues, matlabIsequaln, matlabEq, toNumericAtoms?, sameValues_refl_strList]
  | .other cls dims tag =>
      simp [sameValues, matlabIsequaln, matlabEq, toNumericAtoms?]
  | .cellArr dims vals =>
      simp only [sameValues, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hlist : ∀ xs : List MatlabValue, (∀ x ∈ xs, sameValues x x = true) →
          sameValuesList xs xs = true := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          simp [sameValuesList, hxs y (by simp), ih (fun z hz => hxs z (by simp [hz]))]
      exact hlist vals (fun x _ => sameValues_refl x)

/-- Model `save_state` hits on an identical call; library `save_state` always misses;
`invalidate_state` clears `state` while keeping `parameters` and forces a miss. -/
theorem saved_roundtrip_and_invalidate (hash : HashFn) (args : MaskArgs) :
    sameStateCheck hash (saveState hash false args) args = true ∧
    sameStateCheck hash (saveState hash true args) args = false ∧
    sameStateCheck hash (invalidateState (saveState hash false args)) args = false ∧
    (invalidateState (saveState hash false args)).parameters =
      (saveState hash false args).parameters := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sameStateCheck, saveState, sameValues_refl]
    decide
  · simp [sameStateCheck, saveState]
  · simp [sameStateCheck, invalidateState, saveState]
  · simp [invalidateState, saveState]

/-- A class change in `DelayLen` (e.g. `double(1)` vs `int32(1)` vs `logical(true)`)
misses `same_state` even under a colliding hash function. -/
theorem typed_snapshot_miss (hash : HashFn) (c d : NumericClass) (hcd : c ≠ d) :
    sameStateCheck hash (saveState hash false [("DelayLen", numScalar c (.finite 1)),
      ("async", charVec "off")]) [("DelayLen", numScalar d (.finite 1)),
      ("async", charVec "off")] = false := by
  apply collision_miss
  intro snap hsnap
  simp only [saveState, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsnap
  subst hsnap
  have hne : c.className ≠ d.className := fun h => hcd (NumericClass.className_inj h)
  have hsub : sameValues (numScalar c (.finite 1)) (numScalar d (.finite 1)) = false := by
    simp [sameValues, numScalar, matlabClass, bne_iff_ne, hne]
  simp [stateKeyCell, cellVec, sameValues, sameValuesList, hsub]

/-- Exact field disclosure for `saveState` (model vs library) and `legacyUserData115`. -/
theorem saveState_and_legacy_fields_exact (hash : HashFn) (args : MaskArgs) :
    (saveState hash true args).version = none ∧
    (saveState hash true args).state = none ∧
    (saveState hash true args).snapshot = none ∧
    (saveState hash true args).persistent = true ∧
    (saveState hash false args).version = some (numDouble 3) ∧
    (saveState hash false args).state = some (hash (stateKeyCell args)) ∧
    (saveState hash false args).snapshot = some (stateKeyCell args) ∧
    (saveState hash false args).persistent = true ∧
    legacyUserData115.version = none ∧
    legacyUserData115.state = some 98542415 ∧
    legacyUserData115.snapshot = none ∧
    legacyUserData115.persistent = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The saved `UserData_115.mxarray` in `casper_library_delays.slx` (legacy hash
`98542415`, no v3 snapshot) always misses `same_state` and forces a redraw. -/
theorem legacy_userdata_115_miss (hash : HashFn) (args : MaskArgs) :
    sameStateCheck hash legacyUserData115 args = false := by
  simp [sameStateCheck, legacyUserData115]

/-! ### Exact `strcmp`, `reuse_block`, Short-Circuit Child Errors, and Callback Order -/

/-- Exact scalar-cell, string, and char semantics of `if strcmp(async, 'on')`. -/
theorem strcmpOn_exact :
    strcmpOn (charVec "on") = true ∧
    strcmpOn (charVec "off") = false ∧
    strcmpOn (charVec "ON") = false ∧
    strcmpOn (charVec "") = false ∧
    strcmpOn (.charArr [2, 2] (utf16Units "on" ++ utf16Units "on")) = false ∧
    strcmpOn (strScalar "on") = true ∧
    strcmpOn (.strArr [1, 2] [some "on", some "on"]) = true ∧
    strcmpOn (.strArr [1, 2] [some "on", some "off"]) = false ∧
    strcmpOn (.strArr [0, 0] []) = false ∧
    strcmpOn (.strArr [1, 1] [none]) = false ∧
    strcmpOn (cellVec [charVec "on"]) = true ∧
    strcmpOn (cellVec [charVec "on", charVec "on"]) = true ∧
    strcmpOn (cellVec [charVec "on", charVec "off"]) = false ∧
    strcmpOn (cellVec [charVec "ON"]) = false ∧
    strcmpOn (cellVec [cellVec [charVec "on"]]) = false ∧
    strcmpOn (cellVec [cellVec [charVec "on"], charVec "on"]) = false ∧
    strcmpOn (cellVec []) = false ∧
    strcmpOn (cellVec [strScalar "on"]) = false ∧
    strcmpOn (numDouble 1) = false := by
  decide

/-- `reuse_block` on a matching `refblk` (case-insensitive `strcmpi`) updates explicit
parameters and preserves all omitted pre-existing parameters; a mismatched `refblk`
replaces the block fresh and drops stale omitted parameters. -/
theorem reuse_block_preserves_omitted_params :
    let existingFF : DiagramBlock :=
      ⟨"delay_ff", "xbsIndex_r4/delay", [0, 0, 10, 10],
       [("reg_retiming", "on"), ("SampleTime", "2"), ("en", "off"), ("latency", "5")]⟩
    let reused := applyReuse [existingFF] "delay_ff" "xbsIndex_r4/Delay"
      [80, 22, 125, 68] [("en", "on"), ("latency", "1")]
    let existingWrong : DiagramBlock :=
      ⟨"delay_ff", "built-in/Gain", [0, 0, 10, 10], [("Gain", "2"), ("SampleTime", "2")]⟩
    let replaced := applyReuse [existingWrong] "delay_ff" "xbsIndex_r4/Delay"
      [80, 22, 125, 68] [("en", "on"), ("latency", "1")]
    reused = [⟨"delay_ff", "xbsIndex_r4/delay", [80, 22, 125, 68],
      [("reg_retiming", "on"), ("SampleTime", "2"), ("en", "on"), ("latency", "1")]⟩] ∧
    replaced = [⟨"delay_ff", "xbsIndex_r4/Delay", [80, 22, 125, 68],
      [("en", "on"), ("latency", "1")]⟩] := by
  decide

/-- Callback order step 1: wrong `MaskType` rejects immediately with zero edits. -/
theorem callback_order_wrong_mask (hash : HashFn) (isLib : Bool) (mask : String)
    (hmask : mask ≠ "delay_srl") (oldD : Diagram) (oldC : CacheState) (args : MaskArgs) :
    initializeBlock hash isLib mask oldD oldC args = ⟨.maskMismatch, oldD, oldC, []⟩ := by
  simp [initializeBlock, bne_iff_ne, hmask]

/-- Callback order step 2: invalid `DelayLen` (including `> maxDelayLen`, fractional,
complex including `complex(2,0)`, `NaN`, `±Inf`, non-scalar, non-numeric) rejects BEFORE
`same_state`, `munge_block`, `UserData = []`, and `delete_lines`, preserving the prior
diagram and cache untouched even if `oldC` would have matched. -/
theorem callback_order_invalid_before_cache (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) (args : MaskArgs) (msg : String)
    (hbad : validateDelayLen (getVar "DelayLen" args) = .error msg) :
    initializeBlock hash isLib "delay_srl" oldD oldC args =
      ⟨.validationError msg, oldD, oldC, []⟩ := by
  simp [initializeBlock, hbad]

theorem invalid_delaylen_witnesses_preserve_state (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) :
    let run := fun v => (initializeBlock hash isLib "delay_srl" oldD oldC
      [("DelayLen", v), ("async", charVec "off")])
    (run (numDouble ((maxDelayLen : ℤ) + 1))).diagram = oldD ∧
    (run (numDouble ((maxDelayLen : ℤ) + 1))).trace = [] ∧
    (run (numScalar .double (.finite (1/2)))).status = .validationError nonintegralDelayLenError ∧
    (run (numScalar .double (.finite 2) (.finite 0) true)).status =
      .validationError nonrealDelayLenError ∧
    (run (numScalar .double .nan)).status = .validationError nonfiniteDelayLenError ∧
    (run (numScalar .double .negInf)).status = .validationError nonfiniteDelayLenError ∧
    (run (.num .logical [1, 2] [⟨.finite 1, .finite 0, false⟩, ⟨.finite 0, .finite 0, false⟩])).status =
      .validationError nonscalarDelayLenError ∧
    (run (charVec "1")).status = .validationError nonnumericDelayLenError := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [initializeBlock, getVar, lookupFirstKey, validateDelayLen, numDouble,
    numScalar, charVec, normalizeDims, stripTrailingOnes, MatlabAtom.isReal, maxDelayLen]

/-- Callback order step 3: `same_state` checks empty evaluated `DelayLen` (e.g. a second
duplicate empty `DelayLen` pair in `varargin`) via `eval_param`/`slResolve` before hitting. -/
theorem callback_order_empty_param_error (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) :
    let args : MaskArgs :=
      [("DelayLen", numDouble 1), ("DelayLen", .num .double [0, 0] []), ("async", charVec "off")]
    initializeBlock hash isLib "delay_srl" oldD oldC args true (.ok (numDouble 1)) =
      ⟨.emptyParamError "casper:emptyMaskParamError", oldD, oldC, []⟩ ∧
    initializeBlock hash isLib "delay_srl" oldD oldC args true (.error "slResolve failed") =
      ⟨.emptyParamError "slResolve failed", oldD, oldC, []⟩ := by
  simp [initializeBlock, getVar, lookupFirstKey, validateDelayLen, numDouble, numScalar,
    normalizeDims, stripTrailingOnes, MatlabAtom.isReal, doubleRound, doubleMagnitude,
    maxDelayLen, checkEmptyEvaluated, isEmptyValue, matlabSize]

/-- Callback order step 4: on a valid `DelayLen` and matching v3 cache, `same_state`
returns immediately with zero diagram edits and unchanged cache. -/
theorem callback_order_cache_hit (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) (args : MaskArgs) (d : ℤ)
    (hval : validateDelayLen (getVar "DelayLen" args) = .ok d)
    (hhit : sameStateCheck hash oldC args = true) :
    initializeBlock hash isLib "delay_srl" oldD oldC args = ⟨.cacheHit, oldD, oldC, []⟩ := by
  simp [initializeBlock, hval, checkEmptyEvaluated, hhit]

theorem validateDelayLen_bool (b : Bool) :
    validateDelayLen (boolScalar b) = .ok (if b then 1 else 0) := by
  cases b <;> rfl

theorem validateDelayLen_logical_only_01 :
    validateDelayLen (boolScalar false) = .ok 0 ∧
    validateDelayLen (boolScalar true) = .ok 1 ∧
    validateDelayLen (numScalar .logical (.finite 2)) = .error nonintegralDelayLenError :=
  ⟨rfl, rfl, rfl⟩

/-- Scalar `logical` values convert to `double` (`false → 0`, `true → 1`) for drawing
while preserving the original `logical` class in `save_state`. -/
theorem logical_delaylen_conversion (hash : HashFn) (oldD : Diagram) :
    let rFalse := initializeBlock hash false "delay_srl" oldD emptyCache
      [("DelayLen", boolScalar false), ("async", charVec "off")]
    let rTrue := initializeBlock hash false "delay_srl" oldD emptyCache
      [("DelayLen", boolScalar true), ("async", charVec "off")]
    rFalse.status = .redrawnActive 0 false ∧
    rTrue.status = .redrawnActive 1 false ∧
    sameStateCheck hash rTrue.cache [("DelayLen", boolScalar true), ("async", charVec "off")] = true ∧
    sameStateCheck hash rTrue.cache [("DelayLen", numDouble 1), ("async", charVec "off")] = false := by
  have h1 : sameValues (stateKeyCell [("DelayLen", boolScalar true), ("async", charVec "off")])
      (stateKeyCell [("DelayLen", numDouble 1), ("async", charVec "off")]) = false := by decide
  have h2 : sameValues (stateKeyCell [("DelayLen", boolScalar true), ("async", charVec "off")])
      (stateKeyCell [("DelayLen", boolScalar true), ("async", charVec "off")]) = true :=
    sameValues_refl _
  have hvF : validateDelayLen (boolScalar false) = .ok 0 := validateDelayLen_bool false
  have hvT : validateDelayLen (boolScalar true) = .ok 1 := validateDelayLen_bool true
  have hst : strcmpOn (charVec "off") = false := by decide
  have hcb : childEnCheckbox? (charVec "off") = some false := by decide
  have hrT_cache : (initializeBlock hash false "delay_srl" oldD emptyCache
      [("DelayLen", boolScalar true), ("async", charVec "off")]).cache =
      saveState hash false [("DelayLen", boolScalar true), ("async", charVec "off")] := by
    simp [initializeBlock, getVar, lookupFirstKey, hvT, checkEmptyEvaluated, sameStateCheck,
      emptyCache, hst, hcb, reuseOrFail, addWireStep]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [initializeBlock, getVar, lookupFirstKey, hvF, checkEmptyEvaluated, sameStateCheck,
      emptyCache, hst, reuseOrFail, addWireStep]
  · simp [initializeBlock, getVar, lookupFirstKey, hvT, checkEmptyEvaluated, sameStateCheck,
      emptyCache, hst, hcb, reuseOrFail, addWireStep]
  · rw [hrT_cache]
    exact (saved_roundtrip_and_invalidate hash _).1
  · rw [hrT_cache]
    simp [sameStateCheck, saveState, h1]

/-- Scalar-cell `strcmp`: `async = {'on'}` succeeds at `DelayLen = 0` (drawing enabled
bypass with `in` Port 1, `en` Port 2, `arnold`, `out` Port 1), and short-circuits on
`delay_ff` at `DelayLen ≥ 1` before `delay_sr`, `out`, `clean_blocks`, or `save_state`,
clearing any pre-existing `oldC` cache state to `emptyCache`. -/
theorem scalar_cell_async_contract (hash : HashFn) (oldD : Diagram) (oldC : CacheState)
    (hmiss0 : sameStateCheck hash oldC
      [("DelayLen", numDouble 0), ("async", cellVec [charVec "on"])] = false)
    (hmiss2 : sameStateCheck hash oldC
      [("DelayLen", numDouble 2), ("async", cellVec [charVec "on"])] = false) :
    let args0 : MaskArgs := [("DelayLen", numDouble 0), ("async", cellVec [charVec "on"])]
    let args2 : MaskArgs := [("DelayLen", numDouble 2), ("async", cellVec [charVec "on"])]
    let r0 := initializeBlock hash false "delay_srl" oldD oldC args0
    let r2 := initializeBlock hash false "delay_srl" oldD oldC args2
    r0.status = .redrawnActive 0 true ∧
    r0.diagram.wires = [⟨"en", 1, "arnold", 1⟩, ⟨"in", 1, "out", 1⟩] ∧
    r2.status = .childError "delay_ff" "delay_srl: invalid async value for delay_ff" ∧
    r2.cache = emptyCache ∧
    sameStateCheck hash r2.cache args2 = false ∧
    (.cleanBlocks ∉ r2.trace) ∧ (.saveStateStep ∉ r2.trace) := by
  have hr0 : (initializeBlock hash false "delay_srl" oldD oldC
      [("DelayLen", numDouble 0), ("async", cellVec [charVec "on"])]).status =
      .redrawnActive 0 true ∧
    (initializeBlock hash false "delay_srl" oldD oldC
      [("DelayLen", numDouble 0), ("async", cellVec [charVec "on"])]).diagram.wires =
      [⟨"en", 1, "arnold", 1⟩, ⟨"in", 1, "out", 1⟩] := by
    simp only [initializeBlock, hmiss0]
    simp [getVar, lookupFirstKey, validateDelayLen, numDouble, numScalar,
      cellVec, charVec, normalizeDims, stripTrailingOnes, MatlabAtom.isReal, doubleRound,
      doubleMagnitude, maxDelayLen, checkEmptyEvaluated,
      strcmpOn, isCharOn, utf16Units, utf16Char, reuseOrFail, addWireStep, cleanDiagram]
  have hr2 : (initializeBlock hash false "delay_srl" oldD oldC
      [("DelayLen", numDouble 2), ("async", cellVec [charVec "on"])]).status =
      .childError "delay_ff" "delay_srl: invalid async value for delay_ff" ∧
    (initializeBlock hash false "delay_srl" oldD oldC
      [("DelayLen", numDouble 2), ("async", cellVec [charVec "on"])]).cache = emptyCache ∧
    (initializeBlock hash false "delay_srl" oldD oldC
      [("DelayLen", numDouble 2), ("async", cellVec [charVec "on"])]).trace =
      [.munge, .clearUserData, .deleteLines,
       .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")],
       .reuse "en" "built-in/Inport" [25, 92, 55, 108] [("Port", "2")]] := by
    simp only [initializeBlock, hmiss2]
    simp [getVar, lookupFirstKey, validateDelayLen, numDouble, numScalar,
      cellVec, charVec, normalizeDims, stripTrailingOnes, MatlabAtom.isReal, doubleRound,
      doubleMagnitude, maxDelayLen, checkEmptyEvaluated, emptyCache,
      invalidateState, strcmpOn, isCharOn, childEnCheckbox?, utf16Units, utf16Char, reuseOrFail]
  refine ⟨hr0.1, hr0.2, hr2.1, hr2.2.1, ?_, ?_, ?_⟩
  · rw [hr2.2.1]; rfl
  · rw [hr2.2.2]; decide
  · rw [hr2.2.2]; decide

/-- Short-circuit child errors on every child-creation exit (`in`, `en`, `arnold`,
`delay_ff`, `delay_sr`, and `out`): halt immediately before subsequent children,
`clean_blocks`, and `save_state`, clearing any pre-existing `oldC` cache state to
`emptyCache` so a subsequent retry misses `same_state`. -/
theorem child_error_short_circuits (hash : HashFn) (oldD : Diagram) (oldC : CacheState)
    (hmiss : sameStateCheck hash oldC [("DelayLen", numDouble 3), ("async", charVec "on")] = false)
    (hmiss0 : sameStateCheck hash oldC [("DelayLen", numDouble 0), ("async", charVec "on")] = false) :
    let args : MaskArgs := [("DelayLen", numDouble 3), ("async", charVec "on")]
    let args0 : MaskArgs := [("DelayLen", numDouble 0), ("async", charVec "on")]
    let rIn := initializeBlock hash false "delay_srl" oldD oldC args
      false (.ok (numDouble 0)) (.onBlock "in" "host in error")
    let rEn := initializeBlock hash false "delay_srl" oldD oldC args
      false (.ok (numDouble 0)) (.onBlock "en" "host en error")
    let rArn := initializeBlock hash false "delay_srl" oldD oldC args0
      false (.ok (numDouble 0)) (.onBlock "arnold" "host arnold error")
    let rFf := initializeBlock hash false "delay_srl" oldD oldC args
      false (.ok (numDouble 0)) (.onBlock "delay_ff" "host ff error")
    let rSr := initializeBlock hash false "delay_srl" oldD oldC args
      false (.ok (numDouble 0)) (.onBlock "delay_sr" "host sr error")
    let rOut := initializeBlock hash false "delay_srl" oldD oldC args
      false (.ok (numDouble 0)) (.onBlock "out" "host out error")
    (rIn.status = .childError "in" "host in error" ∧
      rIn.cache = emptyCache ∧ sameStateCheck hash rIn.cache args = false ∧
      rIn.trace = [.munge, .clearUserData, .deleteLines]) ∧
    (rEn.status = .childError "en" "host en error" ∧
      rEn.cache = emptyCache ∧ sameStateCheck hash rEn.cache args = false ∧
      rEn.trace = [.munge, .clearUserData, .deleteLines,
        .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")]]) ∧
    (rArn.status = .childError "arnold" "host arnold error" ∧
      rArn.cache = emptyCache ∧ sameStateCheck hash rArn.cache args0 = false ∧
      rArn.trace = [.munge, .clearUserData, .deleteLines,
        .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")],
        .reuse "en" "built-in/Inport" [25, 92, 55, 108] [("Port", "2")]]) ∧
    (rFf.status = .childError "delay_ff" "host ff error" ∧
      rFf.cache = emptyCache ∧ sameStateCheck hash rFf.cache args = false ∧
      rFf.trace = [.munge, .clearUserData, .deleteLines,
        .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")],
        .reuse "en" "built-in/Inport" [25, 92, 55, 108] [("Port", "2")]]) ∧
    (rSr.status = .childError "delay_sr" "host sr error" ∧
      rSr.cache = emptyCache ∧ sameStateCheck hash rSr.cache args = false ∧
      rSr.trace = [.munge, .clearUserData, .deleteLines,
        .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")],
        .reuse "en" "built-in/Inport" [25, 92, 55, 108] [("Port", "2")],
        .reuse "delay_ff" "xbsIndex_r4/Delay" [80, 22, 125, 68] [("en", "on"), ("latency", "1")],
        .addLine "in" 1 "delay_ff" 1, .addLine "en" 1 "delay_ff" 2]) ∧
    (rOut.status = .childError "out" "host out error" ∧
      rOut.cache = emptyCache ∧ sameStateCheck hash rOut.cache args = false ∧
      rOut.trace = [.munge, .clearUserData, .deleteLines,
        .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")],
        .reuse "en" "built-in/Inport" [25, 92, 55, 108] [("Port", "2")],
        .reuse "delay_ff" "xbsIndex_r4/Delay" [80, 22, 125, 68] [("en", "on"), ("latency", "1")],
        .addLine "in" 1 "delay_ff" 1, .addLine "en" 1 "delay_ff" 2,
        .reuse "delay_sr" "xbsIndex_r4/Delay" [150, 22, 195, 68]
          [("en", "on"), ("latency", "2"), ("reg_retiming", "on")],
        .addLine "delay_ff" 1 "delay_sr" 1, .addLine "en" 1 "delay_sr" 2]) := by
  have hbase : ∀ (fault : ChildFault),
      initializeBlock hash false "delay_srl" oldD oldC
        [("DelayLen", numDouble 3), ("async", charVec "on")]
        false (.ok (numDouble 0)) fault =
      initializeBlock hash false "delay_srl" oldD emptyCache
        [("DelayLen", numDouble 3), ("async", charVec "on")]
        false (.ok (numDouble 0)) fault := by
    intro fault
    have hempty : sameStateCheck hash emptyCache
        [("DelayLen", numDouble 3), ("async", charVec "on")] = false := rfl
    have hval : validateDelayLen
        (getVar "DelayLen" [("DelayLen", numDouble 3), ("async", charVec "on")]) = .ok 3 := by
      decide
    have hchk : checkEmptyEvaluated [("DelayLen", numDouble 3), ("async", charVec "on")]
        false (.ok (numDouble 0)) = .ok () := rfl
    simp only [initializeBlock, hmiss, hempty, hval, hchk, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte]
  have hbase0 : ∀ (fault : ChildFault),
      initializeBlock hash false "delay_srl" oldD oldC
        [("DelayLen", numDouble 0), ("async", charVec "on")]
        false (.ok (numDouble 0)) fault =
      initializeBlock hash false "delay_srl" oldD emptyCache
        [("DelayLen", numDouble 0), ("async", charVec "on")]
        false (.ok (numDouble 0)) fault := by
    intro fault
    have hempty0 : sameStateCheck hash emptyCache
        [("DelayLen", numDouble 0), ("async", charVec "on")] = false := rfl
    have hval0 : validateDelayLen
        (getVar "DelayLen" [("DelayLen", numDouble 0), ("async", charVec "on")]) = .ok 0 := by
      decide
    have hchk0 : checkEmptyEvaluated [("DelayLen", numDouble 0), ("async", charVec "on")]
        false (.ok (numDouble 0)) = .ok () := rfl
    simp only [initializeBlock, hmiss0, hempty0, hval0, hchk0, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
  dsimp only
  rw [hbase (.onBlock "in" "host in error"),
      hbase (.onBlock "en" "host en error"),
      hbase0 (.onBlock "arnold" "host arnold error"),
      hbase (.onBlock "delay_ff" "host ff error"),
      hbase (.onBlock "delay_sr" "host sr error"),
      hbase (.onBlock "out" "host out error")]
  simp [initializeBlock, getVar, lookupFirstKey, validateDelayLen, numDouble, numScalar,
    charVec, normalizeDims, stripTrailingOnes, MatlabAtom.isReal, doubleRound,
    doubleMagnitude, maxDelayLen, checkEmptyEvaluated, sameStateCheck, emptyCache,
    invalidateState, strcmpOn, childEnCheckbox?, utf16Units, utf16Char, reuseOrFail,
    addWireStep, Prim.onOff]
  decide

/-- Concrete witness that a populated `saveState` cache (non-empty `UserData`) is cleared
to `emptyCache` when a subsequent redraw short-circuits on a child error. -/
theorem child_error_clears_populated_cache (hash : HashFn) (oldD : Diagram) :
    let prevArgs : MaskArgs := [("DelayLen", numDouble 5), ("async", charVec "off")]
    let populated : CacheState := saveState hash false prevArgs
    let args : MaskArgs := [("DelayLen", numDouble 3), ("async", charVec "on")]
    let rFf := initializeBlock hash false "delay_srl" oldD populated args
      false (.ok (numDouble 0)) (.onBlock "delay_ff" "host ff error")
    populated ≠ emptyCache ∧
    rFf.status = .childError "delay_ff" "host ff error" ∧
    rFf.cache = emptyCache ∧
    sameStateCheck hash rFf.cache args = false ∧
    sameStateCheck hash rFf.cache prevArgs = false := by
  have hne : saveState hash false [("DelayLen", numDouble 5), ("async", charVec "off")] ≠
      emptyCache := by
    simp [saveState, emptyCache]
  have hsv3 : sameValues
      (stateKeyCell [("DelayLen", numDouble 5), ("async", charVec "off")])
      (stateKeyCell [("DelayLen", numDouble 3), ("async", charVec "on")]) = false := by decide
  have hsv0 : sameValues
      (stateKeyCell [("DelayLen", numDouble 5), ("async", charVec "off")])
      (stateKeyCell [("DelayLen", numDouble 0), ("async", charVec "on")]) = false := by decide
  have hmiss : sameStateCheck hash
      (saveState hash false [("DelayLen", numDouble 5), ("async", charVec "off")])
      [("DelayLen", numDouble 3), ("async", charVec "on")] = false := by
    simp [sameStateCheck, saveState, hsv3]
  have hmiss0 : sameStateCheck hash
      (saveState hash false [("DelayLen", numDouble 5), ("async", charVec "off")])
      [("DelayLen", numDouble 0), ("async", charVec "on")] = false := by
    simp [sameStateCheck, saveState, hsv0]
  have hff := (child_error_short_circuits hash oldD
    (saveState hash false [("DelayLen", numDouble 5), ("async", charVec "off")])
    hmiss hmiss0).2.2.2.1
  refine ⟨hne, hff.1, hff.2.1, hff.2.2.1, ?_⟩
  rw [hff.2.1]; rfl

/-- Expected exact edit trace for a clean redraw of any legal configuration `D ∈ [0, maxDelayLen]`.
Directly specifies exact creation order (`in` Port 1 FIRST, `en` Port 2 SECOND — CASPER-419),
exact positions, exact `refblk` strings, exact child parameters (`delay_ff` omits `reg_retiming`,
`delay_sr` writes `reg_retiming = "on"` and exact decimal `toString (D - 1)` — CASPER-418),
exact wires, `clean_blocks`, and `save_state`. -/
def expectedRedrawTrace (D : ℕ) (async : Bool) : List InitStep :=
  let enStr := Prim.onOff async
  [.munge, .clearUserData, .deleteLines,
   .reuse "in" "built-in/Inport" [25, 38, 55, 52] [("Port", "1")]] ++
  (if async then
    [.reuse "en" "built-in/Inport" [25, 92, 55, 108] [("Port", "2")]] ++
    (if D = 0 then
      [.reuse "arnold" "built-in/Terminator" [80, 90, 100, 110] [],
       .addLine "en" 1 "arnold" 1]
    else [])
   else []) ++
  (if D > 0 then
    [.reuse "delay_ff" "xbsIndex_r4/Delay" [80, 22, 125, 68]
       [("en", enStr), ("latency", "1")],
     .addLine "in" 1 "delay_ff" 1] ++
    (if async then [.addLine "en" 1 "delay_ff" 2] else [])
   else []) ++
  (if D > 1 then
    [.reuse "delay_sr" "xbsIndex_r4/Delay" [150, 22, 195, 68]
       [("en", enStr), ("latency", toString (D - 1)), ("reg_retiming", "on")],
     .addLine "delay_ff" 1 "delay_sr" 1] ++
    (if async then [.addLine "en" 1 "delay_sr" 2] else [])
   else []) ++
  [.reuse "out" "built-in/Outport" [220, 38, 250, 52] [("Port", "1")],
   .addLine (if D = 0 then "in" else if D = 1 then "delay_ff" else "delay_sr") 1 "out" 1,
   .cleanBlocks, .saveStateStep]

/-- Complete source-exact redraw theorem (CASPER-006, CASPER-418, CASPER-419):
for every legal `0 ≤ D ≤ maxDelayLen`, both `async` modes, and any cache miss,
`initializeBlock` executes `expectedRedrawTrace D async` verbatim (with `in` Port 1 before
`en` Port 2 and exact `toString (D - 1)` latency on `delay_sr`), saves v3 state (or library
parameters), and projects to `active D async`. -/
theorem explicit_redraw_and_port_requests (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) (D : ℕ) (hmax : D ≤ maxDelayLen) (async : Bool)
    (hmiss : sameStateCheck hash oldC
      [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] = false) :
    let args : MaskArgs := [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))]
    let r := initializeBlock hash isLib "delay_srl" oldD oldC args
    r.status = .redrawnActive D async ∧
    r.trace = expectedRedrawTrace D async ∧
    r.cache = saveState hash isLib args ∧
    r.toNetlist? = some (active D async) := by
  have hle53 : (D : ℤ).natAbs ≤ 2 ^ 53 := by
    have : maxDelayLen = 2147483647 := rfl
    omega
  have hval : validateDelayLen (numDouble D) = .ok (D : ℤ) := by
    have hnotmax : ¬ (maxDelayLen : ℤ) < (D : ℤ) := by omega
    simp [validateDelayLen, numDouble, numScalar, normalizeDims, stripTrailingOnes,
      MatlabAtom.isReal, hnotmax, doubleRound_exact (D : ℤ) hle53]
  have hstrcmp : strcmpOn (charVec (Prim.onOff async)) = async := by
    cases async <;> decide
  have hcb : childEnCheckbox? (charVec (Prim.onOff async)) = some async := by
    cases async <;> decide
  have hnotneg : ¬ (D : ℤ) < 0 := by omega
  have hgetD : getVar "DelayLen" [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] =
      numDouble D := rfl
  have hgetA : getVar "async" [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] =
      charVec (Prim.onOff async) := rfl
  have hce : checkEmptyEvaluated [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))]
      false (.ok (numDouble 0)) = .ok () := by
    simp [checkEmptyEvaluated]
  dsimp only
  simp only [initializeBlock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hgetD, hgetA, hval, hce, hmiss, hnotneg, Int.toNat_natCast, hstrcmp, hcb,
    reuseOrFail, addWireStep]
  cases D with
  | zero =>
    cases async <;> simp [expectedRedrawTrace, InitResult.toNetlist?]
  | succ D =>
    cases D with
    | zero =>
      cases async <;> simp [expectedRedrawTrace, InitResult.toNetlist?]
    | succ L =>
      cases async <;> simp [expectedRedrawTrace, InitResult.toNetlist?]

/-- Negative `DelayLen` redraws to an empty cleaned diagram, saves state, and projects to `empty`. -/
theorem negative_redraw_contract (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) (d : ℤ) (hneg : d < 0) (asyncVal : MatlabValue)
    (hmiss : sameStateCheck hash oldC [("DelayLen", numDouble d), ("async", asyncVal)] = false) :
    let args : MaskArgs := [("DelayLen", numDouble d), ("async", asyncVal)]
    let r := initializeBlock hash isLib "delay_srl" oldD oldC args
    r.status = .redrawnEmpty ∧
    r.diagram = ⟨[], []⟩ ∧
    r.trace = [.munge, .clearUserData, .deleteLines, .cleanBlocks, .saveStateStep] ∧
    r.cache = saveState hash isLib args ∧
    r.toNetlist? = some empty := by
  have hnotmax : ¬ (maxDelayLen : ℤ) < d := by
    have : (0 : ℤ) ≤ maxDelayLen := by decide
    omega
  have hval : validateDelayLen (numDouble d) = .ok (doubleRound d) := by
    simp [validateDelayLen, numDouble, numScalar, normalizeDims, stripTrailingOnes,
      MatlabAtom.isReal, hnotmax]
  have hdneg : doubleRound d < 0 := doubleRound_neg d hneg
  simp [initializeBlock, getVar, lookupFirstKey, hval, checkEmptyEvaluated, hmiss,
    hdneg, cleanDiagram, InitResult.toNetlist?]

/-- Saved library mask arguments (`DelayLen = -1, async = 'off'`) on `legacyUserData115`
miss cache and redraw to the empty cleaned diagram. -/
theorem saved_library_first_redraw (hash : HashFn) (isLib : Bool) (oldD : Diagram) :
    let r := initializeBlock hash isLib "delay_srl" oldD legacyUserData115 savedMaskArgs
    r.status = .redrawnEmpty ∧
    r.diagram = ⟨[], []⟩ ∧
    r.cache = saveState hash isLib savedMaskArgs := by
  have h := negative_redraw_contract hash isLib oldD legacyUserData115 (-1) (by decide)
    (charVec "off") (legacy_userdata_115_miss hash savedMaskArgs)
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

/-- Direct fresh-diagram exact block & wire inventory for `D ∈ {0, 1, L+2}` starting from empty. -/
theorem fresh_diagram_inventory (hash : HashFn) (D : ℕ) (hmax : D ≤ maxDelayLen) (async : Bool) :
    let args : MaskArgs := [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))]
    let r := initializeBlock hash false "delay_srl" ⟨[], []⟩ emptyCache args
    r.diagram.blocks =
      [⟨"in", "built-in/Inport", [25, 38, 55, 52], [("Port", "1")]⟩] ++
      (if async then [⟨"en", "built-in/Inport", [25, 92, 55, 108], [("Port", "2")]⟩] else []) ++
      (if async ∧ D = 0 then [⟨"arnold", "built-in/Terminator", [80, 90, 100, 110], []⟩] else []) ++
      (if D > 0 then [⟨"delay_ff", "xbsIndex_r4/Delay", [80, 22, 125, 68],
        [("en", Prim.onOff async), ("latency", "1")]⟩] else []) ++
      (if D > 1 then [⟨"delay_sr", "xbsIndex_r4/Delay", [150, 22, 195, 68],
        [("en", Prim.onOff async), ("latency", toString (D - 1)), ("reg_retiming", "on")]⟩] else []) ++
      [⟨"out", "built-in/Outport", [220, 38, 250, 52], [("Port", "1")]⟩] ∧
    r.diagram.wires =
      (if async ∧ D = 0 then [⟨"en", 1, "arnold", 1⟩] else []) ++
      (if D > 0 then [⟨"in", 1, "delay_ff", 1⟩] ++
        (if async then [⟨"en", 1, "delay_ff", 2⟩] else []) else []) ++
      (if D > 1 then [⟨"delay_ff", 1, "delay_sr", 1⟩] ++
        (if async then [⟨"en", 1, "delay_sr", 2⟩] else []) else []) ++
      [⟨if D = 0 then "in" else if D = 1 then "delay_ff" else "delay_sr", 1, "out", 1⟩] := by
  have hle53 : (D : ℤ).natAbs ≤ 2 ^ 53 := by
    have : maxDelayLen = 2147483647 := rfl
    omega
  have hval : validateDelayLen (numDouble D) = .ok (D : ℤ) := by
    have hnotmax : ¬ (maxDelayLen : ℤ) < (D : ℤ) := by omega
    simp [validateDelayLen, numDouble, numScalar, normalizeDims, stripTrailingOnes,
      MatlabAtom.isReal, hnotmax, doubleRound_exact (D : ℤ) hle53]
  have hstrcmp : strcmpOn (charVec (Prim.onOff async)) = async := by
    cases async <;> decide
  have hcb : childEnCheckbox? (charVec (Prim.onOff async)) = some async := by
    cases async <;> decide
  have hnotneg : ¬ (D : ℤ) < 0 := by omega
  have hmiss : sameStateCheck hash emptyCache
      [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] = false := rfl
  have hgetD : getVar "DelayLen" [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] =
      numDouble D := rfl
  have hgetA : getVar "async" [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] =
      charVec (Prim.onOff async) := rfl
  have hce : checkEmptyEvaluated [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))]
      false (.ok (numDouble 0)) = .ok () := by
    simp [checkEmptyEvaluated]
  dsimp only
  simp only [initializeBlock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hgetD, hgetA, hval, hce, hmiss, hnotneg, Int.toNat_natCast, hstrcmp, hcb,
    reuseOrFail, addWireStep]
  cases D with
  | zero =>
    cases async <;> simp [applyReuse, cleanDiagram]
  | succ D =>
    cases D with
    | zero =>
      cases async <;> simp [applyReuse, cleanDiagram]
    | succ L =>
      cases async <;> simp [applyReuse, cleanDiagram]

end Casper.Blocks.DelaySrl
