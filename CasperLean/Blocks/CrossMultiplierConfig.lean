/-
Resolved integer configuration of casper_library_correlator/cross_multiplier.
Source: xzackli/mlib_devel m2025a, 6989d899ee09873333fdad1b6c182869bcfa027f,
cross_multiplier_init.m, bus_expand_init.m, bus_create_init.m, convert_of_init.m,
and correlator SLX SID71. Latency nonnegativity is an explicit model-domain
boundary after the source child guards.
-/
import CasperLean.Blocks.ConvertOfConfig

namespace Casper.Blocks.CrossMultiplier

abbrev Quantization := Casper.ConvertOfFamily.Quantization
abbrev Overflow := Casper.ConvertOfFamily.Overflow

/-- Exact primary function declaration and mask callback name (CASPER-412 fixed). -/
def functionDeclaration : String := "cross_multiplier_init"
def maskCallback : String := "cross_multiplier_init"

/-- Exact SID71 mask callback parameter order (matching cross_multiplier_init.m reads). -/
def maskParameterNames : List String :=
  ["streams", "aggregation", "bit_width_in", "binary_point_in",
   "bit_width_out", "binary_point_out", "mult_latency", "add_latency",
   "overflow", "quantisation", "conv_latency"]

/-- Mask defaults; the initializer itself sets only `drawing_version = 1` and
provides no fallback values for any of the eleven mask parameters. Integers
retain negative sizes, latencies and binary points before domain resolution. -/
structure Parameters where
  streams : Int := 0
  aggregation : Int := 2
  inputWidth : Int := 4
  inputPoint : Int := 3
  outputWidth : Int := 9
  outputPoint : Int := 6
  multLatency : Int := 2
  addLatency : Int := 1
  convLatency : Int := 0
  quantization : Quantization := .truncate
  overflow : Overflow := .wrap
  deriving DecidableEq, Repr

def maskDefaults : Parameters := {}
def initializerDefaults : List (String × String) := [("drawing_version", "1")]

/-- IEEE-754 `flintmax` (`2^53`), enforced by `bus_expand_init.m` on total bus width. -/
def maxBusBits : Nat := 9007199254740992

theorem maxBusBits_exact : maxBusBits = 2^53 := by decide

theorem function_declaration_matches_callback :
    functionDeclaration = maskCallback ∧
    functionDeclaration = "cross_multiplier_init" := ⟨rfl, rfl⟩

theorem mask_defaults_exact :
    maskDefaults = ⟨0, 2, 4, 3, 9, 6, 2, 1, 0, .truncate, .wrap⟩ := rfl

theorem mask_callback_names_exact :
    maskParameterNames =
      ["streams", "aggregation", "bit_width_in", "binary_point_in",
       "bit_width_out", "binary_point_out", "mult_latency", "add_latency",
       "overflow", "quantisation", "conv_latency"] := rfl

theorem initializer_defaults_exact :
    initializerDefaults = [("drawing_version", "1")] ∧
    ∀ k ∈ maskParameterNames, initializerDefaults.lookup k = none := by
  refine ⟨rfl, ?_⟩
  intro k hk
  simp only [maskParameterNames, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem no_initializer_fallbacks :
    ∀ k ∈ maskParameterNames, initializerDefaults.lookup k = none :=
  initializer_defaults_exact.2

/-- Natural resolved dimensions retain zero, including the cleared conversion
case. Legality is a separate predicate, so this is not an assumed contract. -/
structure Config where
  streams : Nat
  aggregation : Nat
  inputWidth : Nat
  inputPoint : Int
  outputWidth : Nat
  outputPoint : Int
  multLatency : Nat
  addLatency : Nat
  convLatency : Nat
  quantization : Quantization
  overflow : Overflow
  deriving DecidableEq, Repr

def Parameters.toConfig (p : Parameters) : Config where
  streams := p.streams.toNat
  aggregation := p.aggregation.toNat
  inputWidth := p.inputWidth.toNat
  inputPoint := p.inputPoint
  outputWidth := p.outputWidth.toNat
  outputPoint := p.outputPoint
  multLatency := p.multLatency.toNat
  addLatency := p.addLatency.toNat
  convLatency := p.convLatency.toNat
  quantization := p.quantization
  overflow := p.overflow

def sourceSyncLatency (p : Parameters) : Int :=
  p.multLatency + p.addLatency + 1 + p.convLatency

def Config.latency (c : Config) : Nat :=
  1 + c.multLatency + c.addLatency + c.convLatency

/-- Exact convert_of arguments, including the csp_latency mask alias. -/
def Config.convertConfig (c : Config) : Casper.ConvertOfFamily.Config where
  wi := (2*c.inputWidth+1 : Nat)
  bi := 2*c.inputPoint
  wo := c.outputWidth
  bo := c.outputPoint
  latency := c.convLatency
  quantization := c.quantization
  overflow := c.overflow

def Parameters.convertConfig (p : Parameters) : Casper.ConvertOfFamily.Config where
  wi := 2*p.inputWidth+1
  bi := 2*p.inputPoint
  wo := p.outputWidth
  bo := p.outputPoint
  latency := p.convLatency
  quantization := p.quantization
  overflow := p.overflow

theorem convertConfig_exact (c : Config) (p : Parameters) :
    c.convertConfig =
      ⟨(2*c.inputWidth+1 : Nat), 2*c.inputPoint, c.outputWidth, c.outputPoint,
       c.convLatency, c.quantization, c.overflow⟩ ∧
    p.convertConfig =
      ⟨2*p.inputWidth+1, 2*p.inputPoint, p.outputWidth, p.outputPoint,
       p.convLatency, p.quantization, p.overflow⟩ := ⟨rfl, rfl⟩

/-- A usable data branch at `6989d899e`: positive aggregation and widths,
bus expansion within `flintmax`, converter widths at most 4096, and nonnegative
binary points within their respective widths. With CASPER-212 fixed, all
fractional output formats (`outputPoint = outputWidth`) are admitted directly
without an extra detector-slice restriction. -/
def Config.Valid (c : Config) : Prop :=
  0 < c.aggregation ∧ 0 < c.inputWidth ∧ 2*c.inputWidth*c.aggregation ≤ maxBusBits ∧
  0 < c.outputWidth ∧ 2*c.inputWidth+1 ≤ 4096 ∧ c.outputWidth ≤ 4096 ∧
  0 ≤ c.inputPoint ∧ c.inputPoint ≤ c.inputWidth ∧
  0 ≤ c.outputPoint ∧ c.outputPoint ≤ c.outputWidth

instance (c : Config) : Decidable c.Valid := by
  unfold Config.Valid
  infer_instance

/-- Restated CASPER-212 contract: every valid cross_multiplier configuration
yields a productive convert_of child whose direct/rounded overflow detector
slices always stay within `[2, sourceWidth]`. -/
theorem conversion_productive (c : Config) (h : c.Valid) :
    Casper.ConvertOfFamily.Productive c.convertConfig ∧
    ((Casper.ConvertOfFamily.detector c.convertConfig = .direct ∨
      Casper.ConvertOfFamily.detector c.convertConfig = .rounded) →
      2 ≤ Casper.ConvertOfFamily.sliceCount c.convertConfig ∧
      Casper.ConvertOfFamily.sliceCount c.convertConfig ≤
        (Casper.ConvertOfFamily.sourceWidth c.convertConfig).toNat) := by
  rcases h with ⟨_, hi, _, ho, hwi, hwo, hbi0, hbi1, hbo0, hbo1⟩
  have hp : Casper.ConvertOfFamily.Productive c.convertConfig := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Config.convertConfig] <;> omega
  refine ⟨hp, fun hd => ?_⟩
  have hb := Casper.ConvertOfFamily.productive_slice_bound c.convertConfig hp hd
  exact ⟨hb.1, hb.2.1⟩

/-- Direct CASPER-212 positive contract for all-fractional output formats
(`outputPoint = outputWidth`): every valid all-fractional configuration is
productive, selects `.raw` iff `inputPoint = 0`, and keeps direct/rounded
detector slices in bounds. -/
theorem all_fractional_conversion (c : Config) (h : c.Valid) (ho : c.outputPoint = c.outputWidth) :
    Casper.ConvertOfFamily.Productive c.convertConfig ∧
    (Casper.ConvertOfFamily.detector c.convertConfig = .raw ↔ c.inputPoint = 0) ∧
    ((Casper.ConvertOfFamily.detector c.convertConfig = .direct ∨
      Casper.ConvertOfFamily.detector c.convertConfig = .rounded) →
      2 ≤ Casper.ConvertOfFamily.sliceCount c.convertConfig ∧
      Casper.ConvertOfFamily.sliceCount c.convertConfig ≤
        (Casper.ConvertOfFamily.sourceWidth c.convertConfig).toNat) := by
  have hp := (conversion_productive c h).1
  have haf := Casper.ConvertOfFamily.all_fractional c.convertConfig hp (by simpa [Config.convertConfig] using ho)
  refine ⟨hp, ?_, haf.2⟩
  rw [haf.1]
  simp [Config.convertConfig]

/-- Source-observable branch selection at `6989d899e`, in exact short-circuit
child-guard order (`bus_expand_init` at `unpack0`, then `convert_of_init` at
`cvrt0_0_0_real`). Output zero is a cleared convert_of child whose parent
`add_line` fails with missing ports. -/
inductive SourceClass
  | syncOnly | aggregationError | inputWidthError | busWidthOverflow
  | negativeOutputWidth | clearedConversion | formatWidthError
  | inputPointError | outputPointError | data
  deriving DecidableEq, Repr

def sourceClass (p : Parameters) : SourceClass :=
  if p.streams ≤ 0 then .syncOnly
  else if p.aggregation ≤ 0 then .aggregationError
  else if p.inputWidth ≤ 0 then .inputWidthError
  else if 2*p.inputWidth*p.aggregation > (maxBusBits : Int) then .busWidthOverflow
  else if p.outputWidth < 0 then .negativeOutputWidth
  else if p.outputWidth = 0 then .clearedConversion
  else if 2*p.inputWidth+1 > 4096 ∨ p.outputWidth > 4096 then .formatWidthError
  else if p.inputPoint < 0 ∨ p.inputWidth < p.inputPoint then .inputPointError
  else if p.outputPoint < 0 ∨ p.outputWidth < p.outputPoint then .outputPointError
  else .data

/-- Restated CASPER-212 partition: exhaustive 10-way partition matching the
exact `6989d899e` child validation order across `bus_expand_init` and
`convert_of_init`. -/
theorem source_partition (p : Parameters) :
    (p.streams ≤ 0 ∧ sourceClass p = .syncOnly) ∨
    (0 < p.streams ∧ p.aggregation ≤ 0 ∧ sourceClass p = .aggregationError) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ p.inputWidth ≤ 0 ∧
      sourceClass p = .inputWidthError) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      (maxBusBits : Int) < 2*p.inputWidth*p.aggregation ∧
      sourceClass p = .busWidthOverflow) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int) ∧
      p.outputWidth < 0 ∧ sourceClass p = .negativeOutputWidth) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int) ∧
      p.outputWidth = 0 ∧ sourceClass p = .clearedConversion) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int) ∧ 0 < p.outputWidth ∧
      (4096 < 2*p.inputWidth+1 ∨ 4096 < p.outputWidth) ∧
      sourceClass p = .formatWidthError) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int) ∧ 0 < p.outputWidth ∧
      2*p.inputWidth+1 ≤ 4096 ∧ p.outputWidth ≤ 4096 ∧
      (p.inputPoint < 0 ∨ p.inputWidth < p.inputPoint) ∧
      sourceClass p = .inputPointError) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int) ∧ 0 < p.outputWidth ∧
      2*p.inputWidth+1 ≤ 4096 ∧ p.outputWidth ≤ 4096 ∧
      0 ≤ p.inputPoint ∧ p.inputPoint ≤ p.inputWidth ∧
      (p.outputPoint < 0 ∨ p.outputWidth < p.outputPoint) ∧
      sourceClass p = .outputPointError) ∨
    (0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧
      2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int) ∧ 0 < p.outputWidth ∧
      2*p.inputWidth+1 ≤ 4096 ∧ p.outputWidth ≤ 4096 ∧
      0 ≤ p.inputPoint ∧ p.inputPoint ≤ p.inputWidth ∧
      0 ≤ p.outputPoint ∧ p.outputPoint ≤ p.outputWidth ∧
      sourceClass p = .data) := by
  by_cases hs : p.streams ≤ 0
  · exact Or.inl ⟨hs, by simp only [sourceClass, hs, ↓reduceIte]⟩
  · right; by_cases ha : p.aggregation ≤ 0
    · exact Or.inl ⟨by omega, ha, by simp only [sourceClass, hs, ha, ↓reduceIte]⟩
    · right; by_cases hi : p.inputWidth ≤ 0
      · exact Or.inl ⟨by omega, by omega, hi, by simp only [sourceClass, hs, ha, hi, ↓reduceIte]⟩
      · right; by_cases hbus : 2*p.inputWidth*p.aggregation > (maxBusBits : Int)
        · exact Or.inl ⟨by omega, by omega, by omega, hbus,
            by simp only [sourceClass, hs, ha, hi, hbus, ↓reduceIte]⟩
        · right; by_cases hon : p.outputWidth < 0
          · exact Or.inl ⟨by omega, by omega, by omega, by omega, hon,
              by simp only [sourceClass, hs, ha, hi, hbus, hon, ↓reduceIte]⟩
          · right; by_cases hoz : p.outputWidth = 0
            · exact Or.inl ⟨by omega, by omega, by omega, by omega, hoz,
                by simp only [sourceClass, hs, ha, hi, hbus, hon, ↓reduceIte]; simp only [hoz, ↓reduceIte]⟩
            · right; by_cases hfw : 2*p.inputWidth+1 > 4096 ∨ p.outputWidth > 4096
              · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, hfw,
                  by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, ↓reduceIte]⟩
              · right; by_cases hbp : p.inputPoint < 0 ∨ p.inputWidth < p.inputPoint
                · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega,
                    by omega, by omega, hbp,
                    by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, hbp, ↓reduceIte]⟩
                · right; by_cases hbo : p.outputPoint < 0 ∨ p.outputWidth < p.outputPoint
                  · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega,
                      by omega, by omega, by omega, by omega, hbo,
                      by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, hbp, hbo, ↓reduceIte]⟩
                  · exact Or.inr ⟨by omega, by omega, by omega, by omega, by omega,
                      by omega, by omega, by omega, by omega, by omega, by omega,
                      by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, hbp, hbo, ↓reduceIte]⟩

inductive Diagnostic
  | nonpositiveAggregation | nonpositiveInputWidth | busWidthOverflow
  | negativeOutputWidth | clearedConversion | formatWidthExceeded
  | invalidInputPoint | invalidOutputPoint | negativeDataLatency
  | negativeSyncLatency
  deriving DecidableEq, Repr

/-- Exact literal error strings raised by `bus_expand_init.m` and `convert_of_init.m` at `6989d899e`. -/
def Diagnostic.sourceMessage : Diagnostic → Option String
  | .busWidthOverflow => some "Total bus width exceeds the exact integer range for Slice offsets"
  | .formatWidthExceeded => some "Fixed-point widths must be at most 4096 bits."
  | _ => none

/-- Exact `validateattributes` function/argument pairs raised by children at `6989d899e`. -/
def Diagnostic.sourceAttributeCheck : Diagnostic → Option (String × String)
  | .nonpositiveAggregation => some ("bus_expand_init", "outputNum")
  | .nonpositiveInputWidth => some ("bus_expand_init", "outputWidth")
  | .negativeOutputWidth => some ("convert_of_init", "bit_width_o")
  | .invalidInputPoint => some ("convert_of_init", "binary_point_i")
  | .invalidOutputPoint => some ("convert_of_init", "binary_point_o")
  | _ => none

theorem diagnostic_source_messages_exact (d : Diagnostic) :
    d.sourceMessage = match d with
      | .busWidthOverflow => some "Total bus width exceeds the exact integer range for Slice offsets"
      | .formatWidthExceeded => some "Fixed-point widths must be at most 4096 bits."
      | _ => none := by
  cases d <;> rfl

theorem diagnostic_attribute_checks_exact (d : Diagnostic) :
    d.sourceAttributeCheck = match d with
      | .nonpositiveAggregation => some ("bus_expand_init", "outputNum")
      | .nonpositiveInputWidth => some ("bus_expand_init", "outputWidth")
      | .negativeOutputWidth => some ("convert_of_init", "bit_width_o")
      | .invalidInputPoint => some ("convert_of_init", "binary_point_i")
      | .invalidOutputPoint => some ("convert_of_init", "binary_point_o")
      | _ => none := by
  cases d <;> rfl

inductive Resolution
  | syncOnly (latency : Nat)
  | data (config : Config)
  deriving DecidableEq, Repr

/-- Exhaustive integer-parameter adapter. Source child guards run first in
exact short-circuit order; latency nonnegativity is explicit model policy.
For `streams ≤ 0`, only the total sync delay is active, preserving unused
negative individual data-stage parameters whenever the sum is nonnegative. -/
def resolve (p : Parameters) : Except Diagnostic Resolution :=
  if p.streams ≤ 0 then
    if sourceSyncLatency p < 0 then .error .negativeSyncLatency
    else .ok (.syncOnly (sourceSyncLatency p).toNat)
  else if p.aggregation ≤ 0 then .error .nonpositiveAggregation
  else if p.inputWidth ≤ 0 then .error .nonpositiveInputWidth
  else if 2*p.inputWidth*p.aggregation > (maxBusBits : Int) then .error .busWidthOverflow
  else if p.outputWidth < 0 then .error .negativeOutputWidth
  else if p.outputWidth = 0 then .error .clearedConversion
  else if 2*p.inputWidth+1 > 4096 ∨ p.outputWidth > 4096 then .error .formatWidthExceeded
  else if p.inputPoint < 0 ∨ p.inputWidth < p.inputPoint then .error .invalidInputPoint
  else if p.outputPoint < 0 ∨ p.outputWidth < p.outputPoint then .error .invalidOutputPoint
  else if p.multLatency < 0 ∨ p.addLatency < 0 ∨ p.convLatency < 0 then
    .error .negativeDataLatency
  else .ok (.data p.toConfig)

def Active (p : Parameters) : Prop :=
  0 < p.streams ∧ 0 < p.aggregation ∧ 0 < p.inputWidth ∧ 0 < p.outputWidth ∧
  0 ≤ p.multLatency ∧ 0 ≤ p.addLatency ∧ 0 ≤ p.convLatency ∧ p.toConfig.Valid

instance (p : Parameters) : Decidable (Active p) := by
  unfold Active
  infer_instance

theorem resolve_active (p : Parameters) (h : Active p) :
    resolve p = .ok (.data p.toConfig) := by
  rcases h with ⟨hs, ha, hi, ho, hm, hd, hc, hv⟩
  rcases hv with ⟨_, _, hbus, _, hwi, hwo, hbi0, hbi1, hbo0, hbo1⟩
  have hba : (p.aggregation.toNat : Int) = p.aggregation := Int.toNat_of_nonneg (by omega)
  have hbi : (p.inputWidth.toNat : Int) = p.inputWidth := Int.toNat_of_nonneg (by omega)
  have hbo : (p.outputWidth.toNat : Int) = p.outputWidth := Int.toNat_of_nonneg (by omega)
  have hbus' : 2 * p.inputWidth * p.aggregation ≤ (maxBusBits : Int) := by
    have : ((2 * p.inputWidth.toNat * p.aggregation.toNat : Nat) : Int) ≤ (maxBusBits : Int) :=
      Int.ofNat_le.mpr hbus
    simpa [Parameters.toConfig, hbi, hba, Int.mul_assoc] using this
  have hwi' : 2 * p.inputWidth + 1 ≤ 4096 := by
    simp only [Parameters.toConfig] at hwi; omega
  have hwo' : p.outputWidth ≤ 4096 := by
    simp only [Parameters.toConfig] at hwo; omega
  have hbi0' : 0 ≤ p.inputPoint := hbi0
  have hbo0' : 0 ≤ p.outputPoint := hbo0
  have hbi1' : p.inputPoint ≤ p.inputWidth := by
    simp only [Parameters.toConfig] at hbi1; omega
  have hbo1' : p.outputPoint ≤ p.outputWidth := by
    simp only [Parameters.toConfig] at hbo1; omega
  simp only [resolve, show ¬p.streams ≤ 0 by omega,
    show ¬p.aggregation ≤ 0 by omega, show ¬p.inputWidth ≤ 0 by omega,
    show ¬(2*p.inputWidth*p.aggregation > (maxBusBits : Int)) by omega,
    show ¬p.outputWidth < 0 by omega, show p.outputWidth ≠ 0 by omega,
    show ¬(2*p.inputWidth+1 > 4096 ∨ p.outputWidth > 4096) by omega,
    show ¬(p.inputPoint < 0 ∨ p.inputWidth < p.inputPoint) by omega,
    show ¬(p.outputPoint < 0 ∨ p.outputWidth < p.outputPoint) by omega,
    show ¬(p.multLatency < 0 ∨ p.addLatency < 0 ∨ p.convLatency < 0) by omega,
    ↓reduceIte]

theorem resolve_sync_only (p : Parameters) (hs : p.streams ≤ 0)
    (hl : 0 ≤ sourceSyncLatency p) :
    resolve p = .ok (.syncOnly (sourceSyncLatency p).toNat) := by
  simp [resolve, hs, show ¬sourceSyncLatency p < 0 by omega]

private theorem data_class_valid (p : Parameters)
    (ha : 0 < p.aggregation) (hi : 0 < p.inputWidth)
    (hbus : 2*p.inputWidth*p.aggregation ≤ (maxBusBits : Int))
    (ho : 0 < p.outputWidth) (hwi : 2*p.inputWidth+1 ≤ 4096) (hwo : p.outputWidth ≤ 4096)
    (hbi0 : 0 ≤ p.inputPoint) (hbi1 : p.inputPoint ≤ p.inputWidth)
    (hbo0 : 0 ≤ p.outputPoint) (hbo1 : p.outputPoint ≤ p.outputWidth) :
    p.toConfig.Valid := by
  have hba : (p.aggregation.toNat : Int) = p.aggregation := Int.toNat_of_nonneg (by omega)
  have hbi : (p.inputWidth.toNat : Int) = p.inputWidth := Int.toNat_of_nonneg (by omega)
  have hbusNat : 2 * p.inputWidth.toNat * p.aggregation.toNat ≤ maxBusBits := by
    have : ((2 * p.inputWidth.toNat * p.aggregation.toNat : Nat) : Int) ≤ (maxBusBits : Int) := by
      simpa [hbi, hba, Int.mul_assoc] using hbus
    exact Int.ofNat_le.mp this
  refine ⟨by simp [Parameters.toConfig]; omega, by simp [Parameters.toConfig]; omega,
    hbusNat, by simp [Parameters.toConfig]; omega,
    by simp [Parameters.toConfig]; omega, by simp [Parameters.toConfig]; omega,
    hbi0, by simp [Parameters.toConfig]; omega,
    hbo0, by simp [Parameters.toConfig]; omega⟩

theorem resolve_data_iff (p : Parameters) :
    resolve p = .ok (.data p.toConfig) ↔ Active p := by
  constructor
  · intro h
    unfold resolve at h
    split_ifs at h with hs _ ha hi hbus hon hoz hfw hbp hbo hl
    all_goals try cases h
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    exact data_class_valid p (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact resolve_active p

/-- Restated CASPER-212 coverage theorem: errors occur only for non-data source
classes or negative latencies (never for valid detector slices), and every
active data configuration is directly productive in `convert_of`. -/
theorem integer_configuration_coverage (p : Parameters) :
    (∃ d, resolve p = .error d ∧
      (sourceClass p ≠ .data ∨ p.multLatency < 0 ∨ p.addLatency < 0 ∨ p.convLatency < 0)) ∨
    (p.streams ≤ 0 ∧ sourceClass p = .syncOnly ∧ 0 ≤ sourceSyncLatency p ∧
      resolve p = .ok (.syncOnly (sourceSyncLatency p).toNat)) ∨
    (Active p ∧ sourceClass p = .data ∧
      Casper.ConvertOfFamily.Productive p.toConfig.convertConfig ∧
      resolve p = .ok (.data p.toConfig)) := by
  by_cases hs : p.streams ≤ 0
  · by_cases hl : sourceSyncLatency p < 0
    · exact Or.inl ⟨.negativeSyncLatency, by simp only [resolve, hs, hl, ↓reduceIte],
        Or.inl (by simp only [sourceClass, hs, ↓reduceIte]; decide)⟩
    · exact Or.inr (Or.inl ⟨hs, by simp only [sourceClass, hs, ↓reduceIte], by omega,
        resolve_sync_only p hs (by omega)⟩)
  · by_cases ha : p.aggregation ≤ 0
    · exact Or.inl ⟨.nonpositiveAggregation, by simp only [resolve, hs, ha, ↓reduceIte],
        Or.inl (by simp only [sourceClass, hs, ha, ↓reduceIte]; decide)⟩
    · by_cases hi : p.inputWidth ≤ 0
      · exact Or.inl ⟨.nonpositiveInputWidth, by simp only [resolve, hs, ha, hi, ↓reduceIte],
          Or.inl (by simp only [sourceClass, hs, ha, hi, ↓reduceIte]; decide)⟩
      · by_cases hbus : 2*p.inputWidth*p.aggregation > (maxBusBits : Int)
        · exact Or.inl ⟨.busWidthOverflow, by simp only [resolve, hs, ha, hi, hbus, ↓reduceIte],
            Or.inl (by simp only [sourceClass, hs, ha, hi, hbus, ↓reduceIte]; decide)⟩
        · by_cases hon : p.outputWidth < 0
          · exact Or.inl ⟨.negativeOutputWidth, by simp only [resolve, hs, ha, hi, hbus, hon, ↓reduceIte],
              Or.inl (by simp only [sourceClass, hs, ha, hi, hbus, hon, ↓reduceIte]; decide)⟩
          · by_cases hoz : p.outputWidth = 0
            · exact Or.inl ⟨.clearedConversion,
                by simp only [resolve, hs, ha, hi, hbus, hon, ↓reduceIte]; simp only [hoz, ↓reduceIte],
                Or.inl (by simp only [sourceClass, hs, ha, hi, hbus, hon, ↓reduceIte]; simp only [hoz, ↓reduceIte]; decide)⟩
            · by_cases hfw : 2*p.inputWidth+1 > 4096 ∨ p.outputWidth > 4096
              · exact Or.inl ⟨.formatWidthExceeded,
                  by simp only [resolve, hs, ha, hi, hbus, hon, hoz, hfw, ↓reduceIte],
                  Or.inl (by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, ↓reduceIte]; decide)⟩
              · by_cases hbp : p.inputPoint < 0 ∨ p.inputWidth < p.inputPoint
                · exact Or.inl ⟨.invalidInputPoint,
                    by simp only [resolve, hs, ha, hi, hbus, hon, hoz, hfw, hbp, ↓reduceIte],
                    Or.inl (by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, hbp, ↓reduceIte]; decide)⟩
                · by_cases hbo : p.outputPoint < 0 ∨ p.outputWidth < p.outputPoint
                  · exact Or.inl ⟨.invalidOutputPoint,
                      by simp only [resolve, hs, ha, hi, hbus, hon, hoz, hfw, hbp, hbo, ↓reduceIte],
                      Or.inl (by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, hbp, hbo, ↓reduceIte]; decide)⟩
                  · by_cases hl : p.multLatency < 0 ∨ p.addLatency < 0 ∨ p.convLatency < 0
                    · exact Or.inl ⟨.negativeDataLatency,
                        by simp only [resolve, hs, ha, hi, hbus, hon, hoz, hfw, hbp, hbo, hl, ↓reduceIte],
                        Or.inr hl⟩
                    · have hv := data_class_valid p (by omega) (by omega) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      have hp : Active p := ⟨by omega, by omega, by omega, by omega,
                        by omega, by omega, by omega, hv⟩
                      exact Or.inr (Or.inr ⟨hp,
                        by simp only [sourceClass, hs, ha, hi, hbus, hon, hoz, hfw, hbp, hbo, ↓reduceIte],
                        (conversion_productive p.toConfig hv).1, resolve_active p hp⟩)

theorem resolved_latency_agrees (p : Parameters) (h : Active p) :
    (p.toConfig.latency : Int) = sourceSyncLatency p := by
  rcases h with ⟨_, _, _, _, hm, ha, hc, _⟩
  simp [Config.latency, Parameters.toConfig, sourceSyncLatency,
    Int.toNat_of_nonneg hm, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hc]
  omega

theorem source_modes_complete (q : Quantization) (o : Overflow) :
    (q, o) ∈ Casper.ConvertOfFamily.sourceModes :=
  (Casper.ConvertOfFamily.modes_complete q o).1

theorem defaults_sync_only : resolve maskDefaults = .ok (.syncOnly 4) := by decide

theorem source_guard_order :
    resolve {streams := 1, aggregation := 0, inputWidth := -1} =
      .error .nonpositiveAggregation ∧
    resolve {streams := 1, aggregation := 1, inputWidth := -1, outputWidth := -1} =
      .error .nonpositiveInputWidth ∧
    resolve {streams := 1, aggregation := 4503599627370497, inputWidth := 1, outputWidth := -1} =
      .error .busWidthOverflow ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 2048, outputWidth := -1} =
      .error .negativeOutputWidth ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 2048, outputWidth := 0} =
      .error .clearedConversion ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 2048, outputWidth := 4, inputPoint := -1} =
      .error .formatWidthExceeded ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 4, outputWidth := 4097, inputPoint := -1} =
      .error .formatWidthExceeded ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 4, inputPoint := 5, outputPoint := -1} =
      .error .invalidInputPoint ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 4, inputPoint := 2, outputWidth := 8, outputPoint := 9, multLatency := -1} =
      .error .invalidOutputPoint ∧
    resolve {streams := 1, aggregation := 1, inputWidth := 4, inputPoint := 2, outputWidth := 8, outputPoint := 8, multLatency := -1} =
      .error .negativeDataLatency := by decide

theorem unused_negative_stages :
    resolve {streams := -3, multLatency := -2, addLatency := 3, convLatency := 0} =
      .ok (.syncOnly 2) := by decide

/-- Positive stream, aggregation and input widths within source bounds,
every mode pair and every natural latency triple have usable instances.
The output is the full signed product width, with matching binary point. -/
def productiveConfig (s a w m d v : Nat) (bp : Int)
    (q : Quantization) (o : Overflow) : Config where
  streams := s+1
  aggregation := a+1
  inputWidth := w+1
  inputPoint := bp
  outputWidth := 2*(w+1)+1
  outputPoint := 2*bp
  multLatency := m
  addLatency := d
  convLatency := v
  quantization := q
  overflow := o

theorem productive_witness (s a w m d v : Nat) (bp : Int)
    (q : Quantization) (o : Overflow)
    (hw : w < 2047) (ha : 2*(w+1)*(a+1) ≤ maxBusBits)
    (hbp : 0 ≤ bp ∧ bp ≤ (w+1 : Int)) :
    (productiveConfig s a w m d v bp q o).Valid := by
  refine ⟨by simp [productiveConfig], by simp [productiveConfig],
    by simpa [productiveConfig] using ha, by simp [productiveConfig],
    by simp [productiveConfig]; omega, by simp [productiveConfig]; omega,
    by simp [productiveConfig]; exact hbp.1, by simp [productiveConfig]; omega,
    by simp [productiveConfig]; omega, by simp [productiveConfig]; omega⟩

/-- Concrete CASPER-212 witnesses: all-fractional output formats (`outputPoint = outputWidth`)
are admitted by `resolve`, satisfy `Config.Valid`, and yield productive `convert_of`
children on both `.raw` (`inputPoint = 0`) and `.direct`/`.rounded` (`inputPoint > 0`) paths. -/
theorem all_fractional_witness :
    let pRaw : Parameters :=
      {streams := 2, aggregation := 1, inputWidth := 4, inputPoint := 0,
       outputWidth := 4, outputPoint := 4, multLatency := 1, addLatency := 1, convLatency := 1}
    let pDirect : Parameters :=
      {streams := 2, aggregation := 1, inputWidth := 4, inputPoint := 2,
       outputWidth := 4, outputPoint := 4, multLatency := 1, addLatency := 1, convLatency := 1}
    resolve pRaw = .ok (.data pRaw.toConfig) ∧
    pRaw.toConfig.Valid ∧
    Casper.ConvertOfFamily.detector pRaw.toConfig.convertConfig = .raw ∧
    resolve pDirect = .ok (.data pDirect.toConfig) ∧
    pDirect.toConfig.Valid ∧
    Casper.ConvertOfFamily.detector pDirect.toConfig.convertConfig = .direct := by
  decide

end Casper.Blocks.CrossMultiplier
