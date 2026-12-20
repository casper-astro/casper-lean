import Std

/-!
Resolved source requests, MATLAB callback/cache semantics, structural drawing
model, and pinned-source boundaries for `casper_library_pfbs/pfb_fir_taps` at
mlib_devel 1525e02316c693758db9f4fd3199e1c9e7c61bb2.

All numeric source inputs remain integers before resolution. Negative
parallelism exponents are supported when their aggregate lane count is a
positive integer. `CASPER-001` (undriven output of the saved `fixed_to_float`
library block) remains unfixed at the target pin and its baseline witness
`fixed_to_float_output_unreachable` is preserved verbatim; `pfb_fir_taps_init.m`
itself no longer instantiates `fixed_to_float` and instead draws explicit
per-lane `xbsIndex_r4/Convert` blocks.
-/
namespace Casper.PfbFirTaps

def sourceRevision : String := "1525e02316c693758db9f4fd3199e1c9e7c61bb2"
def sourceRef : String := "refs/heads/fix/nonb4-pfb"
def catalogEntry : String := "casper_library_pfbs/pfb_fir_taps"

/-- The initializer accepts canonical checkbox strings and the legacy numeric
one. Other resolved integer values select the fixed-point branch. -/
inductive FloatFlag where
  | off
  | on
  | legacy (value : Int)
  deriving DecidableEq

def floatEnabled : FloatFlag → Bool
  | .off => false
  | .on => true
  | .legacy value => value == 1

/-- Resolved mask arguments. `complexData` and `asyncMode` mean that the
corresponding source string is exactly `on` (or scalar cell containing `on`).
`floatSelector = 2` is the custom radio-button value; every other resolved
integer selects single precision. -/
structure RawConfig where
  streams : Int := 1
  inputExp : Int := 2
  pfbExp : Int := 5
  taps : Int := 4
  dataWidth : Int := 8
  coeffWidth : Int := 12
  coeffBp : Int := 11
  complexData : Bool := false
  asyncMode : Bool := true
  floatingPoint : FloatFlag := .off
  floatSelector : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  fixedFloatLatency : Int := 0
  multLatency : Int := 3
  addLatency : Int := 2
  fanLatency : Int := 2
  bramLatency : Int := 2
  multiplierImplementation : String := "behavioral HDL"
  bramOptimization : String := "Area"
  deriving DecidableEq

def fallbackDefaults : RawConfig := {}

/-- Saved mask SID 41 in casper_library_pfbs.slx, not initializer fallbacks. -/
def libraryDefaults : RawConfig :=
  { inputExp := 0, taps := 0, asyncMode := false,
    expWidth := 0, fracWidth := 0,
    multLatency := 2, addLatency := 1, fanLatency := 1, bramLatency := 1 }

structure FloatRequest where
  enabled : Bool
  custom : Bool
  exponent : Int
  fraction : Int
  conversionLatency : Int
  deriving DecidableEq

def normalizeFloat (c : RawConfig) : FloatRequest :=
  if floatEnabled c.floatingPoint then
    if c.floatSelector = 2 then
      ⟨true, true, c.expWidth, c.fracWidth, c.fixedFloatLatency⟩
    else ⟨true, false, 8, 24, c.fixedFloatLatency⟩
  else ⟨false, false, 8, 24, 0⟩

theorem fixed_float_parameters_disabled (c : RawConfig)
    (h : floatEnabled c.floatingPoint = false) :
    normalizeFloat c = ⟨false, false, 8, 24, 0⟩ := by
  simp [normalizeFloat, h]

theorem custom_float_parameters_preserved (c : RawConfig)
    (h : floatEnabled c.floatingPoint = true) (hs : c.floatSelector = 2) :
    normalizeFloat c = ⟨true, true, c.expWidth, c.fracWidth, c.fixedFloatLatency⟩ := by
  simp [normalizeFloat, h, hs]

theorem single_float_parameters_forced (c : RawConfig)
    (h : floatEnabled c.floatingPoint = true) (hs : c.floatSelector ≠ 2) :
    normalizeFloat c = ⟨true, false, 8, 24, c.fixedFloatLatency⟩ := by
  simp [normalizeFloat, h, hs]

/-- Exact rational representation of `(2^n_inputs) * n_streams` on positive
integer stream counts. No negative exponent is silently clamped to zero. -/
def outputNumerator (c : RawConfig) : Nat :=
  c.streams.toNat * 2 ^ c.inputExp.toNat

def outputDenominator (c : RawConfig) : Nat := 2 ^ (-c.inputExp).toNat

def resolvedOutputs (c : RawConfig) : Nat := outputNumerator c / outputDenominator c

def dataBits (c : RawConfig) : Int :=
  let f := normalizeFloat c
  if f.enabled then f.exponent + f.fraction else c.dataWidth

def requestedMemoryWidth (c : RawConfig) : Nat :=
  (if c.complexData then 2 else 1) * resolvedOutputs c * c.dataWidth.toNat * (c.taps.toNat - 1)

def effectiveMemoryWidth (c : RawConfig) : Nat :=
  (if c.complexData then 2 else 1) * resolvedOutputs c * (dataBits c).toNat * (c.taps.toNat - 1)

def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

inductive Storage where
  | bypass | registers | ram
  deriving DecidableEq

def storage (taps phases latency : Nat) : Storage :=
  if taps ≤ 1 then .bypass
  else if phases ≤ latency ∨ phases = 1 ∨ latency = 0 then .registers
  else .ram

/-- Equal-width Block RAM, fanout one, as requested by this parent. -/
def tileMinimum (rows : Nat) (area : Bool) : Nat :=
  if !area && rows ≥ 32768 then 1 else if !area && rows ≥ 16384 then 2
  else if !area && rows ≥ 8192 then 4 else if rows ≥ 4096 then 9
  else if rows ≥ 2048 then 18 else 36

def layoutFits (banks bits word : Nat) : Bool :=
  let tiles := (bits + word - 1) / word
  let width := 560 + 220 * ((tiles - 1) / 128)
  let ports := 8 * tiles
  let spacing := min 10 (max 1 (4096 / ports))
  let height := 20 + max (400 + spacing * ports)
    (max (40 + 95 * min 128 tiles) (2 * (10 * tiles + 40)))
  decide (tiles * 55 ≤ 32768 ∧ banks ≤ (24767 / height) * (32317 / width))

def ramLayout (rows banks bits : Nat) (area : Bool) : Option Nat :=
  if bits = 0 then none else
  [1, 2, 4, 9, 18, 36].find? fun w => decide (tileMinimum rows area ≤ w) && layoutFits banks bits w

def layoutRequired (c : RawConfig) : Bool :=
  storage c.taps.toNat (2 ^ (c.pfbExp - c.inputExp).toNat)
    (c.fanLatency.toNat + c.bramLatency.toNat) == .ram

def layoutOK (c : RawConfig) : Bool :=
  let a := (c.pfbExp - c.inputExp).toNat
  !layoutRequired c || (ramLayout (2 ^ min a 17) (2 ^ (a - 17))
    (effectiveMemoryWidth c) (c.bramOptimization == "Area")).isSome

def formatOK (c : RawConfig) : Bool :=
  let f := normalizeFloat c
  decide (0 ≤ f.conversionLatency ∧ 0 < f.exponent ∧ 0 < f.fraction ∧
    (c.taps > 1 → 4 ≤ f.exponent ∧ f.exponent ≤ 16 ∧ 4 ≤ f.fraction ∧ f.fraction ≤ 64 ∧
      ceilLog2 (f.fraction.toNat + 3) + 1 ≤ f.exponent.toNat))

def exactRange (c : RawConfig) : Bool :=
  let lanes := (if c.complexData then 2 else 1) * resolvedOutputs c * c.taps.toNat
  let width := (dataBits c).toNat
  let product := if (normalizeFloat c).enabled then width else width + c.coeffWidth.toNat
  decide (lanes * width ≤ 2^53 ∧ lanes * c.coeffWidth.toNat ≤ 2^53 ∧
    (c.taps > 1 → lanes * product ≤ 2^53 ∧ c.taps.toNat ≤ 2^53 ∧ c.addLatency.toNat ≤ 2^53))

theorem output_count_exact (c : RawConfig)
    (h : outputNumerator c % outputDenominator c = 0) :
    resolvedOutputs c * outputDenominator c = outputNumerator c := by
  simpa [resolvedOutputs, h, Nat.mul_comm] using
    (Nat.mod_add_div (outputNumerator c) (outputDenominator c))

/-- Diagnostics for the integer drawing model. They are not MATLAB exceptions. -/
inductive RequestIssue where
  | nonpositiveStreams (value : Int)
  | nonpositiveTaps (tapCount : Int)
  | fractionalOutputCount
  | nonpositiveOutputCount
  | negativePhaseWidth (difference : Int)
  | nonpositiveDataWidth (value : Int)
  | nonpositiveCoefficientWidth (value : Int)
  | coefficientPointAboveWidth (point width : Int)
  | layoutRejected (bits : Nat)
  | invalidFormat
  | exceedsExactRange
  | negativeLatency (stage : String) (value : Int)
  deriving DecidableEq

def issueWhen (condition : Prop) [Decidable condition]
    (issue : RequestIssue) : List RequestIssue := if condition then [issue] else []

def requestIssues (c : RawConfig) : List RequestIssue :=
  issueWhen (c.streams ≤ 0) (.nonpositiveStreams c.streams) ++
  issueWhen (c.taps < 1) (.nonpositiveTaps c.taps) ++
  issueWhen (outputNumerator c % outputDenominator c ≠ 0) .fractionalOutputCount ++
  issueWhen (resolvedOutputs c = 0) .nonpositiveOutputCount ++
  issueWhen (c.taps > 1 ∧ c.pfbExp < c.inputExp) (.negativePhaseWidth (c.pfbExp - c.inputExp)) ++
  issueWhen (dataBits c ≤ 0) (.nonpositiveDataWidth (dataBits c)) ++
  issueWhen (c.coeffWidth ≤ 0) (.nonpositiveCoefficientWidth c.coeffWidth) ++
  issueWhen (c.coeffWidth < c.coeffBp) (.coefficientPointAboveWidth c.coeffBp c.coeffWidth) ++
  issueWhen (formatOK c ≠ true) .invalidFormat ++
  issueWhen (exactRange c ≠ true) .exceedsExactRange ++
  issueWhen (layoutOK c ≠ true) (.layoutRejected (effectiveMemoryWidth c)) ++
  issueWhen (c.multLatency < 0) (.negativeLatency "mult" c.multLatency) ++
  issueWhen (c.taps > 1 ∧ c.addLatency < 0) (.negativeLatency "add" c.addLatency) ++
  issueWhen (c.fanLatency < 0) (.negativeLatency "fan" c.fanLatency) ++
  issueWhen (c.bramLatency < 0) (.negativeLatency "bram" c.bramLatency)

/-- Independent admissibility predicate for the represented positive-width
request family. One-tap and two-tap configurations as well as one-phase
(`pfbExp = inputExp`) configurations are admissible at 6989d899e. -/
def SourceAdmissible (c : RawConfig) : Prop :=
  0 < c.streams ∧ 1 ≤ c.taps ∧
  outputNumerator c % outputDenominator c = 0 ∧ 0 < resolvedOutputs c ∧
  (1 < c.taps → c.inputExp ≤ c.pfbExp) ∧ 0 < dataBits c ∧ 0 < c.coeffWidth ∧
  c.coeffBp ≤ c.coeffWidth ∧ 0 ≤ c.multLatency ∧ (1 < c.taps → 0 ≤ c.addLatency) ∧
  0 ≤ c.fanLatency ∧ 0 ≤ c.bramLatency ∧ layoutOK c = true ∧ formatOK c = true ∧ exactRange c = true

instance sourceAdmissibleDecidable (c : RawConfig) : Decidable (SourceAdmissible c) := by
  unfold SourceAdmissible
  infer_instance

theorem issueWhen_empty_iff (condition : Prop) [Decidable condition]
    (issue : RequestIssue) : issueWhen condition issue = [] ↔ ¬ condition := by
  by_cases h : condition <;> simp [issueWhen, h]

theorem request_issues_complete (c : RawConfig) :
    requestIssues c = [] ↔ SourceAdmissible c := by
  simp only [requestIssues, List.append_eq_nil_iff, issueWhen_empty_iff, SourceAdmissible, and_assoc]
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    have hf : formatOK c = true := by cases hf : formatOK c <;> simp_all
    have he : exactRange c = true := by cases he : exactRange c <;> simp_all
    have hl : layoutOK c = true := by cases hl : layoutOK c <;> simp_all
    have hm : outputNumerator c % outputDenominator c = 0 := by omega
    refine ⟨by omega, by omega, hm, by omega, by intro ht; omega, by omega, by omega, by omega,
      by omega, by intro ht; omega, by omega, by omega, hl, hf, he⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    refine ⟨by omega, by omega, by omega, by omega, by intro ⟨ht, hp⟩; have := h5 ht; omega,
      by omega, by omega, by omega, by simp [h14], by simp [h15], by simp [h13], by omega,
      by intro ⟨ht, ha⟩; have := h10 ht; omega, by omega, by omega⟩

structure Resolved where
  streams : Nat
  inputExp : Int
  pfbExp : Int
  outputs : Nat
  taps : Nat
  dataWidth : Nat
  coeffWidth : Nat
  coeffBp : Int
  complexData : Bool
  asyncMode : Bool
  multLatency : Nat
  addLatency : Nat
  fanLatency : Nat
  bramLatency : Nat
  bramOptimization : String
  multiplierImplementation : String
  deriving DecidableEq

/-- This constructor is used only after request classification. In particular,
its toNat conversions are not substitutes for source-domain checks. -/
def resolve (c : RawConfig) : Resolved :=
  { streams := c.streams.toNat, inputExp := c.inputExp, pfbExp := c.pfbExp,
    outputs := resolvedOutputs c, taps := c.taps.toNat,
    dataWidth := (dataBits c).toNat, coeffWidth := c.coeffWidth.toNat,
    coeffBp := c.coeffBp, complexData := c.complexData, asyncMode := c.asyncMode,
    multLatency := c.multLatency.toNat, addLatency := c.addLatency.toNat,
    fanLatency := c.fanLatency.toNat, bramLatency := c.bramLatency.toNat,
    bramOptimization := c.bramOptimization, multiplierImplementation := c.multiplierImplementation }

/-- Public source-field correspondence; it never calls the planner. -/
def ResolvedMatches (c : RawConfig) (r : Resolved) : Prop :=
  r.streams = c.streams.toNat ∧ r.inputExp = c.inputExp ∧ r.pfbExp = c.pfbExp ∧
  r.outputs = outputNumerator c / outputDenominator c ∧ r.taps = c.taps.toNat ∧
  r.dataWidth = (dataBits c).toNat ∧ r.coeffWidth = c.coeffWidth.toNat ∧
  r.coeffBp = c.coeffBp ∧ r.complexData = c.complexData ∧ r.asyncMode = c.asyncMode ∧
  r.multLatency = c.multLatency.toNat ∧ r.addLatency = c.addLatency.toNat ∧
  r.fanLatency = c.fanLatency.toNat ∧ r.bramLatency = c.bramLatency.toNat ∧
  r.bramOptimization = c.bramOptimization ∧ r.multiplierImplementation = c.multiplierImplementation

theorem resolve_matches (c : RawConfig) : ResolvedMatches c (resolve c) := by
  simp [ResolvedMatches, resolve, resolvedOutputs]

theorem resolved_shape (c : RawConfig) (h : SourceAdmissible c) :
    0 < (resolve c).streams ∧ 0 < (resolve c).outputs ∧ 1 ≤ (resolve c).taps ∧
    0 < (resolve c).dataWidth ∧ 0 < (resolve c).coeffWidth ∧
    (1 < c.taps → (resolve c).inputExp ≤ (resolve c).pfbExp) := by
  unfold SourceAdmissible at h
  simp only [resolve]
  omega

inductive Plan where
  | empty
  | fixed (config : Resolved)
  | floating (config : Resolved) (request : FloatRequest)
  | unrepresented (issues : List RequestIssue)
  deriving DecidableEq

def plan (c : RawConfig) : Plan :=
  if c.taps = 0 ∨ c.streams = 0 then .empty
  else if requestIssues c = [] then
    if floatEnabled c.floatingPoint then .floating (resolve c) (normalizeFloat c)
    else .fixed (resolve c)
  else .unrepresented (requestIssues c)

def SourceContract (c : RawConfig) : Plan → Prop
  | .empty => c.taps = 0 ∨ c.streams = 0
  | .fixed r =>
      ¬ (c.taps = 0 ∨ c.streams = 0) ∧ floatEnabled c.floatingPoint = false ∧
      SourceAdmissible c ∧ ResolvedMatches c r
  | .floating r request =>
      ¬ (c.taps = 0 ∨ c.streams = 0) ∧ floatEnabled c.floatingPoint = true ∧
      SourceAdmissible c ∧ ResolvedMatches c r ∧ request = normalizeFloat c
  | .unrepresented issues =>
      ¬ (c.taps = 0 ∨ c.streams = 0) ∧ ¬ SourceAdmissible c ∧ issues = requestIssues c

theorem source_planner_complete (c : RawConfig) : SourceContract c (plan c) := by
  unfold plan
  split
  · assumption
  · rename_i hn
    split
    · rename_i hi
      have ha := (request_issues_complete c).mp hi
      split
      · exact ⟨hn, by assumption, ha, resolve_matches c, rfl⟩
      · exact ⟨hn, by simp_all, ha, resolve_matches c⟩
    · rename_i hi
      exact ⟨hn, fun h => hi ((request_issues_complete c).mpr h), rfl⟩

theorem source_empty_priority (c : RawConfig)
    (h : c.taps = 0 ∨ c.streams = 0) : plan c = .empty := by
  simp [plan, h]

theorem source_fixed_plan (c : RawConfig)
    (hf : floatEnabled c.floatingPoint = false) (ha : SourceAdmissible c) :
    plan c = .fixed (resolve c) := by
  have hn : ¬ (c.taps = 0 ∨ c.streams = 0) := by
    rcases ha with ⟨hs, ht, _⟩
    omega
  simp [plan, hn, hf, (request_issues_complete c).mpr ha]

theorem source_float_plan (c : RawConfig)
    (hf : floatEnabled c.floatingPoint = true) (ha : SourceAdmissible c) :
    plan c = .floating (resolve c) (normalizeFloat c) := by
  have hn : ¬ (c.taps = 0 ∨ c.streams = 0) := by
    rcases ha with ⟨hs, ht, _⟩
    omega
  simp [plan, hn, hf, (request_issues_complete c).mpr ha]

theorem fixed_format_fields_inert (c : RawConfig) (selector exponent fraction latency : Int)
    (hf : floatEnabled c.floatingPoint = false) :
    plan
      { c with floatSelector := selector, expWidth := exponent, fracWidth := fraction, fixedFloatLatency := latency } = plan c := by
  let c' := { c with floatSelector := selector, expWidth := exponent, fracWidth := fraction, fixedFloatLatency := latency }
  have hnorm : normalizeFloat c' = normalizeFloat c := by simp [c', normalizeFloat, hf]
  have hdb : dataBits c' = dataBits c := by simp [dataBits, hnorm, c']
  have hfmt : formatOK c' = formatOK c := by simp [formatOK, hnorm, c']
  have hnum : outputNumerator c' = outputNumerator c := rfl
  have hden : outputDenominator c' = outputDenominator c := rfl
  have hout : resolvedOutputs c' = resolvedOutputs c := rfl
  have hex : exactRange c' = exactRange c := by simp [exactRange, hnorm, hdb, hout, c']
  have hmw : effectiveMemoryWidth c' = effectiveMemoryWidth c := by simp [effectiveMemoryWidth, hdb, hout, c']
  have hlr : layoutRequired c' = layoutRequired c := rfl
  have hlo : layoutOK c' = layoutOK c := by simp [layoutOK, hlr, hmw, c']
  have hreq : requestIssues c' = requestIssues c := by
    simp only [requestIssues, hnum, hden, hout, hdb, hfmt, hex, hlo, hmw, c']
  have hres : resolve c' = resolve c := by simp [resolve, hdb, hout, c']
  change plan c' = plan c
  simp only [plan, hreq, hres, hnorm, c']

/-- The core logarithm's strict upper power bound, proved by strong induction
following its halving equation, without an external arithmetic or logarithm oracle. -/
theorem log2_upper_bound (n : Nat) : n < 2 ^ (n.log2 + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h : 2 ≤ n
      · have hu := ih (n / 2) (Nat.log2_terminates _ h)
        rw [Nat.log2_def, ite_eq_left h, Nat.pow_succ]
        omega
      · rw [Nat.log2_def, ite_eq_right h]
        simpa only [Nat.zero_add, Nat.pow_one] using (show n < 2 by omega)

theorem ceilLog2_bound (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  by_cases h : n ≤ 1
  · simp [ceilLog2, h]
  · have hu := log2_upper_bound (n - 1)
    simp only [ceilLog2, ite_eq_right h]
    omega

def components (r : Resolved) : Nat := (if r.complexData then 2 else 1) * r.outputs
def addressWidth (r : Resolved) : Nat := (r.pfbExp - r.inputExp).toNat
def depth (r : Resolved) : Nat := 2 ^ (r.pfbExp - r.inputExp).toNat
def bankDepth (r : Resolved) : Nat := 2 ^ min (addressWidth r) 17
def bankCount (r : Resolved) : Nat := 2 ^ (addressWidth r - 17)
def productWidth (r : Resolved) : Nat := r.dataWidth + r.coeffWidth
def productBp (r : Resolved) : Int := (r.dataWidth : Int) - 1 + r.coeffBp
def outputWidth (r : Resolved) : Nat := productWidth r + ceilLog2 r.taps
def dataBusWidth (r : Resolved) : Nat := components r * r.dataWidth
def coefficientBusWidth (r : Resolved) : Nat := components r * r.coeffWidth * r.taps
def memoryBusWidth (r : Resolved) : Nat := dataBusWidth r * (r.taps - 1)
def youngestWidth (r : Resolved) : Nat := dataBusWidth r * (r.taps - 2)
def multiplierBusWidth (r : Resolved) : Nat := dataBusWidth r * r.taps
def outputBusWidth (r : Resolved) : Nat := components r * outputWidth r
def readLatency (r : Resolved) : Nat := r.fanLatency + r.bramLatency
def writeLatency (r : Resolved) : Nat := 2 * r.fanLatency + r.bramLatency
def arithmeticLatency (r : Resolved) : Nat := r.multLatency + ceilLog2 r.taps * r.addLatency
def totalLatency (r : Resolved) : Nat := readLatency r + arithmeticLatency r
def floatTotalLatency (r : Resolved) (f : FloatRequest) : Nat :=
  readLatency r + f.conversionLatency.toNat + arithmeticLatency r
def syncLength (r : Resolved) : Nat := depth r * (r.taps - 1)
def inputPorts (r : Resolved) : List String :=
  ["sync", "din", "coeffs"] ++ if r.asyncMode then ["en"] else []
def outputPorts (r : Resolved) : List String :=
  ["sync_out", "dout"] ++ if r.asyncMode then ["dvalid"] else []

def historyStorage (r : Resolved) : Storage := storage r.taps (depth r) (readLatency r)

def commitLag (r : Resolved) : Nat := if historyStorage r = .ram then readLatency r else 0

def selectedReadAddress (r : Resolved) (phase : Nat → Nat) (t : Nat) : Nat :=
  if 17 < addressWidth r then
    phase t / 2 ^ 17 * 2 ^ 17 + phase t % 2 ^ 17
  else phase t

theorem bank_selection_aligned (r : Resolved) (phase : Nat → Nat) (t : Nat) :
    selectedReadAddress r phase t = phase t := by
  unfold selectedReadAddress
  split
  · simpa [Nat.mul_comm] using Nat.div_add_mod (phase t) (2 ^ 17)
  · rfl

theorem unbanked_read_address (r : Resolved) (phase : Nat → Nat) (t : Nat)
    (_h : addressWidth r ≤ 17) : selectedReadAddress r phase t = phase t :=
  bank_selection_aligned r phase t

theorem zero_fan_read_address (r : Resolved) (phase : Nat → Nat) (t : Nat)
    (_h : r.fanLatency = 0) : selectedReadAddress r phase t = phase t :=
  bank_selection_aligned r phase t

/-- Child MATLAB geometry: at most 595 rows of 55 units fit its height limit.
Its largest word size is 36, so the exact finite-layout capacity is 21420 bits. -/
def ramDrawingHeight (bits wordSize : Nat) : Nat := ((bits + wordSize - 1) / wordSize) * 55

theorem ram_height_36_fits (bits : Nat) (h : bits ≤ 21420) :
    ramDrawingHeight bits 36 ≤ 32768 := by
  unfold ramDrawingHeight
  omega

theorem ram_height_no_candidate (bits : Nat) (h : 21420 < bits)
    (wordSize : Nat) (hw : wordSize ∈ [1, 2, 4, 9, 18, 36]) :
    32768 < ramDrawingHeight bits wordSize := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold ramDrawingHeight <;> omega

theorem ram_layout_rejects_oversize (rows banks bits : Nat) (area : Bool)
    (h : 21420 < bits) : ramLayout rows banks bits area = none := by
  have no (w : Nat) (hw : w ∈ [1,2,4,9,18,36]) : layoutFits banks bits w = false := by
    have hh := ram_height_no_candidate bits h w hw
    unfold ramDrawingHeight at hh
    simp [layoutFits, Nat.not_le.mpr hh]
  simp [ramLayout, no 1 (by decide), no 2 (by decide), no 4 (by decide),
    no 9 (by decide), no 18 (by decide), no 36 (by decide)]

theorem ram_layout_zero_none (rows banks : Nat) (area : Bool) :
    ramLayout rows banks 0 area = none := rfl

theorem ram_layout_bounded_and_total (rows banks bits : Nat) (area : Bool) :
    (∃ w, w ∈ [1, 2, 4, 9, 18, 36] ∧ tileMinimum rows area ≤ w ∧ layoutFits banks bits w = true ∧
      0 < bits ∧ ramLayout rows banks bits area = some w) ∨
    (ramLayout rows banks bits area = none ∧
      (bits = 0 ∨ ∀ w ∈ [1, 2, 4, 9, 18, 36], tileMinimum rows area ≤ w → layoutFits banks bits w = false)) := by
  by_cases hb : bits = 0
  · right
    exact ⟨by simp [ramLayout, hb], Or.inl hb⟩
  · unfold ramLayout
    simp only [hb, ↓reduceIte]
    cases hfind : List.find? (fun w => decide (tileMinimum rows area ≤ w) && layoutFits banks bits w)
        [1, 2, 4, 9, 18, 36] with
    | none =>
        right
        refine ⟨rfl, Or.inr ?_⟩
        intro w hw hmin
        have hfalse := List.find?_eq_none.mp hfind w hw
        simpa [hmin] using hfalse
    | some w =>
        left
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        exact ⟨w, hmem, hpred.1, hpred.2, by omega, rfl⟩

theorem resolved_memory_limit (c : RawConfig) (h : SourceAdmissible c)
    (hr : layoutRequired c = true) : memoryBusWidth (resolve c) ≤ 21420 := by
  change effectiveMemoryWidth c ≤ 21420
  apply Nat.le_of_not_lt
  intro he
  have ho : layoutOK c = true := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp [layoutOK, hr, ram_layout_rejects_oversize _ _ _ _ he] at ho

/-- A local address is a terminated input and constant zero for a one-row port. -/
def localAddress (rowBits physicalBits input : Nat) : Bool × Nat × Nat :=
  if rowBits = 0 then (true, physicalBits, 0)
  else (false, max rowBits physicalBits, input % 2 ^ rowBits)

theorem one_row_address (x : Nat) :
    localAddress 0 (ceilLog2 (max 1 2)) x = (true, 1, 0) ∧
    ∀ t d, 1 < t → storage t 1 d = .registers := by
  refine ⟨rfl, fun t d ht => ?_⟩
  simp [storage, Nat.not_le.mpr ht]

def portSelectDelay (registered : Bool) (fan bram : Nat) : Nat :=
  (if registered then fan else 0) + bram

def writeGate (we valid : Bool) (banks selector bank : Nat) : Bool :=
  we && valid && (banks == 1 || selector == bank)

theorem deep_bank_decode (banks selector bank : Nat) (we valid : Bool) (h : 1 < banks) :
    writeGate we valid banks selector bank = true ↔
      we = true ∧ valid = true ∧ selector = bank := by
  simp [writeGate, show banks ≠ 1 by omega, and_assoc]

theorem per_port_alignment (a b : Bool) (fan bram : Nat) :
    (portSelectDelay a fan bram, portSelectDelay b fan bram) =
    ((if a then fan else 0) + bram, (if b then fan else 0) + bram) := rfl

/-- Geometry and service parameters, used conditionally on the storage and reduction branches. -/
structure ChildRequests where
  syncChild : String
  delayStages : Nat
  delayLength : Nat
  ramDepth : Nat
  ramColumns : Nat
  ramColumnWidth : Nat
  ramColumnBp : Int
  ramInitValue : Nat
  ramAsyncA : Bool
  ramAsyncB : Bool
  ramPortARatioBits : Nat
  ramAWrite : Bool
  ramAddressADelay : Nat
  ramAddressBDelay : Nat
  ramDataBDelay : Nat
  ramWriteBDelay : Nat
  ramReadDelay : Nat
  ramBankSelectorDelay : Nat
  ramReadBeforeWrite : Bool
  ramOptimization : String
  scalarMultipliers : Nat
  multiplierSigned : Bool
  multiplierComplexA : Bool
  multiplierComplexB : Bool
  multiplierWidth : Nat
  multiplierBp : Int
  multiplierDelay : Nat
  multiplierImplementation : String
  multiplierQuantization : String
  multiplierOverflow : String
  sumInputs : Nat
  sumLanes : Nat
  sumSigned : Bool
  sumBp : Int
  sumStageDelay : Nat
  conversionDelay : Nat

def childRequests (r : Resolved) : ChildRequests :=
  { syncChild := if r.taps = 1 then "" else if r.asyncMode then "sync_delay_en" else "sync_delay",
    delayStages := r.taps - 1, delayLength := depth r,
    ramDepth := depth r, ramColumns := components r * (r.taps - 1),
    ramColumnWidth := r.dataWidth, ramColumnBp := 0, ramInitValue := 0,
    ramAsyncA := false, ramAsyncB := false, ramPortARatioBits := 0, ramAWrite := false,
    ramAddressADelay := r.fanLatency, ramAddressBDelay := r.fanLatency,
    ramDataBDelay := r.fanLatency, ramWriteBDelay := r.fanLatency,
    ramReadDelay := r.bramLatency, ramBankSelectorDelay := portSelectDelay true r.fanLatency r.bramLatency,
    ramReadBeforeWrite := true,
    ramOptimization := r.bramOptimization,
    scalarMultipliers := components r * r.taps, multiplierSigned := true,
    multiplierComplexA := false, multiplierComplexB := false,
    multiplierWidth := r.dataWidth + r.coeffWidth,
    multiplierBp := (r.dataWidth : Int) - 1 + r.coeffBp,
    multiplierDelay := r.multLatency, multiplierImplementation := r.multiplierImplementation,
    multiplierQuantization := "Truncate", multiplierOverflow := "Wrap",
    sumInputs := r.taps, sumLanes := components r, sumSigned := true,
    sumBp := (r.dataWidth : Int) - 1 + r.coeffBp,
    sumStageDelay := r.addLatency, conversionDelay := 0 }

theorem multiplier_selector_forwarded (c : RawConfig) :
    (childRequests (resolve c)).multiplierImplementation = c.multiplierImplementation := rfl

theorem childRequests_ram_bank_selector_aligned (r : Resolved) :
    (childRequests r).ramBankSelectorDelay = readLatency r := rfl

structure FloatChildRequests where
  normalized : FloatRequest
  declaredScalarLanes : Nat
  multiplierVectorA : Nat
  multiplierVectorB : Nat
  converterVectors : Nat
  converterInputWidth : Int
  converterBinaryPoint : Int
  converterLatency : Int
  converterReceivesCustomWidths : Bool
  splitBusses : Int
  splitWidth : Int
  adderVectorCount : Nat
  adderStageLatency : Int

def floatChildRequests (c : RawConfig) : FloatChildRequests :=
  { normalized := normalizeFloat c,
    declaredScalarLanes := (if c.complexData then 2 else 1) * resolvedOutputs c * c.taps.toNat,
    multiplierVectorA := c.taps.toNat * components (resolve c),
    multiplierVectorB := c.taps.toNat * components (resolve c),
    converterVectors := c.taps.toNat * components (resolve c),
    converterInputWidth := c.coeffWidth, converterBinaryPoint := c.coeffBp,
    converterLatency := c.fixedFloatLatency, converterReceivesCustomWidths := true,
    splitBusses := c.taps,
    splitWidth := (if c.complexData then 2 else 1) * (resolvedOutputs c : Int) *
      ((normalizeFloat c).fraction + (normalizeFloat c).exponent),
    adderVectorCount := components (resolve c), adderStageLatency := c.addLatency }

theorem floating_child_requests_preserved (c : RawConfig) :
    (floatChildRequests c).multiplierVectorA = c.taps.toNat * components (resolve c) ∧
    (floatChildRequests c).multiplierVectorB = c.taps.toNat * components (resolve c) ∧
    (floatChildRequests c).converterVectors = c.taps.toNat * components (resolve c) ∧
    (floatChildRequests c).converterReceivesCustomWidths = true ∧
    (floatChildRequests c).converterLatency = c.fixedFloatLatency ∧
    (floatChildRequests c).adderVectorCount = components (resolve c) := by
  simp [floatChildRequests]

theorem complex_float_vector_counts (c : RawConfig) (h : c.complexData = true) :
    (floatChildRequests c).declaredScalarLanes = (floatChildRequests c).multiplierVectorA ∧
    (floatChildRequests c).converterVectors = c.taps.toNat * (2 * resolvedOutputs c) ∧
    (floatChildRequests c).adderVectorCount = 2 * resolvedOutputs c := by
  simp [floatChildRequests, components, resolve, h, Nat.mul_comm]

theorem public_interface_complete (r : Resolved) :
    inputPorts r = (if r.asyncMode then ["sync", "din", "coeffs", "en"]
      else ["sync", "din", "coeffs"]) ∧
    outputPorts r = (if r.asyncMode then ["sync_out", "dout", "dvalid"]
      else ["sync_out", "dout"]) := by
  cases h : r.asyncMode <;> simp [inputPorts, outputPorts, h]

theorem fixed_child_requests (r : Resolved) :
    (childRequests r).scalarMultipliers = components r * r.taps ∧
    (childRequests r).multiplierWidth = productWidth r ∧
    (childRequests r).multiplierBp = productBp r ∧
    (childRequests r).multiplierSigned = true ∧
    (childRequests r).multiplierComplexA = false ∧
    (childRequests r).multiplierComplexB = false ∧
    (childRequests r).sumInputs = r.taps ∧
    (childRequests r).sumLanes = components r ∧
    (childRequests r).conversionDelay = 0 := by
  simp [childRequests, productWidth, productBp]

theorem memory_child_requests (r : Resolved) :
    (childRequests r).ramInitValue = 0 ∧
    (childRequests r).ramAWrite = false ∧
    (childRequests r).ramAsyncA = false ∧
    (childRequests r).ramAsyncB = false ∧
    (childRequests r).ramReadBeforeWrite = true ∧
    (childRequests r).ramAddressADelay + (childRequests r).ramReadDelay = readLatency r ∧
    readLatency r + (childRequests r).ramWriteBDelay = writeLatency r := by
  simp [childRequests, readLatency, writeLatency]
  omega

theorem multiplier_input_width_conserved (r : Resolved) (ht : 1 ≤ r.taps) :
    dataBusWidth r + memoryBusWidth r = multiplierBusWidth r := by
  unfold memoryBusWidth multiplierBusWidth
  calc
    dataBusWidth r + dataBusWidth r * (r.taps - 1) =
        dataBusWidth r * (1 + (r.taps - 1)) := by
      rw [Nat.mul_add, Nat.mul_one]
    _ = dataBusWidth r * r.taps := by congr 1; omega

theorem feedback_width_conserved (r : Resolved) (ht : 2 ≤ r.taps) :
    dataBusWidth r + youngestWidth r = memoryBusWidth r := by
  unfold youngestWidth memoryBusWidth
  calc
    dataBusWidth r + dataBusWidth r * (r.taps - 2) =
        dataBusWidth r * (1 + (r.taps - 2)) := by
      rw [Nat.mul_add, Nat.mul_one]
    _ = dataBusWidth r * (r.taps - 1) := by congr 1; omega

theorem pipeline_latency_exact (r : Resolved) :
    totalLatency r = r.fanLatency + r.bramLatency + r.multLatency +
      ceilLog2 r.taps * r.addLatency := by
  simp [totalLatency, readLatency, arithmeticLatency, Nat.add_assoc]

theorem float_pipeline_latency_exact (r : Resolved) (f : FloatRequest) :
    floatTotalLatency r f = r.fanLatency + r.bramLatency + f.conversionLatency.toNat +
      r.multLatency + ceilLog2 r.taps * r.addLatency := by
  simp [floatTotalLatency, readLatency, arithmeticLatency, Nat.add_assoc]

/-!
## Pinned `CASPER-001` baseline witness (preserved byte-identically)
-/

/-- Complete parent Line records of the pinned fixed_to_float system422.
The final two incomplete records are deliberately distinct. No mask callback
invokes fixed_float_init.m, so no productive routing is silently substituted. -/
def floatConverterLines : List (Option Nat × Option Nat) :=
  [(some 423, some 550), (some 550, some 424), (some 424, none), (none, some 427)]

def completeFloatEdges : List (Nat × Nat) :=
  floatConverterLines.filterMap fun edge => do
    let source ← edge.1
    let destination ← edge.2
    pure (source, destination)

inductive FloatRouted : Nat → Prop where
  | input : FloatRouted 423
  | wire {source destination : Nat} :
      FloatRouted source → (source, destination) ∈ completeFloatEdges → FloatRouted destination

theorem complete_float_edges_exact :
    completeFloatEdges = [(423, 550), (550, 424)] := by decide

theorem no_fixed_to_float_output_driver :
    ∀ source, (source, 427) ∉ completeFloatEdges := by
  intro source
  simp [complete_float_edges_exact]

/-- This is a structural obstruction theorem, not a floating arithmetic result. -/
theorem fixed_to_float_output_unreachable : ¬ FloatRouted 427 := by
  intro h
  cases h with
  | wire _ edge => exact no_fixed_to_float_output_driver _ edge

theorem library_default_empty : plan libraryDefaults = .empty := by decide

theorem fallback_fixed_productive_shape :
    SourceAdmissible fallbackDefaults ∧
    plan fallbackDefaults = .fixed (resolve fallbackDefaults) := by decide

theorem negative_exponent_shape_supported :
    SourceAdmissible { fallbackDefaults with streams := 2, inputExp := -1, pfbExp := 0 } ∧
    (resolve { fallbackDefaults with streams := 2, inputExp := -1, pfbExp := 0 }).outputs = 1 := by
  decide

theorem one_tap_bypass (phases latency : Nat) :
    storage 1 phases latency = .bypass ∧ ceilLog2 1 = 0 := ⟨rfl, rfl⟩

theorem two_tap_single_word (r : Resolved) (h : r.taps = 2) :
    memoryBusWidth r = dataBusWidth r ∧ youngestWidth r = 0 := by
  simp [memoryBusWidth, youngestWidth, h]

theorem short_phase_registers (t p d : Nat) (ht : 1 < t)
    (h : p ≤ d ∨ p = 1 ∨ d = 0) : storage t p d = .registers := by
  simp [storage, Nat.not_le.mpr ht, h]

theorem longer_phase_ram (t p d : Nat) (ht : 1 < t)
    (hp : 1 < p) (hd : 0 < d) (h : d < p) : storage t p d = .ram := by
  simp [storage, Nat.not_le.mpr ht, Nat.not_le.mpr h, show p ≠ 1 by omega, Nat.ne_of_gt hd]

theorem empty_overrides_malformed_and_float :
    plan
      { fallbackDefaults with streams := -3, taps := 0, dataWidth := -5, floatingPoint := .on, fixedFloatLatency := -7 } = .empty := by decide

/-!
## MATLAB value equality (`isequal`/`isequaln`), UTF-16, 11 numeric/logical classes,
## scalar-cell `strcmp`, `same_state`/`save_state`, `reuse_block`, and callback order
-/

/-- The 11 MATLAB numeric and logical array classes. -/
inductive NumClass where
  | double | single
  | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical
  deriving DecidableEq

def numClassName : NumClass → String
  | .double => "double"
  | .single => "single"
  | .int8 => "int8"
  | .uint8 => "uint8"
  | .int16 => "int16"
  | .uint16 => "uint16"
  | .int32 => "int32"
  | .uint32 => "uint32"
  | .int64 => "int64"
  | .uint64 => "uint64"
  | .logical => "logical"

def allNumClasses : List NumClass :=
  [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64, .logical]

theorem eleven_numeric_logical_classes :
    allNumClasses.length = 11 ∧ (allNumClasses.map numClassName).Nodup := by decide

/-- Extended real scalar component supporting exact integers, ±∞, and NaN. -/
inductive RealVal where
  | int (n : Int)
  | posInf
  | negInf
  | nan
  deriving DecidableEq

/-- Complex MATLAB element `(re, im)`; pure real numbers have `im = .int 0`. -/
structure ComplexVal where
  re : RealVal
  im : RealVal := .int 0
  deriving DecidableEq

def realIsequal (a b : RealVal) : Bool :=
  match a, b with
  | .nan, _ => false
  | _, .nan => false
  | _, _ => a == b

def realIsequaln (a b : RealVal) : Bool := a == b

def complexIsequal (a b : ComplexVal) : Bool :=
  realIsequal a.re b.re && realIsequal a.im b.im

def complexIsequaln (a b : ComplexVal) : Bool :=
  realIsequaln a.re b.re && realIsequaln a.im b.im

/-- MATLAB UTF-16 code units for a Unicode scalar value. -/
def charUnits (c : Char) : List Nat :=
  let n := c.toNat
  if n < 65536 then [n]
  else [55296 + (n - 65536) / 1024, 56320 + (n - 65536) % 1024]

def readUnits : List Nat → Nat
  | [n] => n
  | [hi, lo] => 65536 + (hi - 55296) * 1024 + (lo - 56320)
  | _ => 0

theorem char_units_roundtrip (c : Char) : readUnits (charUnits c) = c.toNat := by
  unfold charUnits
  dsimp only
  split
  · rfl
  · change 65536 + (55296 + (c.toNat - 65536) / 1024 - 55296) * 1024 +
        (56320 + (c.toNat - 65536) % 1024 - 56320) = c.toNat
    omega

theorem utf16_boundaries :
    charUnits (Char.ofNat 65535) = [65535] ∧
    charUnits (Char.ofNat 65536) = [55296, 56320] ∧
    charUnits (Char.ofNat 1114111) = [56319, 57343] ∧
    charUnits 'O' ≠ charUnits 'o' := by decide

def utf16Units (s : String) : List Nat := s.toList.flatMap charUnits

/-- MATLAB `size`: at least 2 dimensions, with trailing singleton dimensions
beyond rank 2 stripped. Preserves distinct empty shapes `[0,0]`, `[1,0]`, `[0,1]`. -/
def normalizeShape (dims : List Nat) : List Nat :=
  match dims with
  | [] => [0, 0]
  | [a] => [1, a]
  | _ =>
      let rev := dims.reverse
      let rec dropOnes : List Nat → List Nat
        | 1 :: rest => if rest.length ≥ 2 then dropOnes rest else 1 :: rest
        | xs => xs
      (dropOnes rev).reverse

theorem distinct_empty_shapes :
    normalizeShape [0, 0] ≠ normalizeShape [1, 0] ∧
    normalizeShape [0, 0] ≠ normalizeShape [0, 1] ∧
    normalizeShape [1, 0] ≠ normalizeShape [0, 1] ∧
    normalizeShape [0, 0, 1] = [0, 0] ∧
    normalizeShape [0, 0, 2] = [0, 0, 2] := by decide

inductive MatlabVal where
  | num (cls : NumClass) (shape : List Nat) (data : List ComplexVal)
  | char (shape : List Nat) (units : List Nat)
  | cell (shape : List Nat) (elems : List MatlabVal)

def MatlabVal.intScalar (n : Int) : MatlabVal :=
  .num .double [1, 1] [⟨.int n, .int 0⟩]

def MatlabVal.typedScalar (cls : NumClass) (v : ComplexVal) : MatlabVal :=
  .num cls [1, 1] [v]

def MatlabVal.str (s : String) : MatlabVal :=
  let u := utf16Units s
  .char (if u.isEmpty then [0, 0] else [1, u.length]) u

def MatlabVal.cellRow (xs : List MatlabVal) : MatlabVal :=
  .cell (if xs.isEmpty then [0, 0] else [1, xs.length]) xs

def matlabClass : MatlabVal → String
  | .num cls _ _ => numClassName cls
  | .char _ _ => "char"
  | .cell _ _ => "cell"

def matlabSize : MatlabVal → List Nat
  | .num _ sh _ => normalizeShape sh
  | .char sh _ => normalizeShape sh
  | .cell sh _ => normalizeShape sh

def matlabIsEmpty (v : MatlabVal) : Bool :=
  (matlabSize v).any (· == 0)

def listAll2 {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => p x y && listAll2 p xs ys
  | _, _ => false

def unitsToComplex (us : List Nat) : List ComplexVal :=
  us.map fun u => ⟨.int (Int.ofNat u), .int 0⟩

def matlabIsequal : MatlabVal → MatlabVal → Bool
  | .num _ sh1 xs, .num _ sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && listAll2 complexIsequal xs ys
  | .char sh1 us, .char sh2 vs =>
      normalizeShape sh1 == normalizeShape sh2 && us == vs
  | .char sh1 us, .num _ sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && listAll2 complexIsequal (unitsToComplex us) ys
  | .num _ sh1 xs, .char sh2 vs =>
      normalizeShape sh1 == normalizeShape sh2 && listAll2 complexIsequal xs (unitsToComplex vs)
  | .cell sh1 xs, .cell sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && matlabIsequalList xs ys
  | _, _ => false
where
  matlabIsequalList : List MatlabVal → List MatlabVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => matlabIsequal x y && matlabIsequalList xs ys
    | _, _ => false

def matlabIsequaln : MatlabVal → MatlabVal → Bool
  | .num _ sh1 xs, .num _ sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && listAll2 complexIsequaln xs ys
  | .char sh1 us, .char sh2 vs =>
      normalizeShape sh1 == normalizeShape sh2 && us == vs
  | .char sh1 us, .num _ sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && listAll2 complexIsequaln (unitsToComplex us) ys
  | .num _ sh1 xs, .char sh2 vs =>
      normalizeShape sh1 == normalizeShape sh2 && listAll2 complexIsequaln xs (unitsToComplex vs)
  | .cell sh1 xs, .cell sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && matlabIsequalnList xs ys
  | _, _ => false
where
  matlabIsequalnList : List MatlabVal → List MatlabVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => matlabIsequaln x y && matlabIsequalnList xs ys
    | _, _ => false

/-- Exact `same_values` from `same_state.m:100-116`: checks `class` and `size`,
recursing inside cells and calling `isequaln` on leaves. -/
def sameValues : MatlabVal → MatlabVal → Bool
  | .cell sh1 xs, .cell sh2 ys =>
      normalizeShape sh1 == normalizeShape sh2 && sameValuesList xs ys
  | a, b =>
      matlabClass a == matlabClass b && matlabSize a == matlabSize b && matlabIsequaln a b
where
  sameValuesList : List MatlabVal → List MatlabVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => sameValues x y && sameValuesList xs ys
    | _, _ => false

theorem isequal_vs_isequaln_edge_cases :
    matlabIsequal (.typedScalar .double ⟨.nan, .int 0⟩) (.typedScalar .double ⟨.nan, .int 0⟩) = false ∧
    matlabIsequaln (.typedScalar .double ⟨.nan, .int 0⟩) (.typedScalar .double ⟨.nan, .int 0⟩) = true ∧
    matlabIsequal (.typedScalar .double ⟨.int 1, .nan⟩) (.typedScalar .double ⟨.int 1, .nan⟩) = false ∧
    matlabIsequaln (.typedScalar .double ⟨.int 1, .nan⟩) (.typedScalar .double ⟨.int 1, .nan⟩) = true ∧
    matlabIsequaln (.typedScalar .double ⟨.int 1, .nan⟩) (.typedScalar .double ⟨.int 2, .nan⟩) = false ∧
    matlabIsequaln (.typedScalar .double ⟨.int 1, .nan⟩) (.intScalar 1) = false ∧
    matlabIsequaln (.typedScalar .double ⟨.nan, .int 0⟩) (.typedScalar .double ⟨.int 0, .nan⟩) = false ∧
    matlabIsequal (.typedScalar .double ⟨.posInf, .int 0⟩) (.typedScalar .single ⟨.posInf, .int 0⟩) = true ∧
    matlabIsequal (.typedScalar .double ⟨.posInf, .int 0⟩) (.typedScalar .double ⟨.negInf, .int 0⟩) = false ∧
    matlabIsequal (.str "A") (.typedScalar .uint8 ⟨.int 65, .int 0⟩) = true ∧
    matlabIsequal (.str "\x02") (.intScalar 2) = true ∧
    sameValues (.str "\x02") (.intScalar 2) = false ∧
    sameValues (.typedScalar .double ⟨.int 2, .int 0⟩) (.typedScalar .single ⟨.int 2, .int 0⟩) = false ∧
    sameValues (.num .double [0, 0] []) (.num .double [1, 0] []) = false := by decide

/-- MATLAB `strcmp(val, target)`: matches an exact case-sensitive char vector
or a 1×1 scalar cell containing that exact char vector. -/
def matlabStrcmp (v : MatlabVal) (target : String) : Bool :=
  match v with
  | .char sh us => normalizeShape sh == matlabSize (.str target) && us == utf16Units target
  | .cell sh [elem] =>
      normalizeShape sh == [1, 1] &&
      match elem with
      | .char esh eus => normalizeShape esh == matlabSize (.str target) && eus == utf16Units target
      | _ => false
  | _ => false

theorem matlab_strcmp_scalar_cell :
    matlabStrcmp (.str "on") "on" = true ∧
    matlabStrcmp (.cell [1, 1] [.str "on"]) "on" = true ∧
    matlabStrcmp (.cell [1, 2] [.str "on", .str "on"]) "on" = false ∧
    matlabStrcmp (.cell [1, 1] [.cell [1, 1] [.str "on"]]) "on" = false ∧
    matlabStrcmp (.str "ON") "on" = false ∧
    matlabStrcmp (.str "custom") "custom" = true ∧
    matlabStrcmp (.cell [1, 1] [.str "custom"]) "custom" = true := by decide

/-- Exact `floating_point` predicate from `pfb_fir_taps_init.m:91-92`. -/
def evalFloatingPoint (v : MatlabVal) : Bool :=
  matlabStrcmp v "on" ||
  match v with
  | .num _ sh [x] => normalizeShape sh == [1, 1] && complexIsequal x ⟨.int 1, .int 0⟩
  | _ => false

/-- Exact `float_type` custom predicate from `pfb_fir_taps_init.m:98`. -/
def evalCustomFloatType (v : MatlabVal) : Bool :=
  matlabIsequal v (.intScalar 2) || matlabStrcmp v "custom"

theorem eval_float_selectors_exact :
    evalFloatingPoint (.str "on") = true ∧
    evalFloatingPoint (.cell [1, 1] [.str "on"]) = true ∧
    evalFloatingPoint (.typedScalar .logical ⟨.int 1, .int 0⟩) = true ∧
    evalFloatingPoint (.typedScalar .uint8 ⟨.int 1, .int 0⟩) = true ∧
    evalFloatingPoint (.str "\x01") = false ∧
    evalFloatingPoint (.typedScalar .double ⟨.int 1, .nan⟩) = false ∧
    evalCustomFloatType (.intScalar 2) = true ∧
    evalCustomFloatType (.typedScalar .int32 ⟨.int 2, .int 0⟩) = true ∧
    evalCustomFloatType (.str "\x02") = true ∧
    evalCustomFloatType (.str "custom") = true ∧
    evalCustomFloatType (.cell [1, 1] [.str "custom"]) = true ∧
    evalCustomFloatType (.str "Custom") = false ∧
    evalCustomFloatType (.typedScalar .double ⟨.int 2, .nan⟩) = false := by decide

/-- Exact ordered `defaults` cell from `pfb_fir_taps_init.m:28-50`. -/
def pfbDefaultsCell : List (String × MatlabVal) :=
  [ ("n_streams", .intScalar 1),
    ("n_inputs", .intScalar 2),
    ("pfb_size", .intScalar 5),
    ("n_taps", .intScalar 4),
    ("n_bits_data", .intScalar 8),
    ("n_bits_coeff", .intScalar 12),
    ("bin_pt_coeff", .intScalar 11),
    ("complex", .str "off"),
    ("floating_point", .str "off"),
    ("float_type", .str "single"),
    ("exp_width", .intScalar 8),
    ("frac_width", .intScalar 24),
    ("fixed_float_latency", .intScalar 0),
    ("async", .str "on"),
    ("mult_latency", .intScalar 3),
    ("add_latency", .intScalar 2),
    ("fan_latency", .intScalar 2),
    ("bram_latency", .intScalar 2),
    ("multiplier_implementation", .str "behavioral HDL"),
    ("bram_optimization", .str "Area"),
    ("block_version", .intScalar 6) ]

/-- Exact 20-parameter call order from `pfbs_system_root.xml` SID 41 Mask Initialization. -/
def maskCallbackOrder : List String :=
  [ "n_streams", "n_inputs", "pfb_size", "n_taps",
    "n_bits_data", "n_bits_coeff", "bin_pt_coeff",
    "floating_point", "float_type", "exp_width", "frac_width", "fixed_float_latency",
    "complex", "async",
    "mult_latency", "add_latency", "bram_latency", "fan_latency",
    "multiplier_implementation", "bram_optimization" ]

/-- Exact `get_var` lookup from `get_var.m:34-45`: first matching key wins; else defaults; else NaN. -/
def getVarFrom (name : String) (args defaults : List (String × MatlabVal)) : MatlabVal :=
  match args.find? (fun p => p.1 == name) with
  | some p => p.2
  | none =>
      match defaults.find? (fun p => p.1 == name) with
      | some p => p.2
      | none => .typedScalar .double ⟨.nan, .int 0⟩

theorem getVar_first_match_wins (name : String) (v1 v2 : MatlabVal)
    (rest defaults : List (String × MatlabVal)) :
    getVarFrom name ((name, v1) :: (name, v2) :: rest) defaults = v1 := by
  simp [getVarFrom]

/-- Flatten key/value pairs into MATLAB's `varargin` cell row. -/
def flattenPairs : List (String × MatlabVal) → List MatlabVal
  | [] => []
  | (k, v) :: rest => .str k :: v :: flattenPairs rest

/-- Exact `state_args` from `pfb_fir_taps_init.m:54`. -/
def pfbStateArgs (varargin : List (String × MatlabVal)) : List MatlabVal :=
  [.str "defaults", .cellRow (flattenPairs pfbDefaultsCell),
   .str "draw_version", .intScalar 6,
   .str "drawing_version", .intScalar 3] ++ flattenPairs varargin

structure CacheState where
  stateHash : Option Nat
  snapshotVersion : Option Nat
  snapshot : Option MatlabVal
  parameters : List (String × MatlabVal)
  persistent : Bool

def invalidateCache (u : CacheState) : CacheState :=
  { u with stateHash := none }

def saveCache (hash : MatlabVal → Nat) (isLib : Bool)
    (varargin : List (String × MatlabVal)) : CacheState :=
  let key := MatlabVal.cellRow (pfbStateArgs varargin)
  if isLib then
    ⟨none, none, none, varargin, true⟩
  else
    ⟨some (hash key), some 3, some key, varargin, true⟩

def sameStateCheck (hash : MatlabVal → Nat) (u : CacheState)
    (varargin : List (String × MatlabVal)) : Bool :=
  let key := MatlabVal.cellRow (pfbStateArgs varargin)
  u.snapshotVersion == some 3 &&
  u.stateHash == some (hash key) &&
  match u.snapshot with
  | some saved => sameValues saved key
  | none => false

theorem sameState_after_invalidate (hash : MatlabVal → Nat) (u : CacheState)
    (args : List (String × MatlabVal)) :
    sameStateCheck hash (invalidateCache u) args = false := by
  simp [sameStateCheck, invalidateCache]

theorem sameState_library_always_misses (hash : MatlabVal → Nat)
    (a b : List (String × MatlabVal)) :
    sameStateCheck hash (saveCache hash true a) b = false := by
  simp [sameStateCheck, saveCache]

theorem sameState_collision_misses (hash : MatlabVal → Nat) (u : CacheState)
    (args : List (String × MatlabVal)) (saved : MatlabVal)
    (hs : u.snapshot = some saved)
    (hd : sameValues saved (MatlabVal.cellRow (pfbStateArgs args)) = false) :
    sameStateCheck hash u args = false := by
  simp [sameStateCheck, hs, hd]

theorem sameValues_self_class_mismatch (hash : MatlabVal → Nat)
    (c1 c2 : NumClass) (h : c1 ≠ c2) :
    sameStateCheck hash
      (saveCache hash false [("n_taps", .typedScalar c1 ⟨.int 4, .int 0⟩)])
      [("n_taps", .typedScalar c2 ⟨.int 4, .int 0⟩)] = false := by
  apply sameState_collision_misses hash _ _ _ rfl
  cases c1 <;> cases c2 <;> first | exact absurd rfl h | decide

/-!
## `reuse_block` parameter preservation and structural netlist / drawing model
-/

abbrev BlockParams := List (String × String)

structure ChildBlock where
  name : String
  ref : String
  params : BlockParams
  deriving DecidableEq

def setParamPair (ps : BlockParams) (k v : String) : BlockParams :=
  match ps with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setParamPair rest k v

def applyParams (base updates : BlockParams) : BlockParams :=
  updates.foldl (fun acc p => setParamPair acc p.1 p.2) base

def lookupParam (ps : BlockParams) (k : String) : Option String :=
  (ps.find? (fun p => p.1 == k)).map Prod.snd

theorem lookupParam_setParamPair_self (ps : BlockParams) (k v : String) :
    lookupParam (setParamPair ps k v) k = some v := by
  induction ps with
  | nil => simp [setParamPair, lookupParam]
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h; simp [setParamPair, lookupParam]
      · rw [setParamPair]
        simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, lookupParam, List.find?_cons]
        exact ih

theorem lookupParam_setParamPair_other (ps : BlockParams) (k k0 v : String) (hne : k0 ≠ k) :
    lookupParam (setParamPair ps k v) k0 = lookupParam ps k0 := by
  induction ps with
  | nil => simp [setParamPair, lookupParam, Ne.symm hne]
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      by_cases h1 : k' = k
      · subst h1
        simp [setParamPair, lookupParam, Ne.symm hne]
      · by_cases h2 : k' = k0
        · subst h2
          simp [setParamPair, lookupParam, h1]
        · simp only [setParamPair, beq_iff_eq, h1, ↓reduceIte, lookupParam, List.find?_cons,
            beq_false_of_ne h2]
          exact ih

theorem applyParams_preserves_omitted (base updates : BlockParams) (k : String)
    (h : updates.all (fun p => p.1 != k) = true) :
    lookupParam (applyParams base updates) k = lookupParam base k := by
  induction updates generalizing base with
  | nil => rfl
  | cons u rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
      change lookupParam (applyParams (setParamPair base u.1 u.2) rest) k = lookupParam base k
      rw [ih (setParamPair base u.1 u.2) h.2]
      exact lookupParam_setParamPair_other base u.1 k u.2 (Ne.symm h.1)

/-- Exact `reuse_block` semantics from `reuse_block.m:60-150`: reuses an
existing child with matching case-insensitive `ref`, preserving all omitted
parameters; otherwise replaces from `templateDefaults`. -/
def reuseBlock (existing : Option ChildBlock) (name ref : String)
    (templateDefaults updates : BlockParams) : ChildBlock :=
  match existing with
  | some blk =>
      if blk.ref.toLower == ref.toLower then
        { blk with params := applyParams blk.params updates }
      else
        ⟨name, ref, applyParams templateDefaults updates⟩
  | none =>
      ⟨name, ref, applyParams templateDefaults updates⟩

theorem reuseBlock_preserves_omitted (blk : ChildBlock) (name ref : String)
    (tpl updates : BlockParams) (k : String)
    (href : blk.ref.toLower = ref.toLower)
    (homit : updates.all (fun p => p.1 != k) = true) :
    lookupParam (reuseBlock (some blk) name ref tpl updates).params k = lookupParam blk.params k := by
  simp [reuseBlock, href, applyParams_preserves_omitted blk.params updates k homit]

theorem reuseBlock_replaces_mismatched_ref (blk : ChildBlock) (name ref : String)
    (tpl updates : BlockParams) (href : blk.ref.toLower ≠ ref.toLower) :
    reuseBlock (some blk) name ref tpl updates = ⟨name, ref, applyParams tpl updates⟩ := by
  simp [reuseBlock, href]

/-- Structural wire `(srcBlock, srcPort, dstBlock, dstPort)` in the generated subsystem. -/
structure Wire where
  srcBlock : String
  srcPort : Nat
  dstBlock : String
  dstPort : Nat
  deriving DecidableEq

structure Drawing where
  nodes : List ChildBlock
  wires : List Wire
  deriving DecidableEq

def nodeNames (d : Drawing) : List String := d.nodes.map ChildBlock.name

def findNode (d : Drawing) (name : String) : Option ChildBlock :=
  d.nodes.find? (fun b => b.name == name)

/-- Helper matching `prepend_history` (`pfb_fir_taps_init.m:559-574`):
emits `Slice` + `Concat` ONLY when `historyWidth > wordWidth` (`n_taps ≥ 3`). -/
def prependHistoryDrawing (name sampleBlk : String) (samplePort : Nat)
    (histBlk : String) (histPort historyWidth wordWidth : Nat) :
    List ChildBlock × List Wire × String × Nat :=
  if historyWidth > wordWidth then
    let yName := name ++ "_youngest"
    let nodes :=
      [ ⟨yName, "xbsIndex_r4/Slice",
          [("nbits", toString (historyWidth - wordWidth)),
           ("mode", "Upper Bit Location + Width"),
           ("bit1", "0"), ("base1", "MSB of Input")]⟩,
        ⟨name, "xbsIndex_r4/Concat", [("num_inputs", "2")]⟩ ]
    let wires :=
      [ ⟨histBlk, histPort, yName, 1⟩,
        ⟨sampleBlk, samplePort, name, 1⟩,
        ⟨yName, 1, name, 2⟩ ]
    (nodes, wires, name, 1)
  else
    ([], [], sampleBlk, samplePort)

/-- Helper matching `phase_registers` (`pfb_fir_taps_init.m:522-557`). -/
def phaseRegistersDrawing (dataBlk : String) (asyncMode : Bool)
    (phaseCount phaseBits historyWidth wordWidth : Nat) :
    List ChildBlock × List Wire × String × Nat :=
  let perPhase := (List.range phaseCount).map fun phase =>
    let tag := toString phase
    let regName := "phase_history" ++ tag
    let (selNodes, selWires, weBlk) : List ChildBlock × List Wire × Option String :=
      if phaseCount > 1 then
        let addrName := "phase_addr" ++ tag
        let matchName := "phase_select" ++ tag
        let baseNodes :=
          [ ⟨addrName, "xbsIndex_r4/Constant",
              [("const", tag), ("arith_type", "Unsigned"),
               ("n_bits", toString phaseBits), ("bin_pt", "0")]⟩,
            ⟨matchName, "xbsIndex_r4/Relational", [("mode", "a=b"), ("latency", "0")]⟩ ]
        let baseWires :=
          [ ⟨"counter", 1, matchName, 1⟩,
            ⟨addrName, 1, matchName, 2⟩ ]
        if asyncMode then
          let qualName := "phase_write" ++ tag
          (baseNodes ++ [⟨qualName, "xbsIndex_r4/Logical",
              [("logical_function", "AND"), ("inputs", "2"), ("latency", "0")]⟩],
           baseWires ++ [⟨matchName, 1, qualName, 1⟩, ⟨"en", 1, qualName, 2⟩],
           some qualName)
        else
          (baseNodes, baseWires, some matchName)
      else
        ([], [], if asyncMode then some "en" else none)
    let regEn := if weBlk.isSome then "on" else "off"
    let regNode := ⟨regName, "xbsIndex_r4/Register", [("en", regEn), ("rst", "off")]⟩
    let (pNodes, pWires, updBlk, updPort) :=
      prependHistoryDrawing ("phase_data" ++ tag) dataBlk 1 regName 1 historyWidth wordWidth
    let regWires :=
      [⟨updBlk, updPort, regName, 1⟩] ++
      match weBlk with
      | some w => [⟨w, 1, regName, 2⟩]
      | none => []
    (selNodes ++ [regNode] ++ pNodes, selWires ++ pWires ++ regWires)
  let nodes0 := (perPhase.map Prod.fst).flatten
  let wires0 := (perPhase.map Prod.snd).flatten
  if phaseCount = 1 then
    (nodes0, wires0, "phase_history0", 1)
  else
    let muxNode := ⟨"phase_history", "xbsIndex_r4/Mux",
      [("inputs", toString phaseCount), ("latency", "0")]⟩
    let muxWires :=
      ⟨"counter", 1, "phase_history", 1⟩ ::
      (List.range phaseCount).map fun phase =>
        ⟨"phase_history" ++ toString phase, 1, "phase_history", phase + 2⟩
    (nodes0 ++ [muxNode], wires0 ++ muxWires, "phase_history", 1)

/-- Helper matching the `for age = history_latency:-1:1` forwarding network in
`pfb_fir_taps_init.m:338-364`. -/
def ramForwardingLoop (asyncMode : Bool) (historyLatency historyWidth wordWidth : Nat) :
    Nat → String → Nat → List ChildBlock × List Wire × String × Nat
  | 0, hBlk, hPort => ([], [], hBlk, hPort)
  | age + 1, hBlk, hPort =>
      let curAge := age + 1
      let tag := toString curAge
      let pPhase := "prior_phase" ++ tag
      let pPhaseNode := ⟨pPhase, "xbsIndex_r4/Delay",
        [("latency", tag), ("reg_retiming", "off")]⟩
      let pPhaseWire := ⟨"daddr", 1, pPhase, 1⟩
      let (enNodes, enWires, priorEnBlk) : List ChildBlock × List Wire × Option String :=
        if asyncMode then
          let pVal := "prior_valid" ++ tag
          ([⟨pVal, "xbsIndex_r4/Delay", [("latency", tag), ("reg_retiming", "off")]⟩],
           [⟨"den0", 1, pVal, 1⟩],
           some pVal)
        else ([], [], none)
      let mName := "phase_match" ++ tag
      let mNode := ⟨mName, "xbsIndex_r4/Relational", [("mode", "a=b"), ("latency", "0")]⟩
      let mWires := [⟨"daddr", 1, mName, 1⟩, ⟨pPhase, 1, mName, 2⟩]
      let (qNodes, qWires, hitBlk) : List ChildBlock × List Wire × String :=
        match priorEnBlk with
        | some pe =>
            let qName := "accepted_match" ++ tag
            ([⟨qName, "xbsIndex_r4/Logical",
                [("logical_function", "AND"), ("inputs", "2"), ("latency", "0")]⟩],
             [⟨mName, 1, qName, 1⟩, ⟨pe, 1, qName, 2⟩],
             qName)
        | none => ([], [], mName)
      let (fNodes, fWires, fwdBlk, fwdPort) : List ChildBlock × List Wire × String × Nat :=
        if curAge = historyLatency then
          ([], [], "collision_data", 1)
        else
          let pData := "prior_data" ++ tag
          let pdNode := ⟨pData, "xbsIndex_r4/Delay",
            [("latency", tag), ("reg_retiming", "off")]⟩
          let pdWire := ⟨"ddin", 1, pData, 1⟩
          let (ppNodes, ppWires, fb, fp) :=
            prependHistoryDrawing ("forward_data" ++ tag) pData 1 hBlk hPort historyWidth wordWidth
          (pdNode :: ppNodes, pdWire :: ppWires, fb, fp)
      let muxName := "history_mux" ++ tag
      let muxNode := ⟨muxName, "xbsIndex_r4/Mux", [("inputs", "2"), ("latency", "0")]⟩
      let muxWires :=
        [⟨hitBlk, 1, muxName, 1⟩, ⟨hBlk, hPort, muxName, 2⟩, ⟨fwdBlk, fwdPort, muxName, 3⟩]
      let (restNodes, restWires, finalBlk, finalPort) :=
        ramForwardingLoop asyncMode historyLatency historyWidth wordWidth age muxName 1
      ([pPhaseNode] ++ enNodes ++ [mNode] ++ qNodes ++ fNodes ++ [muxNode] ++ restNodes,
       [pPhaseWire] ++ enWires ++ mWires ++ qWires ++ fWires ++ muxWires ++ restWires,
       finalBlk, finalPort)

def syncStageDrawing (r : Resolved) (f : FloatRequest) : List ChildBlock × List Wire :=
  let histLat := readLatency r
  let redLat := ceilLog2 r.taps * r.addLatency
  let ffl := if f.enabled then f.conversionLatency.toNat else 0
  let nodes :=
    [ ⟨"sync", "built-in/Inport", [("Port", "1")]⟩,
      ⟨"dsync0", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString histLat)]⟩ ] ++
    (if 0 < ffl then
      [ ⟨"dsync_ffl", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString ffl)]⟩ ]
     else []) ++
    [ ⟨"dsync1", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString r.multLatency)]⟩,
      ⟨"dsync2", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString redLat)]⟩,
      ⟨"sync_out", "built-in/Outport", [("Port", "1")]⟩ ]
  let wires :=
    (if 0 < ffl then
      [ ⟨"dsync0", 1, "dsync_ffl", 1⟩, ⟨"dsync_ffl", 1, "dsync1", 1⟩ ]
     else
      [ ⟨"dsync0", 1, "dsync1", 1⟩ ]) ++
    [ ⟨"dsync1", 1, "dsync2", 1⟩, ⟨"dsync2", 1, "sync_out", 1⟩ ]
  (nodes, wires)

def dinStageDrawing (r : Resolved) : List ChildBlock × List Wire × String :=
  let histLat := readLatency r
  let base := [ ⟨"din", "built-in/Inport", [("Port", "2")]⟩,
                ⟨"ddin", "xbsIndex_r4/Delay", [("reg_retiming", "off"), ("latency", toString histLat)]⟩ ]
  if r.taps > 1 then
    (base ++ [⟨"data_bits", "xbsIndex_r4/Reinterpret",
        [("force_arith_type", "on"), ("arith_type", "Unsigned"),
         ("force_bin_pt", "on"), ("bin_pt", "0")]⟩],
     [⟨"din", 1, "data_bits", 1⟩, ⟨"data_bits", 1, "ddin", 1⟩],
     "data_bits")
  else
    (base, [⟨"din", 1, "ddin", 1⟩], "din")

def coeffInStageDrawing (r : Resolved) : List ChildBlock × List Wire :=
  ([ ⟨"coeffs", "built-in/Inport", [("Port", "3")]⟩,
     ⟨"dcoeffs", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString (readLatency r))]⟩ ],
   [⟨"coeffs", 1, "dcoeffs", 1⟩])

def enStageDrawing (r : Resolved) (f : FloatRequest) : List ChildBlock × List Wire :=
  if r.asyncMode then
    let histLat := readLatency r
    let redLat := ceilLog2 r.taps * r.addLatency
    let ffl := if f.enabled then f.conversionLatency.toNat else 0
    ([ ⟨"en", "built-in/Inport", [("Port", "4")]⟩,
       ⟨"den0", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString histLat)]⟩ ] ++
     (if 0 < ffl then
       [⟨"den_ffl", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString ffl)]⟩]
      else []) ++
     [ ⟨"den1", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString r.multLatency)]⟩,
       ⟨"den2", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString redLat)]⟩ ],
     [ ⟨"en", 1, "den0", 1⟩ ] ++
     (if 0 < ffl then
       [ ⟨"den0", 1, "den_ffl", 1⟩, ⟨"den_ffl", 1, "den1", 1⟩ ]
      else
       [ ⟨"den0", 1, "den1", 1⟩ ]) ++
     [ ⟨"den1", 1, "den2", 1⟩ ])
  else ([], [])

/-- Stage zero denotes the raw wire. The last qualifier keeps the public
internal name used by the previous drawing. -/
def syncSource (r : Resolved) (k : Nat) : String :=
  if k = 0 then "sync"
  else if r.asyncMode then
    if k = r.taps - 1 then "accepted_sync" else "accepted_sync" ++ toString k
  else "sync_delay" ++ toString k

def syncDelayStage (r : Resolved) (i : Nat) : List ChildBlock × List Wire :=
  let name := "sync_delay" ++ toString (i + 1)
  let out := syncSource r (i + 1)
  let ref := if r.asyncMode then "casper_library_delays/sync_delay_en"
             else "casper_library_delays/sync_delay"
  let delay : ChildBlock := ⟨name, ref, [("DelayLen", toString (depth r))]⟩
  let input : Wire := ⟨syncSource r i, 1, name, 1⟩
  if r.asyncMode then
    ([delay, ⟨out, "xbsIndex_r4/Logical",
       [("logical_function", "AND"), ("inputs", "2"), ("latency", "0")]⟩],
     [input, ⟨"en", 1, name, 2⟩, ⟨name, 1, out, 1⟩, ⟨"en", 1, out, 2⟩])
  else ([delay], [input])

def syncDelayDrawing (r : Resolved) : List ChildBlock × List Wire :=
  let stages := List.range (r.taps - 1)
  (stages.flatMap fun i => (syncDelayStage r i).1,
   (stages.flatMap fun i => (syncDelayStage r i).2) ++ [⟨syncSource r (r.taps - 1), 1, "dsync0", 1⟩])

theorem sync_delay_stage_wiring (r : Resolved) (i : Nat) (hi : i < r.taps - 1)
    (ha : r.asyncMode = true) :
    let name := "sync_delay" ++ toString (i + 1)
    let out := syncSource r (i + 1)
    ⟨name, "casper_library_delays/sync_delay_en", [("DelayLen", toString (depth r))]⟩ ∈
      (syncDelayDrawing r).1 ∧
    ∀ w ∈ ([⟨syncSource r i, 1, name, 1⟩, ⟨"en", 1, name, 2⟩,
            ⟨name, 1, out, 1⟩, ⟨"en", 1, out, 2⟩] : List Wire), w ∈ (syncDelayDrawing r).2 := by
  constructor
  · exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [syncDelayStage, ha]⟩
  · intro w hw
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, by simpa only [syncDelayStage, ha, ↓reduceIte] using hw⟩)

def historyStageDrawing (r : Resolved) (dataInBlk : String) :
    List ChildBlock × List Wire × String :=
  if r.taps = 1 then ([], [], "ddin")
  else
    let histLat := readLatency r
    let wordWidth := components r * r.dataWidth
    let historyWidth := (r.taps - 1) * wordWidth
    let phaseBits := addressWidth r
    let phaseCount := depth r
    let (cntNodes, cntWires) : List ChildBlock × List Wire :=
      if phaseCount > 1 then
        ([⟨"counter", "xbsIndex_r4/Counter",
            [("cnt_type", "Free Running"), ("operation", "Up"), ("start_count", "0"),
             ("cnt_by_val", "1"), ("arith_type", "Unsigned"), ("n_bits", toString phaseBits),
             ("bin_pt", "0"), ("rst", "on"), ("en", if r.asyncMode then "on" else "off")]⟩],
         [⟨"sync", 1, "counter", 1⟩] ++ if r.asyncMode then [⟨"en", 1, "counter", 2⟩] else [])
      else ([], [])
    let (stNodes, stWires, hBlk, hPort) : List ChildBlock × List Wire × String × Nat :=
      match historyStorage r with
      | .registers =>
          let (prNodes, prWires, hb, hp) :=
            phaseRegistersDrawing dataInBlk r.asyncMode phaseCount phaseBits historyWidth wordWidth
          let alignNode := ⟨"history_align", "xbsIndex_r4/Delay",
            [("latency", toString histLat), ("reg_retiming", "off")]⟩
          (prNodes ++ [alignNode], prWires ++ [⟨hb, hp, "history_align", 1⟩], "history_align", 1)
      | .ram =>
          let daddrNode := ⟨"daddr", "xbsIndex_r4/Delay",
            [("latency", toString histLat), ("reg_retiming", "off")]⟩
          let neverNode := ⟨"never", "xbsIndex_r4/Constant",
            [("const", "0"), ("arith_type", "Boolean")]⟩
          let ramNode := ⟨"tap_delays", "casper_library_bus/bus_dual_port_ram",
            [("max_fanout", "1"), ("mem_type", "Block RAM"),
             ("bram_optimization", r.bramOptimization),
             ("async_a", "off"), ("async_b", "off"), ("misc", "off"),
             ("bram_latency", toString r.bramLatency), ("fan_latency", toString r.fanLatency),
             ("addra_register", "on"), ("dina_register", "off"), ("wea_register", "off"),
             ("ena_register", "off"), ("addrb_register", "on"), ("dinb_register", "on"),
             ("web_register", "on"), ("enb_register", "off")]⟩
          let unusedNode := ⟨"unused_ram_din", "xbsIndex_r4/Constant",
            [("const", "0"), ("arith_type", "Unsigned"), ("n_bits", toString historyWidth)]⟩
          let (weNodes, weWires) : List ChildBlock × List Wire :=
            if r.asyncMode then
              ([], [⟨"den0", 1, "tap_delays", 6⟩])
            else
              ([⟨"always", "xbsIndex_r4/Constant", [("const", "1"), ("arith_type", "Boolean")]⟩],
               [⟨"always", 1, "tap_delays", 6⟩])
          let arnoldNode := ⟨"arnold", "built-in/Terminator", []⟩
          let collNode := ⟨"collision_data", "xbsIndex_r4/Delay",
            [("latency", toString histLat), ("reg_retiming", "off")]⟩
          let (fwdNodes, fwdWires, fhBlk, fhPort) :=
            ramForwardingLoop r.asyncMode histLat historyWidth wordWidth histLat "tap_delays" 1
          let (whNodes, whWires, whBlk, whPort) :=
            prependHistoryDrawing "bram_din" "ddin" 1 fhBlk fhPort historyWidth wordWidth
          ( [daddrNode, neverNode, ramNode, unusedNode] ++ weNodes ++
            [arnoldNode, collNode] ++ fwdNodes ++ whNodes,
            [ ⟨"counter", 1, "daddr", 1⟩,
              ⟨"counter", 1, "tap_delays", 1⟩,
              ⟨"unused_ram_din", 1, "tap_delays", 2⟩,
              ⟨"never", 1, "tap_delays", 3⟩,
              ⟨"daddr", 1, "tap_delays", 4⟩ ] ++ weWires ++
            [ ⟨"tap_delays", 2, "arnold", 1⟩ ] ++ fwdWires ++ whWires ++
            [ ⟨whBlk, whPort, "collision_data", 1⟩,
              ⟨whBlk, whPort, "tap_delays", 5⟩ ],
            fhBlk, fhPort)
      | .bypass => ([], [], "ddin", 1)
    let concatNode := ⟨"mult_din", "xbsIndex_r4/Concat", [("num_inputs", "2")]⟩
    let concatWires := [⟨"ddin", 1, "mult_din", 1⟩, ⟨hBlk, hPort, "mult_din", 2⟩]
    (cntNodes ++ stNodes ++ [concatNode], cntWires ++ stWires ++ concatWires, "mult_din")

def floatMultBlock (r : Resolved) (f : FloatRequest) : ChildBlock :=
  let prodCount := r.taps * components r
  let floatTypeSel := if f.custom then "custom" else "single"
  ⟨"bus_mult", "casper_library_bus/bus_mult",
   [("n_bits_a", toString r.dataWidth), ("bin_pt_a", "0"), ("type_a", "0"), ("cmplx_a", "off"),
    ("n_bits_b", toString r.dataWidth), ("bin_pt_b", "0"), ("type_b", "0"), ("cmplx_b", "off"),
    ("n_bits_out", toString r.dataWidth), ("bin_pt_out", "0"), ("type_out", "0"),
    ("floating_point", "on"), ("float_type", floatTypeSel),
    ("exp_width", toString f.exponent), ("frac_width", toString f.fraction),
    ("input_vec_a", toString prodCount), ("input_vec_b", toString prodCount),
    ("quantization", "0"), ("overflow", "0"),
    ("mult_latency", toString r.multLatency), ("add_latency", "0"), ("conv_latency", "0"),
    ("max_fanout", "1"), ("fan_latency", "0"),
    ("multiplier_implementation", r.multiplierImplementation), ("misc", "off")]⟩

def fixedMultBlock (r : Resolved) (f : FloatRequest) : ChildBlock :=
  ⟨"bus_mult", "casper_library_bus/bus_mult",
   [("bin_pt_a", toString (r.dataWidth - 1)), ("type_a", "1"), ("cmplx_a", "off"),
    ("bin_pt_b", toString r.coeffBp), ("type_b", "1"), ("cmplx_b", "off"),
    ("n_bits_out", toString (productWidth r)), ("bin_pt_out", toString (productBp r)), ("type_out", "1"),
    ("floating_point", "off"), ("float_type", "single"),
    ("exp_width", toString f.exponent), ("frac_width", toString f.fraction),
    ("quantization", "0"), ("overflow", "0"),
    ("mult_latency", toString r.multLatency), ("add_latency", "0"), ("conv_latency", "0"),
    ("max_fanout", "1"), ("fan_latency", "0"),
    ("multiplier_implementation", r.multiplierImplementation), ("misc", "off")]⟩

def floatConvertBlock (f : FloatRequest) (lane : Nat) : ChildBlock :=
  let floatPrec := if f.custom then "Custom" else "Single"
  ⟨"coeff_float_" ++ toString lane, "xbsIndex_r4/Convert",
   [("gui_display_data_type", "Floating-point"), ("arith_type", "Floating-point"),
    ("float_type", floatPrec), ("exp_bits", toString f.exponent),
    ("fraction_bits", toString f.fraction), ("latency", toString f.conversionLatency.toNat)]⟩

def arithStageDrawing (r : Resolved) (f : FloatRequest) (multDataBlk : String) :
    List ChildBlock × List Wire :=
  let compCount := components r
  let prodCount := r.taps * compCount
  if f.enabled then
    let ffl := f.conversionLatency.toNat
    let floatTypeSel := if f.custom then "custom" else "single"
    let (fflNodes, fflWires) : List ChildBlock × List Wire :=
      if 0 < ffl then
        ([⟨"mult_del_ffl", "xbsIndex_r4/Delay", [("reg_retiming", "on"), ("latency", toString ffl)]⟩],
         [⟨multDataBlk, 1, "mult_del_ffl", 1⟩, ⟨"mult_del_ffl", 1, "bus_mult", 1⟩])
      else ([], [⟨multDataBlk, 1, "bus_mult", 1⟩])
    let splitNode := ⟨"coeff_split", "casper_library_flow_control/bus_expand",
      [("mode", "divisions of equal size"), ("outputNum", toString prodCount),
       ("outputWidth", toString r.coeffWidth), ("outputBinaryPt", toString r.coeffBp),
       ("outputArithmeticType", "1")]⟩
    let busNode := ⟨"coeff_float_bus", "casper_library_flow_control/bus_create",
      [("inputNum", toString prodCount)]⟩
    let convNodes := (List.range prodCount).map fun idx => floatConvertBlock f (idx + 1)
    let convWires :=
      ⟨"dcoeffs", 1, "coeff_split", 1⟩ ::
      ((List.range prodCount).flatMap fun idx =>
        let lane := idx + 1
        let cname := "coeff_float_" ++ toString lane
        [⟨"coeff_split", lane, cname, 1⟩, ⟨cname, 1, "coeff_float_bus", lane⟩]) ++
      [⟨"coeff_float_bus", 1, "bus_mult", 2⟩]
    let (addNodes, addWires) : List ChildBlock × List Wire :=
      if r.taps > 1 then
        ([ ⟨"tap_split", "casper_library_flow_control/bus_expand",
             [("mode", "divisions of equal size"), ("outputNum", toString r.taps),
              ("outputWidth", toString (compCount * r.dataWidth)),
              ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]⟩,
           ⟨"bus_adder_tree", "casper_library_bus/bus_adder_tree",
             [("n_busses", toString r.taps), ("bin_pts", "0"), ("dtypes", "0"),
              ("floating_point", "on"), ("float_type", floatTypeSel),
              ("exp_width", toString f.exponent), ("frac_width", toString f.fraction),
              ("num_float_vec", toString compCount),
              ("add_latency", toString r.addLatency), ("misc", "off"),
              ("first_stage_hdl", "on"), ("adder_imp", "Behavioral")]⟩ ],
         ⟨"bus_mult", 1, "tap_split", 1⟩ ::
         (List.range r.taps).map fun n => ⟨"tap_split", n + 1, "bus_adder_tree", n + 1⟩)
      else ([], [])
    ([floatMultBlock r f] ++ fflNodes ++ [splitNode, busNode] ++ convNodes ++ addNodes,
     fflWires ++ convWires ++ addWires)
  else
    let prodW := productWidth r
    let prodBp := productBp r
    let multWires := [⟨multDataBlk, 1, "bus_mult", 1⟩, ⟨"dcoeffs", 1, "bus_mult", 2⟩]
    let (addNodes, addWires) : List ChildBlock × List Wire :=
      if r.taps > 1 then
        ([ ⟨"tap_split", "casper_library_flow_control/bus_expand",
             [("mode", "divisions of equal size"), ("outputNum", toString r.taps),
              ("outputWidth", toString (compCount * prodW)),
              ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]⟩,
           ⟨"bus_adder_tree", "casper_library_bus/bus_adder_tree",
             [("n_busses", toString r.taps), ("bin_pts", toString prodBp), ("dtypes", "1"),
              ("floating_point", "off"), ("float_type", "single"),
              ("exp_width", toString f.exponent), ("frac_width", toString f.fraction),
              ("add_latency", toString r.addLatency), ("misc", "off"),
              ("first_stage_hdl", "on"), ("adder_imp", "Behavioral")]⟩ ],
         ⟨"bus_mult", 1, "tap_split", 1⟩ ::
         (List.range r.taps).map fun n => ⟨"tap_split", n + 1, "bus_adder_tree", n + 1⟩)
      else ([], [])
    ([fixedMultBlock r f] ++ addNodes, multWires ++ addWires)

def outStageDrawing (r : Resolved) : List ChildBlock × List Wire :=
  ([⟨"dout", "built-in/Outport", [("Port", "2")]⟩] ++
     if r.asyncMode then [⟨"dvalid", "built-in/Outport", [("Port", "3")]⟩] else [],
   [if r.taps = 1 then ⟨"bus_mult", 1, "dout", 1⟩ else ⟨"bus_adder_tree", 1, "dout", 1⟩] ++
     if r.asyncMode then [⟨"den2", 1, "dvalid", 1⟩] else [])

/-- Exact structural drawing of `pfb_fir_taps_init.m` on a resolved configuration
and normalized floating-point request. -/
def drawPfbFirTaps (r : Resolved) (f : FloatRequest) : Drawing :=
  if r.taps = 0 ∨ r.streams = 0 then ⟨[], []⟩
  else
    let (sN, sW) := syncStageDrawing r f
    let (dN, dW, dataInBlk) := dinStageDrawing r
    let (cN, cW) := coeffInStageDrawing r
    let (eN, eW) := enStageDrawing r f
    let (sdN, sdW) := syncDelayDrawing r
    let (hN, hW, multDataBlk) := historyStageDrawing r dataInBlk
    let (aN, aW) := arithStageDrawing r f multDataBlk
    let (oN, oW) := outStageDrawing r
    ⟨sN ++ dN ++ cN ++ eN ++ sdN ++ hN ++ aN ++ oN,
     sW ++ dW ++ cW ++ eW ++ sdW ++ hW ++ aW ++ oW⟩

/-- Every `xbsIndex_r4/Slice` in a drawing has strictly positive `nbits` (CASPER-282). -/
def allSlicesPositive (d : Drawing) : Prop :=
  ∀ b ∈ d.nodes, b.ref = "xbsIndex_r4/Slice" →
    ∃ n : Nat, 0 < n ∧ lookupParam b.params "nbits" = some (toString n)

private theorem prependHistory_slices_positive (name sBlk : String) (sPort : Nat)
    (hBlk : String) (hPort hw ww : Nat) :
    ∀ b ∈ (prependHistoryDrawing name sBlk sPort hBlk hPort hw ww).1,
      b.ref = "xbsIndex_r4/Slice" →
      ∃ n : Nat, 0 < n ∧ lookupParam b.params "nbits" = some (toString n) := by
  unfold prependHistoryDrawing
  split
  · rename_i hgt
    intro b hb href
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨hw - ww, by omega, rfl⟩
    · simp at href
  · intro b hb; simp at hb

private theorem phaseRegisters_slices_positive (dataBlk : String) (asyncMode : Bool)
    (pc pb hw ww : Nat) :
    ∀ b ∈ (phaseRegistersDrawing dataBlk asyncMode pc pb hw ww).1,
      b.ref = "xbsIndex_r4/Slice" →
      ∃ n : Nat, 0 < n ∧ lookupParam b.params "nbits" = some (toString n) := by
  unfold phaseRegistersDrawing
  have hflat : ∀ b ∈ (((List.range pc).map fun phase =>
      let tag := toString phase
      let regName := "phase_history" ++ tag
      let (selNodes, _, weBlk) : List ChildBlock × List Wire × Option String :=
        if pc > 1 then
          let addrName := "phase_addr" ++ tag
          let matchName := "phase_select" ++ tag
          let baseNodes :=
            [ ⟨addrName, "xbsIndex_r4/Constant",
                [("const", tag), ("arith_type", "Unsigned"),
                 ("n_bits", toString pb), ("bin_pt", "0")]⟩,
              ⟨matchName, "xbsIndex_r4/Relational", [("mode", "a=b"), ("latency", "0")]⟩ ]
          let baseWires := [⟨"counter", 1, matchName, 1⟩, ⟨addrName, 1, matchName, 2⟩]
          if asyncMode then
            let qualName := "phase_write" ++ tag
            (baseNodes ++ [⟨qualName, "xbsIndex_r4/Logical",
                [("logical_function", "AND"), ("inputs", "2"), ("latency", "0")]⟩],
             baseWires ++ [⟨matchName, 1, qualName, 1⟩, ⟨"en", 1, qualName, 2⟩],
             some qualName)
          else (baseNodes, baseWires, some matchName)
        else ([], [], if asyncMode then some "en" else none)
      let regEn := if weBlk.isSome then "on" else "off"
      let regNode := ⟨regName, "xbsIndex_r4/Register", [("en", regEn), ("rst", "off")]⟩
      let (pNodes, _, _, _) := prependHistoryDrawing ("phase_data" ++ tag) dataBlk 1 regName 1 hw ww
      selNodes ++ [regNode] ++ pNodes).flatten),
      b.ref = "xbsIndex_r4/Slice" →
      ∃ n : Nat, 0 < n ∧ lookupParam b.params "nbits" = some (toString n) := by
    intro b hb href
    rw [List.mem_flatten] at hb
    rcases hb with ⟨xs, hxs, hbx⟩
    rw [List.mem_map] at hxs
    rcases hxs with ⟨phase, _, rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbx
    rcases hbx with (hsel | rfl) | hp
    · by_cases hpc : pc > 1
      · simp only [hpc, ↓reduceIte] at hsel
        cases asyncMode <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hsel
        · rcases hsel with rfl | rfl <;> simp at href
        · rcases hsel with (rfl | rfl) | rfl <;> simp at href
      · simp [hpc] at hsel
    · simp at href
    · exact prependHistory_slices_positive _ _ _ _ _ _ _ b hp href
  by_cases hpc1 : pc = 1
  · simp only [hpc1, ↓reduceIte]
    simpa [List.map_map, hpc1] using hflat
  · simp only [hpc1, ↓reduceIte]
    intro b hb href
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | rfl
    · exact hflat b (by simpa [List.map_map] using hb) href
    · simp at href

private theorem ramForwardingLoop_slices_positive (asyncMode : Bool) (hl hw ww : Nat) :
    ∀ rem hBlk hPort b, b ∈ (ramForwardingLoop asyncMode hl hw ww rem hBlk hPort).1 →
      b.ref = "xbsIndex_r4/Slice" →
      ∃ n : Nat, 0 < n ∧ lookupParam b.params "nbits" = some (toString n) := by
  intro rem
  induction rem with
  | zero => intro _ _ b hb; simp [ramForwardingLoop] at hb
  | succ age ih =>
      intro hBlk hPort b hb href
      unfold ramForwardingLoop at hb
      dsimp only at hb
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with (((((rfl | hen) | rfl) | hq) | hf) | rfl) | hrest
      · simp at href
      · cases asyncMode <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hen
        rcases hen with rfl; simp at href
      · simp at href
      · cases asyncMode <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl; simp at href
      · by_cases heq : age + 1 = hl
        · simp [heq] at hf
        · simp only [heq, ↓reduceIte, List.mem_cons] at hf
          rcases hf with rfl | hf
          · simp at href
          · exact prependHistory_slices_positive _ _ _ _ _ _ _ b hf href
      · simp at href
      · exact ih _ _ b hrest href

private theorem historyStage_slices_positive (r : Resolved) (dataInBlk : String) :
    ∀ b ∈ (historyStageDrawing r dataInBlk).1, b.ref = "xbsIndex_r4/Slice" →
      ∃ n : Nat, 0 < n ∧ lookupParam b.params "nbits" = some (toString n) := by
  unfold historyStageDrawing
  split
  · intro b hb; simp at hb
  · intro b hb href
    dsimp only at hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hcnt | hst) | rfl
    · split at hcnt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcnt
        rcases hcnt with rfl; simp at href
      · simp at hcnt
    · cases hstor : historyStorage r <;> simp only [hstor] at hst
      · simp at hst
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with hpr | rfl
        · exact phaseRegisters_slices_positive _ _ _ _ _ _ b hpr href
        · simp at href
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with (((((rfl | rfl | rfl | rfl) | hwe) | (rfl | rfl)) | hfwd) | hwh)
        · simp at href
        · simp at href
        · simp at href
        · simp at href
        · split at hwe
          · simp at hwe
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe
            rcases hwe with rfl; simp at href
        · simp at href
        · simp at href
        · exact ramForwardingLoop_slices_positive _ _ _ _ _ _ _ b hfwd href
        · exact prependHistory_slices_positive _ _ _ _ _ _ _ b hwh href
    · simp at href

private theorem arithStage_no_slice (r : Resolved) (f : FloatRequest) (m : String) :
    ∀ b ∈ (arithStageDrawing r f m).1, b.ref ≠ "xbsIndex_r4/Slice" := by
  unfold arithStageDrawing
  dsimp only
  split
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((((rfl | hffl) | (rfl | rfl)) | hconv) | hadd)
    · simp [floatMultBlock]
    · split at hffl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hffl; rcases hffl with rfl; simp
      · simp at hffl
    · simp
    · simp
    · rw [List.mem_map] at hconv; rcases hconv with ⟨_, _, rfl⟩; simp [floatConvertBlock]
    · split at hadd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadd; rcases hadd with rfl | rfl <;> simp
      · simp at hadd
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hadd
    · simp [fixedMultBlock]
    · split at hadd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadd; rcases hadd with rfl | rfl <;> simp
      · simp at hadd

/-- Every Slice generated in any legal or nonempty drawing has strictly positive width (CASPER-282). -/
theorem drawing_slices_positive (r : Resolved) (f : FloatRequest) :
    allSlicesPositive (drawPfbFirTaps r f) := by
  unfold allSlicesPositive drawPfbFirTaps
  split
  · intro b hb; simp at hb
  · intro b hb href
    dsimp only at hb
    simp only [List.mem_append] at hb
    rcases hb with ((((((hsync | hdin) | hcoeff) | hen) | hsd) | hhist) | harith) | hout
    · unfold syncStageDrawing at hsync; dsimp only at hsync
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsync
      rcases hsync with ((rfl | rfl) | hffl) | (rfl | rfl | rfl)
      · simp at href
      · simp at href
      · split at hffl <;> simp at hffl
        rcases hffl with ⟨_, rfl⟩; simp at href
      · simp at href
      · simp at href
      · simp at href
    · unfold dinStageDrawing at hdin; dsimp only at hdin
      split at hdin <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hdin
      · rcases hdin with (rfl | rfl) | rfl <;> simp at href
      · rcases hdin with rfl | rfl <;> simp at href
    · unfold coeffInStageDrawing at hcoeff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcoeff
      rcases hcoeff with rfl | rfl <;> simp at href
    · unfold enStageDrawing at hen; dsimp only at hen
      split at hen
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hen
        rcases hen with ((rfl | rfl) | hffl) | (rfl | rfl)
        · simp at href
        · simp at href
        · split at hffl <;> simp at hffl
          rcases hffl with ⟨_, rfl⟩; simp at href
        · simp at href
        · simp at href
      · simp at hen
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hsd
      cases ha : r.asyncMode <;> simp [syncDelayStage, ha] at hi
      · subst b; simp at href
      · rcases hi with rfl | rfl <;> simp at href
    · exact historyStage_slices_positive r _ b hhist href
    · exact absurd href (arithStage_no_slice r f _ b harith)
    · unfold outStageDrawing at hout
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hout
      rcases hout with rfl | hdv
      · simp at href
      · split at hdv
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdv; rcases hdv with rfl; simp at href
        · simp at hdv

private theorem historyStage_no_fixed_to_float (r : Resolved) (dataInBlk : String) :
    ∀ b ∈ (historyStageDrawing r dataInBlk).1, b.ref ≠ "casper_library_misc/fixed_to_float" := by
  unfold historyStageDrawing
  split
  · intro b hb; simp at hb
  · intro b hb
    dsimp only at hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hcnt | hst) | rfl
    · split at hcnt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcnt; rcases hcnt with rfl; simp
      · simp at hcnt
    · cases hstor : historyStorage r <;> simp only [hstor] at hst
      · simp at hst
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with hpr | rfl
        · unfold phaseRegistersDrawing at hpr
          have hne : ∀ x ∈ (((List.range (depth r)).map fun phase =>
              let tag := toString phase
              let regName := "phase_history" ++ tag
              let (selNodes, _, weBlk) : List ChildBlock × List Wire × Option String :=
                if depth r > 1 then
                  let addrName := "phase_addr" ++ tag
                  let matchName := "phase_select" ++ tag
                  let baseNodes :=
                    [ ⟨addrName, "xbsIndex_r4/Constant",
                        [("const", tag), ("arith_type", "Unsigned"),
                         ("n_bits", toString (addressWidth r)), ("bin_pt", "0")]⟩,
                      ⟨matchName, "xbsIndex_r4/Relational", [("mode", "a=b"), ("latency", "0")]⟩ ]
                  let baseWires := [⟨"counter", 1, matchName, 1⟩, ⟨addrName, 1, matchName, 2⟩]
                  if r.asyncMode then
                    let qualName := "phase_write" ++ tag
                    (baseNodes ++ [⟨qualName, "xbsIndex_r4/Logical",
                        [("logical_function", "AND"), ("inputs", "2"), ("latency", "0")]⟩],
                     baseWires ++ [⟨matchName, 1, qualName, 1⟩, ⟨"en", 1, qualName, 2⟩],
                     some qualName)
                  else (baseNodes, baseWires, some matchName)
                else ([], [], if r.asyncMode then some "en" else none)
              let regEn := if weBlk.isSome then "on" else "off"
              let regNode := ⟨regName, "xbsIndex_r4/Register", [("en", regEn), ("rst", "off")]⟩
              let (pNodes, _, _, _) := prependHistoryDrawing ("phase_data" ++ tag)
                dataInBlk 1 regName 1
                ((r.taps - 1) * (components r * r.dataWidth)) (components r * r.dataWidth)
              selNodes ++ [regNode] ++ pNodes).flatten),
              x.ref ≠ "casper_library_misc/fixed_to_float" := by
            intro x hx
            rw [List.mem_flatten] at hx
            rcases hx with ⟨xs, hxs, hxx⟩
            rw [List.mem_map] at hxs
            rcases hxs with ⟨phase, _, rfl⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxx
            rcases hxx with (hsel | rfl) | hp
            · by_cases hpc : depth r > 1
              · simp only [hpc, ↓reduceIte] at hsel
                cases ha : r.asyncMode <;> simp only [ha, Bool.false_eq_true, ↓reduceIte,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsel
                · rcases hsel with rfl | rfl <;> (dsimp only; decide)
                · rcases hsel with (rfl | rfl) | rfl <;> (dsimp only; decide)
              · simp [hpc] at hsel
            · dsimp only; decide
            · unfold prependHistoryDrawing at hp
              split at hp
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> (dsimp only; decide)
              · simp at hp
          by_cases hpc1 : depth r = 1
          · simp only [hpc1, ↓reduceIte] at hpr
            exact hne b (by simpa [List.map_map, hpc1] using hpr)
          · simp only [hpc1, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpr
            rcases hpr with hpr | rfl
            · exact hne b (by simpa [List.map_map] using hpr)
            · dsimp only; decide
        · dsimp only; decide
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with (((((rfl | rfl | rfl | rfl) | hwe) | (rfl | rfl)) | hfwd) | hwh)
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · split at hwe
          · simp at hwe
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · have hloop : ∀ rem hb hp x,
              x ∈ (ramForwardingLoop r.asyncMode (readLatency r)
                ((r.taps - 1) * (components r * r.dataWidth))
                (components r * r.dataWidth) rem hb hp).1 →
              x.ref ≠ "casper_library_misc/fixed_to_float" := by
            intro rem
            induction rem with
            | zero => intro _ _ x hx; simp [ramForwardingLoop] at hx
            | succ age ih =>
                intro hb hp x hx
                unfold ramForwardingLoop at hx
                dsimp only at hx
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with (((((rfl | hen) | rfl) | hq) | hf) | rfl) | hrest
                · dsimp only; decide
                · cases ha : r.asyncMode <;> simp only [ha, Bool.false_eq_true, ↓reduceIte,
                    List.mem_cons, List.not_mem_nil, or_false] at hen
                  rcases hen with rfl; dsimp only; decide
                · dsimp only; decide
                · cases ha : r.asyncMode <;> simp only [ha, Bool.false_eq_true, ↓reduceIte,
                    List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl; dsimp only; decide
                · by_cases heq : age + 1 = readLatency r
                  · simp [heq] at hf
                  · simp only [heq, ↓reduceIte, List.mem_cons] at hf
                    rcases hf with rfl | hf
                    · dsimp only; decide
                    · unfold prependHistoryDrawing at hf
                      split at hf
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                        rcases hf with rfl | rfl <;> (dsimp only; decide)
                      · simp at hf
                · dsimp only; decide
                · exact ih _ _ x hrest
          exact hloop _ _ _ b hfwd
        · unfold prependHistoryDrawing at hwh
          split at hwh
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwh
            rcases hwh with rfl | rfl <;> (dsimp only; decide)
          · simp at hwh
    · dsimp only; decide

private theorem arithStage_no_fixed_to_float (r : Resolved) (f : FloatRequest) (m : String) :
    ∀ b ∈ (arithStageDrawing r f m).1, b.ref ≠ "casper_library_misc/fixed_to_float" := by
  unfold arithStageDrawing
  dsimp only
  split
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((((rfl | hffl) | (rfl | rfl)) | hconv) | hadd)
    · simp [floatMultBlock]
    · split at hffl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hffl; rcases hffl with rfl; simp
      · simp at hffl
    · simp
    · simp
    · rw [List.mem_map] at hconv; rcases hconv with ⟨_, _, rfl⟩; simp [floatConvertBlock]
    · split at hadd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadd; rcases hadd with rfl | rfl <;> simp
      · simp at hadd
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hadd
    · simp [fixedMultBlock]
    · split at hadd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadd; rcases hadd with rfl | rfl <;> simp
      · simp at hadd

/-- Neither fixed nor floating `drawPfbFirTaps` ever instantiates `fixed_to_float` (CASPER-199). -/
theorem drawing_never_instantiates_fixed_to_float (r : Resolved) (f : FloatRequest) :
    ∀ b ∈ (drawPfbFirTaps r f).nodes, b.ref ≠ "casper_library_misc/fixed_to_float" := by
  unfold drawPfbFirTaps
  split
  · intro b hb; simp at hb
  · intro b hb
    dsimp only at hb
    simp only [List.mem_append] at hb
    rcases hb with ((((((hsync | hdin) | hcoeff) | hen) | hsd) | hhist) | harith) | hout
    · unfold syncStageDrawing at hsync; dsimp only at hsync
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsync
      rcases hsync with ((rfl | rfl) | hffl) | (rfl | rfl | rfl)
      · simp
      · simp
      · split at hffl <;> simp at hffl
        rcases hffl with ⟨_, rfl⟩; simp
      · simp
      · simp
      · simp
    · unfold dinStageDrawing at hdin; dsimp only at hdin
      split at hdin <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hdin
      · rcases hdin with (rfl | rfl) | rfl <;> simp
      · rcases hdin with rfl | rfl <;> simp
    · unfold coeffInStageDrawing at hcoeff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcoeff
      rcases hcoeff with rfl | rfl <;> simp
    · unfold enStageDrawing at hen; dsimp only at hen
      split at hen
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hen
        rcases hen with ((rfl | rfl) | hffl) | (rfl | rfl)
        · simp
        · simp
        · split at hffl <;> simp at hffl
          rcases hffl with ⟨_, rfl⟩; simp
        · simp
        · simp
      · simp at hen
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hsd
      cases ha : r.asyncMode <;> simp [syncDelayStage, ha] at hi
      · subst b; simp
      · rcases hi with rfl | rfl <;> simp
    · exact historyStage_no_fixed_to_float r _ b hhist
    · exact arithStage_no_fixed_to_float r f _ b harith
    · unfold outStageDrawing at hout
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hout
      rcases hout with rfl | hdv
      · simp
      · split at hdv
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdv; rcases hdv with rfl; simp
        · simp at hdv

/-- Direct topology/routing/parameter contracts on `drawPfbFirTaps`:
any disconnection or parameter drop fails Lean compilation. -/
theorem drawing_public_and_routing_contract (r : Resolved) (f : FloatRequest)
    (ht : 0 < r.taps) (hs : 0 < r.streams) :
    ("sync" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    ("din" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    ("coeffs" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    ("sync_out" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    ("dout" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    (⟨"dsync2", 1, "sync_out", 1⟩ ∈ (drawPfbFirTaps r f).wires) ∧
    ((if r.taps = 1 then ⟨"bus_mult", 1, "dout", 1⟩ else ⟨"bus_adder_tree", 1, "dout", 1⟩) ∈
      (drawPfbFirTaps r f).wires) ∧
    (r.asyncMode = true →
      "en" ∈ nodeNames (drawPfbFirTaps r f) ∧
      "dvalid" ∈ nodeNames (drawPfbFirTaps r f) ∧
      ⟨"den2", 1, "dvalid", 1⟩ ∈ (drawPfbFirTaps r f).wires) := by
  have hne : ¬ (r.taps = 0 ∨ r.streams = 0) := by omega
  unfold nodeNames drawPfbFirTaps
  simp only [hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [syncStageDrawing]
  · simp [dinStageDrawing]; split <;> simp
  · simp [coeffInStageDrawing]
  · simp [syncStageDrawing]
  · simp [outStageDrawing]
  · simp [syncStageDrawing]
  · simp [outStageDrawing]
  · intro ha
    simp [enStageDrawing, outStageDrawing, ha]

theorem drawing_bus_mult_params (r : Resolved) (f : FloatRequest)
    (ht : 0 < r.taps) (hs : 0 < r.streams) :
    ∃ b ∈ (drawPfbFirTaps r f).nodes,
      b.name = "bus_mult" ∧
      b.ref = "casper_library_bus/bus_mult" ∧
      lookupParam b.params "multiplier_implementation" = some r.multiplierImplementation ∧
      (f.enabled = true →
        lookupParam b.params "input_vec_a" = some (toString (r.taps * components r)) ∧
        lookupParam b.params "input_vec_b" = some (toString (r.taps * components r))) := by
  have hne : ¬ (r.taps = 0 ∨ r.streams = 0) := by omega
  unfold drawPfbFirTaps
  simp only [hne, ↓reduceIte]
  cases hf : f.enabled
  · refine ⟨fixedMultBlock r f, ?_, rfl, rfl, ?_, by simp⟩
    · simp [arithStageDrawing, hf]
    · simp [fixedMultBlock, lookupParam]
  · refine ⟨floatMultBlock r f, ?_, rfl, rfl, ?_, ?_⟩
    · simp [arithStageDrawing, hf]
    · simp [floatMultBlock, lookupParam]
    · intro _
      exact ⟨by simp [floatMultBlock, lookupParam], by simp [floatMultBlock, lookupParam]⟩

theorem drawing_float_converters_exact (r : Resolved) (f : FloatRequest)
    (ht : 0 < r.taps) (hs : 0 < r.streams) (hf : f.enabled = true) :
    ("coeff_split" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    ("coeff_float_bus" ∈ nodeNames (drawPfbFirTaps r f)) ∧
    (⟨"dcoeffs", 1, "coeff_split", 1⟩ ∈ (drawPfbFirTaps r f).wires) ∧
    (⟨"coeff_float_bus", 1, "bus_mult", 2⟩ ∈ (drawPfbFirTaps r f).wires) ∧
    (∀ idx, idx < r.taps * components r →
      let cname := "coeff_float_" ++ toString (idx + 1)
      (∃ b ∈ (drawPfbFirTaps r f).nodes,
        b.name = cname ∧ b.ref = "xbsIndex_r4/Convert" ∧
        lookupParam b.params "exp_bits" = some (toString f.exponent) ∧
        lookupParam b.params "fraction_bits" = some (toString f.fraction) ∧
        lookupParam b.params "latency" = some (toString f.conversionLatency.toNat)) ∧
      ⟨"coeff_split", idx + 1, cname, 1⟩ ∈ (drawPfbFirTaps r f).wires ∧
      ⟨cname, 1, "coeff_float_bus", idx + 1⟩ ∈ (drawPfbFirTaps r f).wires) := by
  have hne : ¬ (r.taps = 0 ∨ r.streams = 0) := by omega
  unfold nodeNames drawPfbFirTaps
  simp only [hne, ↓reduceIte]
  refine ⟨by simp [arithStageDrawing, hf], by simp [arithStageDrawing, hf],
    by simp [arithStageDrawing, hf], by simp [arithStageDrawing, hf], ?_⟩
  intro idx hidx
  refine ⟨⟨floatConvertBlock f (idx + 1), ?_, rfl, rfl,
    by simp [floatConvertBlock, lookupParam],
    by simp [floatConvertBlock, lookupParam],
    by simp [floatConvertBlock, lookupParam]⟩, ?_, ?_⟩
  · simp only [List.mem_append]
    left; right
    unfold arithStageDrawing
    simp only [hf, ↓reduceIte, List.mem_append]
    left; right
    exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
  · simp only [List.mem_append]
    left; right
    unfold arithStageDrawing
    simp only [hf, ↓reduceIte, List.mem_append, List.mem_cons]
    left; right; left; right
    rw [List.mem_flatMap]
    exact ⟨idx, List.mem_range.mpr hidx, by simp⟩
  · simp only [List.mem_append]
    left; right
    unfold arithStageDrawing
    simp only [hf, ↓reduceIte, List.mem_append, List.mem_cons]
    left; right; left; right
    rw [List.mem_flatMap]
    exact ⟨idx, List.mem_range.mpr hidx, by simp⟩

/-- Sequential callback outcome matching `pfb_fir_taps_init.m:52-519`, including
short-circuiting on child errors with invalidated `UserData.state`. -/
inductive CallbackOutcome where
  | maskMismatch
  | emptyParamError (param : String)
  | cacheHit (cache : CacheState)
  | childError (failedChild : String) (drawnBefore : List String) (cacheAfter : CacheState)
  | emptySaved (cacheAfter : CacheState)
  | drawnSaved (drawing : Drawing) (cacheAfter : CacheState)

/-- Execute the ordered child draws, short-circuiting on the first failing child. -/
def runChildSequence (fails : String → Bool) :
    List ChildBlock → List String → Option (String × List String)
  | [], _ => none
  | b :: rest, done =>
      if fails b.name then some (b.name, done)
      else runChildSequence fails rest (done ++ [b.name])

def runCallback (hash : MatlabVal → Nat) (maskType : String) (isLib : Bool)
    (emptyEvalParam : Option String) (childFails : String → Bool)
    (prev : CacheState) (varargin : List (String × MatlabVal))
    (r : Resolved) (f : FloatRequest) : CallbackOutcome :=
  if maskType != "pfb_fir_taps" then
    .maskMismatch
  else match emptyEvalParam with
  | some p => .emptyParamError p
  | none =>
      if sameStateCheck hash prev varargin then
        .cacheHit prev
      else
        let invalidated := invalidateCache prev
        if r.taps = 0 ∨ r.streams = 0 then
          .emptySaved (saveCache hash isLib varargin)
        else
          let drawing := drawPfbFirTaps r f
          match runChildSequence childFails drawing.nodes [] with
          | some (failed, before) => .childError failed before invalidated
          | none => .drawnSaved drawing (saveCache hash isLib varargin)

theorem callback_mask_mismatch_first (hash : MatlabVal → Nat) (maskType : String)
    (isLib : Bool) (ep : Option String) (cf : String → Bool)
    (prev : CacheState) (args : List (String × MatlabVal)) (r : Resolved) (f : FloatRequest)
    (hm : maskType ≠ "pfb_fir_taps") :
    runCallback hash maskType isLib ep cf prev args r f = .maskMismatch := by
  simp [runCallback, hm]

theorem callback_cache_hit_skips_redraw (hash : MatlabVal → Nat) (isLib : Bool)
    (cf : String → Bool) (prev : CacheState) (args : List (String × MatlabVal))
    (r : Resolved) (f : FloatRequest)
    (hh : sameStateCheck hash prev args = true) :
    runCallback hash "pfb_fir_taps" isLib none cf prev args r f = .cacheHit prev := by
  simp [runCallback, hh]

theorem callback_child_error_short_circuits (hash : MatlabVal → Nat) (isLib : Bool)
    (cf : String → Bool) (prev : CacheState) (args : List (String × MatlabVal))
    (r : Resolved) (f : FloatRequest) (failed : String) (before : List String)
    (hmiss : sameStateCheck hash prev args = false)
    (hne : ¬ (r.taps = 0 ∨ r.streams = 0))
    (hfail : runChildSequence cf (drawPfbFirTaps r f).nodes [] = some (failed, before)) :
    runCallback hash "pfb_fir_taps" isLib none cf prev args r f =
      .childError failed before (invalidateCache prev) ∧
    sameStateCheck hash (invalidateCache prev) args = false := by
  refine ⟨?_, sameState_after_invalidate hash prev args⟩
  simp [runCallback, hmiss, hne, hfail]

theorem callback_success_enables_cache_hit (hash : MatlabVal → Nat)
    (cf : String → Bool) (prev : CacheState) (args : List (String × MatlabVal))
    (r : Resolved) (f : FloatRequest)
    (hmiss : sameStateCheck hash prev args = false)
    (hne : ¬ (r.taps = 0 ∨ r.streams = 0))
    (hok : runChildSequence cf (drawPfbFirTaps r f).nodes [] = none) :
    runCallback hash "pfb_fir_taps" false none cf prev args r f =
      .drawnSaved (drawPfbFirTaps r f) (saveCache hash false args) := by
  simp [runCallback, hmiss, hne, hok]

end Casper.PfbFirTaps
