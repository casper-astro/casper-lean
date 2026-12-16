import CasperLean.Blocks.ReorderFamilyConfig
import CasperLean.Blocks.SquareTransposerConfig

/-!
Resolved scalar-integer source planning and MATLAB frontend/cache semantics
for `casper_library_ffts/fft_unscrambler` at `xzackli/mlib_devel@6989d899`.

Callback precedence follows `fft_unscrambler_init.m` lines 36–123 verbatim:
1. Library check (`is_library_block`) returns immediately.
2. Explicit `get_var('FFTSize', varargin{:}) == 0` (without `defaults`) returns immediately.
3. Missing `n_streams` raises `casper:blockTooOldError`.
4. `check_mask_type(blk, 'fft_unscrambler')` validates the mask before `get_var`/validation/`same_state`.
5. `positive_dimension` validates `FFTSize`, `n_inputs`, `n_streams`; `FFTSize < 2*n_inputs`
   (CASPER-203) and `n_inputs >= FFTSize - 2` reject malformed geometries; `fft_float_format`
   resolves numeric/string floating modes and validates custom `exp_width`/`frac_width`.
6. `same_state(blk, 'defaults', defaults, 'draw_version', 2, varargin{:})` (snapshot v3)
   checks the cache before `munge_block`, `delete_lines` (which calls `invalidate_state`),
   `fft_stream_ports` (CASPER-352), child `reuse_block`, and `save_state`.
-/

namespace Casper.FftUnscrambler

structure Parameters where
  fftSize : Int := 15
  logLanes : Int := 2
  streams : Int := 2
  bits : Int := 18
  floatingPoint : Int := 0
  floatType : Int := 1
  exponentWidth : Int := 8
  fractionWidth : Int := 24
  bramLatency : Int := 2
  coeffsBitLimit : Int := 8
  async : Bool := true
  deriving DecidableEq, Repr

def initializerDefaults : Parameters := {}

def maskDefaults : Parameters :=
  { fftSize := -1, streams := 1, coeffsBitLimit := 0, async := false }

/-- A normalized numeric checkbox is compared to exactly one in the source. -/
def componentWidth (p : Parameters) : Int :=
  if p.floatingPoint = 1 then
    if p.floatType = 2 then p.fractionWidth + p.exponentWidth else 32
  else p.bits

/-- Numerator and denominator of the exact positive rational 2^e. -/
def powerNumerator (e : Int) : Nat := if e < 0 then 1 else 2 ^ e.toNat

def powerDenominator (e : Int) : Nat := if e < 0 then 2 ^ (-e).toNat else 1

/-- Cross-multiplied source BRAM threshold, valid even for negative exponents. -/
def bramMap (p : Parameters) : Bool :=
  decide ((powerNumerator (p.fftSize - 1) : Int) * (p.fftSize - 1) *
      (powerDenominator p.coeffsBitLimit : Int) ≥
      (powerNumerator p.coeffsBitLimit : Int) * (powerDenominator (p.fftSize - 1) : Int) ∧
    (powerNumerator (p.fftSize - 1) : Int) ≥
      p.bramLatency * (powerDenominator (p.fftSize - 1) : Int))

def mapLatency (p : Parameters) : Int :=
  if bramMap p then if p.fftSize - 1 > 11 then 3 else 2 else 1

/-- Exact ceil(log2 z) for positive integral z; zero is handled as a boundary. -/
def ceilLogTwo (z : Nat) : Nat := if z ≤ 1 then 0 else Nat.log2 (z - 1) + 1

def fanoutLatency (p : Parameters) : Int :=
  max 0 (p.fftSize - p.logLanes +
    (ceilLogTwo (componentWidth p * p.logLanes * 2).toNat : Int) - 13)

/-- The source builds rows part_mat+n, with n the outer loop. -/
def mapRows (lanes depth : Nat) : List Nat :=
  (List.range lanes).flatMap fun n => (List.range depth).map fun k => k * lanes + n

/-- For `F >= 2*m`, builds the `2^m × 2^(F - 2*m)` transpose map. -/
def sourceMap (p : Parameters) : List Int :=
  if p.fftSize < 2 * p.logLanes then []
  else (mapRows (2 ^ p.logLanes.toNat) (2 ^ (p.fftSize - 2 * p.logLanes).toNat)).map Int.ofNat

def reorderParameters (p : Parameters) : Casper.ReorderFamily.RawConfig :=
  { map := sourceMap p, nBits := componentWidth p * p.streams * 2,
    mapLatency := mapLatency p, bramLatency := p.bramLatency,
    fanoutLatency := fanoutLatency p, nInputs := (2 ^ p.logLanes.toNat : Nat),
    doubleBuffer := 0, softwareControlled := false, bramMap := bramMap p }

/-- Complete parent validation predicate from `fft_unscrambler_init.m` lines 103–121:
`positive_dimension` on `FFTSize`, `n_inputs`, `n_streams`; `FFTSize >= 2 * n_inputs`
(CASPER-203); `n_inputs < FFTSize - 2`; and `positive_dimension` on `exp_width`/`frac_width`
in custom floating-point mode. -/
def ParentValid (p : Parameters) : Prop :=
  0 < p.fftSize ∧ 0 < p.logLanes ∧ 0 < p.streams ∧
  2 * p.logLanes ≤ p.fftSize ∧ p.logLanes < p.fftSize - 2 ∧
  (p.floatingPoint = 1 → p.floatType = 2 → 0 < p.exponentWidth ∧ 0 < p.fractionWidth)

instance parentValidDecidable (p : Parameters) : Decidable (ParentValid p) :=
  inferInstanceAs (Decidable
    (0 < p.fftSize ∧ 0 < p.logLanes ∧ 0 < p.streams ∧
     2 * p.logLanes ≤ p.fftSize ∧ p.logLanes < p.fftSize - 2 ∧
     (p.floatingPoint = 1 → p.floatType = 2 → 0 < p.exponentWidth ∧ 0 < p.fractionWidth)))

def GuardPassed (p : Parameters) : Prop := ParentValid p

instance guardPassedDecidable (p : Parameters) : Decidable (GuardPassed p) :=
  parentValidDecidable p

def PositiveGeometry (p : Parameters) : Prop :=
  0 < p.logLanes ∧ 0 < p.streams ∧ 0 < componentWidth p ∧ 2 * p.logLanes ≤ p.fftSize

instance positiveGeometryDecidable (p : Parameters) : Decidable (PositiveGeometry p) :=
  inferInstanceAs (Decidable
    (0 < p.logLanes ∧ 0 < p.streams ∧ 0 < componentWidth p ∧ 2 * p.logLanes ≤ p.fftSize))

/-- Only fixed-mode nonpositive `n_bits_in` bypasses parent `positive_dimension`
(via `n_bits_in = double(n_bits_in)`) and reaches a child-construction boundary.
Former CASPER-203 boundaries (`m <= 0`, `S <= 0`, `F < 2*m`) are now parent errors. -/
inductive Boundary where
  | nonpositiveComponentWidth
  deriving DecidableEq, Repr

inductive Plan where
  | parentError
  | boundary (reason : Boundary)
  | children (parameters : Parameters) (reorder : Casper.ReorderFamily.Resolution)
  deriving DecidableEq, Repr

/-- Ordered adapter classification matching `fft_unscrambler_init.m` lines 103–226. -/
def plan (p : Parameters) : Plan :=
  if ¬ ParentValid p then .parentError
  else if componentWidth p ≤ 0 then .boundary .nonpositiveComponentWidth
  else .children p (Casper.ReorderFamily.resolve (reorderParameters p))

/-- Resolved callback observations, not hypotheses about hardware behavior. -/
structure Context where
  inLibrary : Bool := false
  suppliedFFTSize : Option Int := none
  hasStreamsField : Bool := true
  sameStateError : Bool := false
  cacheHit : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq, Repr

inductive CallbackResult where
  | libraryNoop
  | zeroNoop
  | obsoleteBlockError
  | maskError
  | parentError
  | cacheError
  | cacheNoop
  | redraw (result : Plan)
  deriving DecidableEq, Repr

/-- Exact callback precedence from `fft_unscrambler_init.m` lines 37–123:
`is_library_block` → explicit `FFTSize == 0` → `n_streams` check →
`check_mask_type` → parent validation (`positive_dimension`, `FFTSize < 2*n_inputs`,
`n_inputs >= FFTSize - 2`, `fft_float_format`) → `same_state` (`draw_version` 2) → redraw. -/
def callback (ctx : Context) (p : Parameters) : CallbackResult :=
  if ctx.inLibrary then .libraryNoop
  else if ctx.suppliedFFTSize = some 0 then .zeroNoop
  else if !ctx.hasStreamsField then .obsoleteBlockError
  else if !ctx.maskMatches then .maskError
  else if ¬ ParentValid p then .parentError
  else if ctx.sameStateError then .cacheError
  else if ctx.cacheHit then .cacheNoop
  else .redraw (plan p)

def resolvedContext (p : Parameters) : Context := { suppliedFFTSize := some p.fftSize }

theorem library_return_first (ctx : Context) (p : Parameters) (h : ctx.inLibrary = true) :
    callback ctx p = .libraryNoop := by simp [callback, h]

theorem zero_preserves_drawing (ctx : Context) (p : Parameters)
    (hl : ctx.inLibrary = false) (hz : ctx.suppliedFFTSize = some 0) :
    callback ctx p = .zeroNoop := by simp [callback, hl, hz]

theorem obsolete_before_cache (ctx : Context) (p : Parameters)
    (hl : ctx.inLibrary = false) (hz : ctx.suppliedFFTSize ≠ some 0)
    (ho : ctx.hasStreamsField = false) : callback ctx p = .obsoleteBlockError := by
  simp [callback, hl, hz, ho]

theorem obsolete_before_mask (ctx : Context) (p : Parameters)
    (hl : ctx.inLibrary = false) (hz : ctx.suppliedFFTSize ≠ some 0)
    (ho : ctx.hasStreamsField = false) : callback ctx p = .obsoleteBlockError := by
  simp [callback, hl, hz, ho]

theorem mask_before_validation (ctx : Context) (p : Parameters)
    (hl : ctx.inLibrary = false) (hz : ctx.suppliedFFTSize ≠ some 0)
    (ho : ctx.hasStreamsField = true) (hm : ctx.maskMatches = false) :
    callback ctx p = .maskError := by
  simp [callback, hl, hz, ho, hm]

theorem validation_before_cache (ctx : Context) (p : Parameters)
    (hl : ctx.inLibrary = false) (hz : ctx.suppliedFFTSize ≠ some 0)
    (ho : ctx.hasStreamsField = true) (hm : ctx.maskMatches = true)
    (hbad : ¬ ParentValid p) :
    callback ctx p = .parentError := by
  simp [callback, hl, hz, ho, hm, hbad]

theorem cached_return_skips_redraw (p : Parameters) (hp : ParentValid p) :
    callback { cacheHit := true } p = .cacheNoop := by
  simp [callback, hp]

theorem parent_rejection (p : Parameters) (h : ¬ ParentValid p) :
    plan p = .parentError := by simp [plan, h]

theorem parent_rejection_fft_size_bound (p : Parameters) (h : p.fftSize - 2 ≤ p.logLanes) :
    plan p = .parentError := by
  apply parent_rejection
  intro hv
  rcases hv with ⟨_, _, _, _, hlt, _⟩
  omega

theorem parent_valid_ensures_nonempty_map (p : Parameters) (hv : ParentValid p) :
    0 < (sourceMap p).length := by
  rcases hv with ⟨_, _, _, h2m, _, _⟩
  have hnot : ¬ p.fftSize < 2 * p.logLanes := by omega
  simp only [sourceMap, hnot, ite_false, List.length_map]
  have hlen : ∀ l d, (mapRows l d).length = l * d := by
    intro l d
    induction l with
    | zero => simp [mapRows]
    | succ l ih =>
      simp [mapRows, List.range_succ, List.flatMap_append, Nat.succ_mul] at ih ⊢
      omega
  rw [hlen]
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

theorem floating_point_never_hits_width_boundary (p : Parameters)
    (hv : ParentValid p) (hfp : p.floatingPoint = 1) :
    0 < componentWidth p := by
  rcases hv with ⟨_, _, _, _, _, hcf⟩
  unfold componentWidth
  simp only [hfp, ite_true]
  by_cases hft : p.floatType = 2
  · simp only [hft, ite_true]
    have ⟨he, hf⟩ := hcf hfp hft
    omega
  · simp [hft]

theorem legal_geometry_draws_children (p : Parameters)
    (hg : GuardPassed p) (hp : PositiveGeometry p) :
    plan p = .children p (Casper.ReorderFamily.resolve (reorderParameters p)) := by
  rcases hp with ⟨_, _, hw, _⟩
  simp [plan, GuardPassed] at hg ⊢
  simp [hg, show ¬componentWidth p ≤ 0 by omega]

theorem configuration_partition (p : Parameters) :
    plan p = .parentError ∨ (∃ b, plan p = .boundary b) ∨
      plan p = .children p (Casper.ReorderFamily.resolve (reorderParameters p)) := by
  unfold plan
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr rfl)

theorem fixed_width (p : Parameters) (h : p.floatingPoint ≠ 1) :
    componentWidth p = p.bits := by simp [componentWidth, h]

theorem single_width (p : Parameters) (h : p.floatingPoint = 1) (hs : p.floatType ≠ 2) :
    componentWidth p = 32 := by simp [componentWidth, h, hs]

theorem custom_width (p : Parameters) (h : p.floatingPoint = 1) (hs : p.floatType = 2) :
    componentWidth p = p.fractionWidth + p.exponentWidth := by simp [componentWidth, h, hs]

theorem mapping_latency_partition (p : Parameters) :
    mapLatency p = 1 ∨ mapLatency p = 2 ∨ mapLatency p = 3 := by
  unfold mapLatency
  split
  · split <;> simp
  · simp

theorem fanout_nonnegative (p : Parameters) : 0 ≤ fanoutLatency p := by
  exact Int.le_max_left _ _

theorem source_never_double_buffers (p : Parameters) :
    (reorderParameters p).doubleBuffer = 0 ∧
    (reorderParameters p).softwareControlled = false := by exact ⟨rfl, rfl⟩

theorem defaults_distinct : maskDefaults ≠ initializerDefaults := by decide

theorem mask_placeholder_rejects_outside_library : plan maskDefaults = .parentError := by decide

theorem library_placeholder_is_noop :
    callback { inLibrary := true } maskDefaults = .libraryNoop := by decide

theorem explicit_zero_skips_invalid_fields :
    callback { suppliedFFTSize := some 0, hasStreamsField := false }
      { fftSize := 0, logLanes := -3, streams := -2 } = .zeroNoop := by decide

/-- CASPER-203 positive contract: `m = 0` is rejected up front by `positive_dimension`
before `same_state` or any child draw, even on a cached block. -/
theorem parent_rejects_zero_lane_exponent :
    ¬ ParentValid { fftSize := 3, logLanes := 0 } ∧
    plan { fftSize := 3, logLanes := 0 } = .parentError ∧
    callback { cacheHit := true } { fftSize := 3, logLanes := 0 } = .parentError := by decide

/-- CASPER-203 positive contract: `F < 2*m` (e.g. `F = 7, m = 4`) is rejected up front
before `same_state` or any child draw, even on a cached block. -/
theorem parent_rejects_empty_map :
    ¬ ParentValid { fftSize := 7, logLanes := 4 } ∧
    plan { fftSize := 7, logLanes := 4 } = .parentError ∧
    callback { cacheHit := true } { fftSize := 7, logLanes := 4 } = .parentError := by decide

/-- Positive contract covering all parent `positive_dimension` and custom float checks. -/
theorem parent_rejects_nonpositive_dimensions :
    plan { fftSize := 0, logLanes := 1, streams := 1 } = .parentError ∧
    plan { fftSize := 6, logLanes := -1, streams := 1 } = .parentError ∧
    plan { fftSize := 6, logLanes := 2, streams := 0 } = .parentError ∧
    plan { fftSize := 6, logLanes := 2, streams := 1, floatingPoint := 1, floatType := 2, exponentWidth := 0, fractionWidth := 24 } = .parentError ∧
    plan { fftSize := 6, logLanes := 2, streams := 1, floatingPoint := 1, floatType := 2, exponentWidth := 8, fractionWidth := 0 } = .parentError := by
  decide

theorem fixed_nonpositive_width_boundary :
    plan { fftSize := 6, logLanes := 2, streams := 1, floatingPoint := 0, bits := 0 } =
      .boundary .nonpositiveComponentWidth := by decide

theorem all_float_modes_supported :
    componentWidth { floatingPoint := 0, bits := 7 } = 7 ∧
    componentWidth { floatingPoint := 1, floatType := 1, bits := -5 } = 32 ∧
    componentWidth { floatingPoint := 1, floatType := 2, exponentWidth := 5, fractionWidth := 11 } = 16 := by decide

theorem all_map_storage_latencies_reachable :
    mapLatency { fftSize := 6, coeffsBitLimit := 100 } = 1 ∧
    mapLatency { fftSize := 6, coeffsBitLimit := 0 } = 2 ∧
    mapLatency { fftSize := 13, coeffsBitLimit := 0 } = 3 := by decide


/-- Source-resolved scalar normal form. It records the actual integral complex
word width 2*w and the evaluated map-storage decision, so odd widths and every
legal finite coefficient-threshold choice are represented. -/
structure ScalarParameters where
  fftSize : Int
  logLanes : Int
  streams : Int
  wordWidth : Int
  bramLatency : Int
  mapInBram : Bool
  async : Bool
  deriving DecidableEq, Repr

def normalizeParameters (p : Parameters) : ScalarParameters :=
  { fftSize := p.fftSize, logLanes := p.logLanes, streams := p.streams,
    wordWidth := 2 * componentWidth p, bramLatency := p.bramLatency,
    mapInBram := bramMap p, async := p.async }

def scalarMap (p : ScalarParameters) : List Int :=
  if p.fftSize < 2 * p.logLanes then []
  else (mapRows (2 ^ p.logLanes.toNat) (2 ^ (p.fftSize - 2 * p.logLanes).toNat)).map Int.ofNat

def scalarMapLatency (p : ScalarParameters) : Int :=
  if p.mapInBram then if p.fftSize - 1 > 11 then 3 else 2 else 1

def scalarFanoutLatency (p : ScalarParameters) : Int :=
  max 0 (p.fftSize - p.logLanes +
    (ceilLogTwo (p.wordWidth * p.logLanes).toNat : Int) - 13)

def scalarReorderParameters (p : ScalarParameters) : Casper.ReorderFamily.RawConfig :=
  { map := scalarMap p, nBits := p.wordWidth * p.streams,
    mapLatency := scalarMapLatency p, bramLatency := p.bramLatency,
    fanoutLatency := scalarFanoutLatency p, nInputs := (2 ^ p.logLanes.toNat : Nat),
    doubleBuffer := 0, softwareControlled := false, bramMap := p.mapInBram }

def ScalarParentValid (p : ScalarParameters) : Prop :=
  0 < p.fftSize ∧ 0 < p.logLanes ∧ 0 < p.streams ∧
  2 * p.logLanes ≤ p.fftSize ∧ p.logLanes < p.fftSize - 2

instance scalarParentValidDecidable (p : ScalarParameters) : Decidable (ScalarParentValid p) :=
  inferInstanceAs (Decidable
    (0 < p.fftSize ∧ 0 < p.logLanes ∧ 0 < p.streams ∧
     2 * p.logLanes ≤ p.fftSize ∧ p.logLanes < p.fftSize - 2))

inductive ScalarPlan where
  | parentError
  | boundary (reason : Boundary)
  | children (reorder : Casper.ReorderFamily.Resolution)
  deriving DecidableEq, Repr

def scalarPlan (p : ScalarParameters) : ScalarPlan :=
  if ¬ ScalarParentValid p then .parentError
  else if p.wordWidth ≤ 0 then .boundary .nonpositiveComponentWidth
  else .children (Casper.ReorderFamily.resolve (scalarReorderParameters p))

theorem normalize_reorder_parameters (p : Parameters) :
    scalarReorderParameters (normalizeParameters p) = reorderParameters p := by
  have bitsEq : 2 * componentWidth p * p.streams = componentWidth p * p.streams * 2 := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have fanEq : 2 * componentWidth p * p.logLanes = componentWidth p * p.logLanes * 2 := by
    simp [Int.mul_comm, Int.mul_left_comm]
  simp [scalarReorderParameters, normalizeParameters, reorderParameters, scalarMap,
    sourceMap, scalarMapLatency, mapLatency, scalarFanoutLatency, fanoutLatency, bitsEq, fanEq] <;> rfl

theorem scalar_configuration_partition (p : ScalarParameters) :
    scalarPlan p = .parentError ∨ (∃ b, scalarPlan p = .boundary b) ∨
      scalarPlan p = .children (Casper.ReorderFamily.resolve (scalarReorderParameters p)) := by
  unfold scalarPlan
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr rfl)

def oddWidthWitness : ScalarParameters := ⟨6, 3, 1, 37, 2, true, true⟩

theorem half_integral_component_width_supported :
    oddWidthWitness.wordWidth = 37 ∧
    (scalarReorderParameters oddWidthWitness).nBits = 37 ∧
    scalarPlan oddWidthWitness =
      .children (Casper.ReorderFamily.resolve (scalarReorderParameters oddWidthWitness)) := by decide

theorem scalar_storage_decisions_covered (p : ScalarParameters) :
    scalarMapLatency { p with mapInBram := false } = 1 ∧
    (scalarMapLatency { p with mapInBram := true } = 2 ∨
      scalarMapLatency { p with mapInBram := true } = 3) := by
  constructor
  · rfl
  · by_cases h : p.fftSize - 1 > 11 <;> simp [scalarMapLatency, h]

/-! ## MATLAB 11-class value model, `strcmp` vs `get_var`, `fft_float_format`, and v3 cache -/

/-- All 11 MATLAB numeric/logical classes plus `char`, `string`, `cell`, `struct`. -/
inductive MatlabClass where
  | double
  | single
  | int8
  | uint8
  | int16
  | uint16
  | int32
  | uint32
  | int64
  | uint64
  | logical
  | char
  | string
  | cell
  | struct
  deriving DecidableEq, BEq, Repr

def isNumericClass : MatlabClass → Bool
  | .double | .single | .int8 | .uint8 | .int16 | .uint16
  | .int32 | .uint32 | .int64 | .uint64 => true
  | _ => false

def isNumericOrLogicalClass (c : MatlabClass) : Bool :=
  isNumericClass c || c == .logical

/-- Extended real scalar supporting exact rationals, `+∞`, `-∞`, and `NaN`. -/
inductive MatlabReal where
  | finite (num : Int) (den : Nat)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, BEq, Repr

/-- Complex MATLAB scalar, preserving real/imaginary `NaN` and `±∞`. -/
structure MatlabNumber where
  re : MatlabReal
  im : MatlabReal := .finite 0 1
  deriving DecidableEq, BEq, Repr

def realEq (nanEq : Bool) : MatlabReal → MatlabReal → Bool
  | .nan, .nan => nanEq
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .finite n1 d1, .finite n2 d2 =>
      if d1 == 0 || d2 == 0 then false
      else n1 * (d2 : Int) == n2 * (d1 : Int)
  | _, _ => false

def numberEq (nanEq : Bool) (a b : MatlabNumber) : Bool :=
  realEq nanEq a.re b.re && realEq nanEq a.im b.im

def realIsZero : MatlabReal → Bool
  | .finite n d => d != 0 && n == 0
  | _ => false

def realToInt? : MatlabReal → Option Int
  | .finite n d =>
      if d == 0 then none
      else if n % (d : Int) == 0 then some (n / (d : Int))
      else none
  | _ => none

def shapeElementCount : List Nat → Nat
  | [] => 0
  | dims => dims.foldl (· * ·) 1

/-- Typed MATLAB runtime value carrying class, array dimensions, and UTF-16 code units. -/
inductive MatlabValue where
  | numeric (cls : MatlabClass) (dims : List Nat) (elems : List MatlabNumber)
  | char (dims : List Nat) (units : List Nat)
  | string (dims : List Nat) (elems : List (Option (List Nat)))
  | cell (dims : List Nat) (elems : List MatlabValue)
  | struct (dims : List Nat) (fields : List (String × MatlabValue))
  deriving BEq, Repr

def asciiToUtf16 (s : String) : List Nat :=
  s.toList.map Char.toNat

def asciiLowerUnit (u : Nat) : Nat :=
  if 65 ≤ u && u ≤ 90 then u + 32 else u

def matlabChar (s : String) : MatlabValue :=
  let units := asciiToUtf16 s
  .char [1, units.length] units

def matlabString (s : String) : MatlabValue :=
  .string [1, 1] [some (asciiToUtf16 s)]

def matlabReal (cls : MatlabClass) (n : Int) : MatlabValue :=
  .numeric cls [1, 1] [⟨.finite n 1, .finite 0 1⟩]

def matlabLogical (b : Bool) : MatlabValue :=
  matlabReal .logical (if b then 1 else 0)

def matlabComplex (cls : MatlabClass) (re im : MatlabReal) : MatlabValue :=
  .numeric cls [1, 1] [⟨re, im⟩]

def valueClass : MatlabValue → MatlabClass
  | .numeric cls _ _ => cls
  | .char _ _ => .char
  | .string _ _ => .string
  | .cell _ _ => .cell
  | .struct _ _ => .struct

def valueDims : MatlabValue → List Nat
  | .numeric _ dims _ => dims
  | .char dims _ => dims
  | .string dims _ => dims
  | .cell dims _ => dims
  | .struct dims _ => dims

def lookupField (fields : List (String × MatlabValue)) (name : String) : Option MatlabValue :=
  (fields.find? (fun p => p.1 == name)).map Prod.snd

mutual
  def valueEq (nanEq : Bool) : MatlabValue → MatlabValue → Bool
    | .numeric c1 d1 e1, .numeric c2 d2 e2 =>
        isNumericOrLogicalClass c1 && isNumericOrLogicalClass c2 &&
        d1 == d2 && e1.length == e2.length &&
        (e1.zip e2).all (fun p => numberEq nanEq p.1 p.2)
    | .char d1 u1, .char d2 u2 =>
        d1 == d2 && u1 == u2
    | .string d1 s1, .string d2 s2 =>
        d1 == d2 && s1.length == s2.length &&
        (s1.zip s2).all (fun p =>
          match p.1, p.2 with
          | none, none => nanEq
          | some a, some b => a == b
          | _, _ => false)
    | .cell d1 e1, .cell d2 e2 =>
        d1 == d2 && listValueEq nanEq e1 e2
    | .struct d1 f1, .struct d2 f2 =>
        d1 == d2 && f1.length == f2.length &&
        fieldsValueEq nanEq f1 f2
    | _, _ => false

  def listValueEq (nanEq : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => valueEq nanEq a b && listValueEq nanEq as bs
    | _, _ => false

  def fieldsValueEq (nanEq : Bool) (f1 f2 : List (String × MatlabValue)) : Bool :=
    match f1 with
    | [] => true
    | (k, v1) :: rest =>
        match lookupField f2 k with
        | some v2 => valueEq nanEq v1 v2 && fieldsValueEq nanEq rest f2
        | none => false
end

def isequal (a b : MatlabValue) : Bool := valueEq false a b

def isequaln (a b : MatlabValue) : Bool := valueEq true a b

mutual
  /-- Exact recursive `same_values` from `same_state.m` lines 100–116:
  enforces identical MATLAB class and dims at every cell nesting level,
  falling back to `isequaln` on non-cell leaves. -/
  def sameValues (a b : MatlabValue) : Bool :=
    if !(valueClass a == valueClass b && valueDims a == valueDims b) then false
    else
      match a, b with
      | .cell _ e1, .cell _ e2 => sameValuesList e1 e2
      | _, _ => isequaln a b

  def sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => sameValues a b && sameValuesList as bs
    | _, _ => false
end

/-! ### Standalone vs cell-element `strcmp`, `strcmpi`, and `get_var` -/

/-- Exact char-vector equality for `strcmp(pattern, charVal)` and cell-element
lookup `strcmp(varname, varargin(1:2:end))` in `get_var.m`:
requires row shape `[1, len]` (or empty array when pattern is empty) and matching
UTF-16 code units. Never unwraps cell arrays (rejects `{{'key'}}`, `{'key'}`,
and column char `['o';'n']`). -/
def matlabCharEq (pattern : String) (v : MatlabValue) : Bool :=
  let target := asciiToUtf16 pattern
  match v with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units == target
  | _ => false

/-- Standalone `if strcmp(pattern, value)` semantics (e.g. `strcmp(async, 'on')`):
matches row-shaped UTF-16 `char` arrays (`matlabCharEq`) or nonempty cellstr arrays
(including scalar 1×1 `{'on'}`) whose every element satisfies `matlabCharEq`.
Rejects column char (`dims == [2, 1]`), nested cells (`{{'on'}}`), empty cells (`{}`),
and non-char values. -/
def matlabStrcmp (pattern : String) (v : MatlabValue) : Bool :=
  match v with
  | .char dims units => matlabCharEq pattern (.char dims units)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Case-insensitive scalar char/string match used by `fft_float_format.m` lines 4 and 12:
`(ischar(x) || isstring(x)) && strcmpi(x, pattern)`. -/
def matlabStrcmpiCharOrString (pattern : String) (v : MatlabValue) : Bool :=
  let target := (asciiToUtf16 pattern).map asciiLowerUnit
  match v with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units.map asciiLowerUnit == target
  | .string dims [some units] =>
      shapeElementCount dims == 1 && units.map asciiLowerUnit == target
  | _ => false

/-- Odd-indexed key lookup from `get_var.m` lines 34–37:
`names = varargin(1:2:end); i = find(strcmp(varname, names), 1)`.
Cell-element comparison uses `matlabCharEq` (never unwraps nested scalar cells),
only odd positions participate as keys, and the first match wins. -/
def lookupOddKey (key : String) : List MatlabValue → Option MatlabValue
  | k :: v :: rest =>
      if matlabCharEq key k then some v else lookupOddKey key rest
  | _ => none

def getVarFuel : Nat → String → List MatlabValue → Option MatlabValue
  | 0, _, _ => none
  | fuel + 1, key, args =>
      match lookupOddKey key args with
      | some v => some v
      | none =>
          match lookupOddKey "defaults" args with
          | some (.cell _ defs) => getVarFuel fuel key defs
          | _ => none

def getVar (key : String) (args : List MatlabValue) : Option MatlabValue :=
  getVarFuel (args.length + 2) key args

/-- Literal `defaults` cell from `fft_unscrambler_init.m` lines 71–83. -/
def fftUnscramblerDefaultsList : List MatlabValue :=
  [ matlabChar "n_streams", matlabReal .double 2,
    matlabChar "FFTSize", matlabReal .double 15,
    matlabChar "n_inputs", matlabReal .double 2,
    matlabChar "n_bits_in", matlabReal .double 18,
    matlabChar "floating_point", matlabChar "off",
    matlabChar "float_type", matlabChar "single",
    matlabChar "exp_width", matlabReal .double 8,
    matlabChar "frac_width", matlabReal .double 24,
    matlabChar "bram_latency", matlabReal .double 2,
    matlabChar "coeffs_bit_limit", matlabReal .double 8,
    matlabChar "async", matlabChar "on" ]

def fftUnscramblerDefaultsCell : MatlabValue :=
  .cell [1, fftUnscramblerDefaultsList.length] fftUnscramblerDefaultsList

/-- Exact `get_var(key, 'defaults', defaults, varargin{:})` call order from
`fft_unscrambler_init.m` lines 88–98. -/
def fftUnscramblerGetVar (key : String) (varargin : List MatlabValue) : Option MatlabValue :=
  getVar key ([matlabChar "defaults", fftUnscramblerDefaultsCell] ++ varargin)

/-- Exact line 43 early-exit test: `get_var('FFTSize', varargin{:}) == 0` (NO defaults!). -/
def fftUnscramblerEarlyZero (varargin : List MatlabValue) : Bool :=
  match getVar "FFTSize" varargin with
  | some (.numeric cls dims [⟨re, im⟩]) =>
      isNumericOrLogicalClass cls && shapeElementCount dims == 1 &&
      realIsZero re && realIsZero im
  | _ => false

/-! ### `positive_dimension.m` and `fft_float_format.m` -/

/-- Exact semantics of `positive_dimension.m` lines 1–6:
scalar real numeric or logical value whose `double(value)` is finite, integer, and positive. -/
def positiveDimensionVal (v : MatlabValue) : Option Nat :=
  match v with
  | .numeric cls dims [⟨re, im⟩] =>
      if isNumericOrLogicalClass cls && shapeElementCount dims == 1 && realIsZero im then
        match realToInt? re with
        | some n => if 0 < n then some n.toNat else none
        | none => none
      else none
  | _ => none

def isScalarNumericOrLogicalEqual (target : Int) (v : MatlabValue) : Bool :=
  match v with
  | .numeric cls dims [⟨re, im⟩] =>
      isNumericOrLogicalClass cls && shapeElementCount dims == 1 &&
      realEq false re (.finite target 1) && realIsZero im
  | _ => false

def isScalarNumericEqual (target : Int) (v : MatlabValue) : Bool :=
  match v with
  | .numeric cls dims [⟨re, im⟩] =>
      isNumericClass cls && shapeElementCount dims == 1 &&
      realEq false re (.finite target 1) && realIsZero im
  | _ => false

structure FloatFormatResult where
  enabled : Bool
  mode : String
  format : String
  expWidth : Nat
  fracWidth : Nat
  deriving DecidableEq, Repr

/-- Exact semantics of `fft_float_format.m` lines 1–23. -/
def fftFloatFormatVal (enabledVal formatVal expVal fracVal : MatlabValue) :
    Option FloatFormatResult :=
  let enabled := isScalarNumericOrLogicalEqual 1 enabledVal ||
    matlabStrcmpiCharOrString "on" enabledVal
  let mode := if enabled then "on" else "off"
  let isCustom := isScalarNumericEqual 2 formatVal ||
    matlabStrcmpiCharOrString "custom" formatVal
  if isCustom then
    if enabled then
      match positiveDimensionVal expVal, positiveDimensionVal fracVal with
      | some ew, some fw => some ⟨true, mode, "custom", ew, fw⟩
      | _, _ => none
    else
      some ⟨false, mode, "custom", 0, 0⟩
  else
    some ⟨enabled, mode, "single", 8, 24⟩

/-! ### `same_state.m` v3, `same_state_exact.m`, `save_state.m`, and `invalidate_state.m` -/

/-- Exact `state_args` passed to `same_state` (line 123) and `save_state` (line 267):
`'defaults', defaults, 'draw_version', 2, varargin{:}`. -/
def fftUnscramblerStateArgs (varargin : List MatlabValue) : List MatlabValue :=
  [ matlabChar "defaults", fftUnscramblerDefaultsCell,
    matlabChar "draw_version", matlabReal .double 2 ] ++ varargin

structure SavedUserData where
  stateHash : Option Nat
  version : Option Nat
  snapshot : Option (List MatlabValue)
  parameters : List (String × MatlabValue)
  deriving BEq, Repr

def collectParamPairs : List MatlabValue → Option (List (String × MatlabValue))
  | [] => some []
  | .char [1, _] units :: v :: rest =>
      match collectParamPairs rest with
      | some tail =>
          let name := String.ofList (units.map Char.ofNat)
          some ((name, v) :: tail.filter (fun p => p.1 != name))
      | none => none
  | _ => none

/-- Exact `same_state.m` lines 90–97 (snapshot v3):
requires `state_snapshot_version == 3`, nonempty `state`, matching hash,
and recursive `sameValuesList` on `state_snapshot`. -/
def sameStateCheck (ud : Option SavedUserData) (args : List MatlabValue)
    (computedHash : Nat) : Bool :=
  match ud with
  | none => false
  | some s =>
      s.version == some 3 &&
      s.stateHash == some computedHash &&
      match s.snapshot with
      | some snap => sameValuesList snap args
      | none => false

/-- Exact `same_state_exact.m` lines 1–23: runs `sameStateCheck` first, then
verifies exact parameter count, field presence, class equality, and `isequaln`. -/
def sameStateExactCheck (ud : Option SavedUserData) (args : List MatlabValue)
    (computedHash : Nat) : Bool :=
  if !sameStateCheck ud args computedHash then false
  else
    match ud, collectParamPairs args with
    | some s, some pairs =>
        s.parameters.length == pairs.length &&
        pairs.all fun (name, val) =>
          match lookupField s.parameters name with
          | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
          | none => false
    | _, _ => false

/-- Exact `save_state.m` lines 49–65 record builder. -/
def saveStateRecord (isLibrary : Bool) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : SavedUserData :=
  let params := (collectParamPairs paramArgs).getD []
  if isLibrary then
    { stateHash := none, version := none, snapshot := none, parameters := params }
  else
    { stateHash := some computedHash, version := some 3,
      snapshot := some stateArgs, parameters := params }

/-- Exact `save_state.m` lines 66–78 persistent write / separate-key skip logic.
Returns `(wroteUserData, finalUserData)`. -/
def saveStateApply (isLibrary separateKey userDataPersistent : Bool)
    (previous : Option SavedUserData) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : Bool × Option SavedUserData :=
  let next := saveStateRecord isLibrary stateArgs paramArgs computedHash
  if separateKey && userDataPersistent then
    match previous with
    | some prev =>
        let sameMeta := prev.version == next.version && prev.stateHash == next.stateHash
        let sameKey := sameStateCheck (some prev) stateArgs computedHash
        let sameParams := prev.parameters.length == next.parameters.length &&
          next.parameters.all fun (name, val) =>
            match lookupField prev.parameters name with
            | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
            | none => false
        if sameMeta && sameKey && sameParams then (false, some prev)
        else (true, some next)
    | none => (true, some next)
  else
    (true, some next)

/-- Exact `invalidate_state.m` lines 1–9:
clears `ud.state = []` (`stateHash := none`) while leaving `version`, `snapshot`,
and `parameters` intact (so back-populated long mask values remain available). -/
def invalidateStateRecord (ud : Option SavedUserData) : Option SavedUserData :=
  ud.map fun s =>
    if s.stateHash.isSome then { s with stateHash := none } else s

/-- Non-vacuous contract: for ANY prior `SavedUserData` (including populated caches),
`invalidate_state` preserves `version`, `snapshot`, and `parameters` while clearing `stateHash`. -/
theorem invalidate_state_preserves_snapshot_and_params (oldC : SavedUserData) :
    invalidateStateRecord (some oldC) =
      some { oldC with stateHash := none } := by
  cases oldC with
  | mk sh v sn pr =>
    cases sh <;> rfl

/-- Non-vacuous contract: for ANY prior `SavedUserData` (never hardcoded empty),
ANY key `args`, and ANY hash `h`, `same_state` returns `false` after `invalidate_state`. -/
theorem invalidate_state_forces_miss (oldC : SavedUserData)
    (args : List MatlabValue) (h : Nat) :
    sameStateCheck (invalidateStateRecord (some oldC)) args h = false := by
  rw [invalidate_state_preserves_snapshot_and_params]
  simp [sameStateCheck]

theorem invalidate_state_forces_exact_miss (oldC : SavedUserData)
    (args : List MatlabValue) (h : Nat) :
    sameStateExactCheck (invalidateStateRecord (some oldC)) args h = false := by
  simp [sameStateExactCheck, invalidate_state_forces_miss]

/-- Verified contracts for all 11 MATLAB numeric/logical classes, `±∞`, `NaN`,
imag-`NaN`, UTF-16 BMP and surrogate pairs, empty shapes, and `sameValues`. -/
theorem matlab_value_and_equality_contracts :
    -- All 11 numeric/logical classes recognized
    ([MatlabClass.double, .single, .int8, .uint8, .int16, .uint16,
      .int32, .uint32, .int64, .uint64, .logical].all isNumericOrLogicalClass) = true ∧
    -- Cross-class numeric equality in isequaln vs class distinction in sameValues
    isequaln (matlabReal .double 2) (matlabReal .int32 2) = true ∧
    isequaln (matlabReal .double 1) (matlabLogical true) = true ∧
    sameValues (matlabReal .double 2) (matlabReal .int32 2) = false ∧
    sameValues (matlabReal .double 1) (matlabLogical true) = false ∧
    -- NaN and imag-NaN semantics
    isequal (matlabComplex .double .nan (.finite 0 1)) (matlabComplex .double .nan (.finite 0 1)) = false ∧
    isequaln (matlabComplex .double .nan (.finite 0 1)) (matlabComplex .double .nan (.finite 0 1)) = true ∧
    isequal (matlabComplex .double (.finite 1 1) .nan) (matlabComplex .double (.finite 1 1) .nan) = false ∧
    isequaln (matlabComplex .double (.finite 1 1) .nan) (matlabComplex .double (.finite 1 1) .nan) = true ∧
    isequaln (matlabComplex .double (.finite 1 1) .nan) (matlabComplex .double (.finite 2 1) .nan) = false ∧
    -- Signed infinities
    isequaln (matlabComplex .double .posInf (.finite 0 1)) (matlabComplex .double .posInf (.finite 0 1)) = true ∧
    isequaln (matlabComplex .double .negInf (.finite 0 1)) (matlabComplex .double .negInf (.finite 0 1)) = true ∧
    isequaln (matlabComplex .double .posInf (.finite 0 1)) (matlabComplex .double .negInf (.finite 0 1)) = false ∧
    isequaln (matlabComplex .double .posInf (.finite 0 1)) (matlabComplex .double .nan (.finite 0 1)) = false ∧
    -- Empty shapes distinguished by dims
    isequaln (.numeric .double [0, 0] []) (.numeric .double [0, 1] []) = false ∧
    isequaln (.numeric .double [0, 1] []) (.numeric .double [1, 0] []) = false ∧
    -- UTF-16 BMP and surrogate pairs (case-sensitive and distinct from numeric)
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0041]) = true ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0061]) = false ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE00]) = true ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE01]) = false ∧
    isequal (.char [1, 1] [65]) (matlabReal .double 65) = false ∧
    -- Nested cell class distinction in sameValues
    sameValues (.cell [1, 1] [matlabReal .double 1]) (.cell [1, 1] [matlabReal .int32 1]) = false := by
  decide

/-- Positive and negative contracts distinguishing standalone `strcmp` from
cell-element `get_var` lookup and preserving exact `('defaults', defaults, varargin{:})` order. -/
theorem strcmp_and_get_var_contracts :
    -- Standalone strcmp: positive cases (row char, 1x1 scalar cell, empty char)
    matlabStrcmp "on" (matlabChar "on") = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true ∧
    matlabStrcmp "" (.char [1, 0] []) = true ∧
    -- Standalone strcmp: negative cases (column char, nested cell, empty cell, wrong value, non-char)
    matlabStrcmp "on" (.char [2, 1] (asciiToUtf16 "on")) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) = false ∧
    matlabStrcmp "on" (.cell [0, 0] []) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "off"]) = false ∧
    matlabStrcmp "on" (matlabReal .double 1) = false ∧
    -- Cell-element matlabCharEq NEVER unwraps 1x1 scalar cell
    matlabCharEq "on" (matlabChar "on") = true ∧
    matlabCharEq "on" (.cell [1, 1] [matlabChar "on"]) = false ∧
    matlabCharEq "on" (.char [2, 1] (asciiToUtf16 "on")) = false ∧
    -- get_var: odd-key lookup, first-wins, value-slot decoy ignored, nested scalar-cell key rejected
    getVar "FFTSize" [matlabChar "n_inputs", matlabChar "FFTSize", matlabChar "FFTSize", matlabReal .double 8] =
      some (matlabReal .double 8) ∧
    getVar "FFTSize" [matlabChar "FFTSize", matlabReal .double 8, matlabChar "FFTSize", matlabReal .double 10] =
      some (matlabReal .double 8) ∧
    getVar "FFTSize" [.cell [1, 1] [matlabChar "FFTSize"], matlabReal .double 8] = none ∧
    getVar "FFTSize" [.cell [1, 1] [matlabChar "defaults"], fftUnscramblerDefaultsCell] = none ∧
    -- Exact ('defaults', defaults, varargin{:}) order: caller overrides key, but leading 'defaults' wins on fallback
    fftUnscramblerGetVar "FFTSize" [matlabChar "FFTSize", matlabReal .double 6] = some (matlabReal .double 6) ∧
    fftUnscramblerGetVar "FFTSize" [] = some (matlabReal .double 15) ∧
    fftUnscramblerGetVar "FFTSize" [matlabChar "defaults", .cell [1, 2] [matlabChar "FFTSize", matlabReal .double 9]] =
      some (matlabReal .double 15) ∧
    fftUnscramblerGetVar "async" [] = some (matlabChar "on") ∧
    -- Early FFTSize==0 check runs WITHOUT defaults (omitted returns false; explicit 0/false returns true)
    fftUnscramblerEarlyZero [] = false ∧
    fftUnscramblerEarlyZero [matlabChar "FFTSize", matlabReal .double 0] = true ∧
    fftUnscramblerEarlyZero [matlabChar "FFTSize", matlabLogical false] = true ∧
    fftUnscramblerEarlyZero [matlabChar "FFTSize", matlabReal .double 6] = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Positive and negative contracts for `positive_dimension.m` and `fft_float_format.m`. -/
theorem positive_dimension_and_float_format_contracts :
    positiveDimensionVal (matlabReal .double 6) = some 6 ∧
    positiveDimensionVal (matlabReal .uint8 2) = some 2 ∧
    positiveDimensionVal (matlabLogical true) = some 1 ∧
    positiveDimensionVal (matlabLogical false) = none ∧
    positiveDimensionVal (matlabReal .double 0) = none ∧
    positiveDimensionVal (matlabReal .double (-1)) = none ∧
    positiveDimensionVal (.numeric .double [1, 1] [⟨.finite 3 2, .finite 0 1⟩]) = none ∧
    positiveDimensionVal (matlabComplex .double .nan (.finite 0 1)) = none ∧
    positiveDimensionVal (matlabComplex .double .posInf (.finite 0 1)) = none ∧
    positiveDimensionVal (matlabComplex .double (.finite 2 1) (.finite 1 1)) = none ∧
    -- fft_float_format accepts numeric/logical 1 and case-insensitive 'on' / string "ON"
    fftFloatFormatVal (matlabReal .double 0) (matlabChar "single") (matlabReal .double 8) (matlabReal .double 24) =
      some ⟨false, "off", "single", 8, 24⟩ ∧
    fftFloatFormatVal (matlabReal .double 1) (matlabReal .double 1) (matlabReal .double 5) (matlabReal .double 11) =
      some ⟨true, "on", "single", 8, 24⟩ ∧
    fftFloatFormatVal (matlabChar "ON") (matlabChar "Custom") (matlabReal .double 5) (matlabReal .double 11) =
      some ⟨true, "on", "custom", 5, 11⟩ ∧
    fftFloatFormatVal (matlabString "on") (matlabString "CUSTOM") (matlabReal .double 5) (matlabReal .double 11) =
      some ⟨true, "on", "custom", 5, 11⟩ ∧
    fftFloatFormatVal (matlabLogical true) (matlabReal .double 2) (matlabReal .double 0) (matlabReal .double 11) = none ∧
    fftFloatFormatVal (matlabLogical true) (matlabReal .double 2) (matlabReal .double 5) (matlabReal .double 0) = none := by
  decide

/-- State cache v3, `draw_version` 2, `same_state_exact`, and `save_state` contracts. -/
theorem state_cache_v3_and_exact_contracts :
    let args := fftUnscramblerStateArgs [matlabChar "FFTSize", matlabReal .double 6, matlabChar "n_inputs", matlabReal .double 2]
    let argsInt32 := fftUnscramblerStateArgs [matlabChar "FFTSize", matlabReal .int32 6, matlabChar "n_inputs", matlabReal .double 2]
    let argsV1 := [matlabChar "defaults", fftUnscramblerDefaultsCell, matlabChar "draw_version", matlabReal .double 1,
                   matlabChar "FFTSize", matlabReal .double 6, matlabChar "n_inputs", matlabReal .double 2]
    let saved := saveStateRecord false args args 42
    let legacyV2 := { saved with version := some 2 }
    sameStateCheck (some saved) args 42 = true ∧
    sameStateExactCheck (some saved) args 42 = true ∧
    sameStateCheck (some saved) argsInt32 42 = false ∧
    sameStateCheck (some saved) argsV1 42 = false ∧
    sameStateCheck (some legacyV2) args 42 = false ∧
    (saveStateApply false true true (some saved) args args 42).1 = false ∧
    (saveStateApply false true true (some saved) argsInt32 argsInt32 42).1 = true ∧
    sameStateCheck (invalidateStateRecord (some saved)) args 42 = false := by
  decide

end Casper.FftUnscrambler
