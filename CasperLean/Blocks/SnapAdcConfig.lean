import CasperLean.Blocks.SnapAdcQuantizer
import Init.Data.Rat.Lemmas

/-!
Resolved configuration and initializer control flow for the pinned
`xps_library/ADCs/snap_adc` family. The mask offers six selections, but the
initializer validates positive finite integral resolution before its exact typed
cache. Its defaults cell captures the current resolution and block name. The
module also models gateway naming, consumed clock requirements, and the
VHDL sampled-edge capture counter. MATLAB parsing, host exceptions, hashing,
physical clock/metastability behavior, and editor mutation are external boundaries.
-/
namespace Casper.Blocks.SnapAdc

/-- Finite exact resolved values and the three nonfinite comparison classes.
NaN payloads and the sign of zero do not affect this initializer branch. -/
inductive Number where
  | finite (value : Rat)
  | negInf
  | posInf
  | nan
  deriving DecidableEq

/-- All three public numeric mask values and the naming context. `snapInputs`
and `sampleRate` are retained even though the simulation initializer ignores
them. Nonfinite sample-rate text is a MATLAB resolution boundary; no finite
rate, including a negative or zero rate, is silently rejected here. -/
structure Parameters where
  resolution : Number
  sampleRate : Rat
  snapInputs : Int
  blockName : String
  deriving DecidableEq

/-- Defaults read from the library mask, not invented initializer fallbacks. -/
def maskDefaults : Parameters :=
  { resolution := .finite 8
    sampleRate := 250
    snapInputs := 12
    blockName := "xps_library/ADCs/snap_adc" }

/-- The exact comparison branch in `adc_snap_init.m`, lines 48--55. -/
def selectedWidth : Number → Width
  | .finite q => if q ≤ 8 then .w8 else .w16
  | .negInf => .w8
  | .posInf => .w16
  | .nan => .w16

/-- Independent exhaustive branch contract. Finite numbers are not restricted
to natural or integer resolutions, or to the two popup entries. -/
def WidthContract : Number → Width → Prop
  | .finite q, w => (q ≤ 8 ∧ w = .w8) ∨ (¬q ≤ 8 ∧ w = .w16)
  | .negInf, w => w = .w8
  | .posInf, w => w = .w16
  | .nan, w => w = .w16

/-- Every resolved comparison class satisfies the independent width contract. -/
theorem configuration_partition (r : Number) :
    WidthContract r (selectedWidth r) := by
  cases r with
  | finite q =>
    by_cases h : q ≤ 8 <;> simp [WidthContract, selectedWidth, h]
  | negInf => rfl
  | posInf => rfl
  | nan => rfl

theorem width_contract_unique (r : Number) (a b : Width)
    (ha : WidthContract r a) (hb : WidthContract r b) : a = b := by
  cases r with
  | finite q =>
    by_cases h : q ≤ 8
    · simp only [WidthContract, h, true_and, not_true_eq_false, false_and,
        or_false] at ha hb
      exact ha.trans hb.symm
    · simp only [WidthContract, h, false_and, not_false_eq_true, true_and,
        false_or] at ha hb
      exact ha.trans hb.symm
  | negInf => exact ha.trans hb.symm
  | posInf => exact ha.trans hb.symm
  | nan => exact ha.trans hb.symm

/-- Formatting alone has two branches even outside the mask's six choices. -/
theorem selected_width_exhaustive (r : Number) :
    selectedWidth r = .w8 ∨ selectedWidth r = .w16 := by
  cases r with
  | finite q =>
    by_cases h : q ≤ 8 <;> simp [selectedWidth, h]
  | negInf => exact Or.inl rfl
  | posInf => exact Or.inr rfl
  | nan => exact Or.inr rfl

theorem finite_low_width (q : Rat) (h : q ≤ 8) :
    selectedWidth (.finite q) = .w8 := by simp [selectedWidth, h]

theorem finite_high_width (q : Rat) (h : ¬q ≤ 8) :
    selectedWidth (.finite q) = .w16 := by simp [selectedWidth, h]

theorem nonfinite_widths :
    selectedWidth .negInf = .w8 ∧
    selectedWidth .posInf = .w16 ∧
    selectedWidth .nan = .w16 := ⟨rfl, rfl, rfl⟩

/-- The resolved scalar guard of validateattributes: finite, positive, integral.
The Number boundary already excludes nonscalar, complex and nonnumeric host values. -/
def ValidResolution : Number → Prop
  | .finite q => 0 < q ∧ q.den = 1
  | _ => False

instance instDecidableValidResolution (r : Number) : Decidable (ValidResolution r) := by
  cases r <;> unfold ValidResolution <;> infer_instance

def validResolution (r : Number) : Bool := decide (ValidResolution r)

theorem valid_resolution_iff (r : Number) :
    validResolution r = true ↔ ValidResolution r := by simp [validResolution]

/-- Resolved non-cell payloads use canonical isequaln classes. Numeric NaNs use
Number.nan and signed zero has one rational representation. The host boundary
must encode any other class by an equality-preserving normalized token. -/
inductive CacheAtom where
  | number (value : Number)
  | text (value : String)
  | logical (value : Bool)
  | normalized (value : String)
  deriving DecidableEq

/- Every node preserves MATLAB class and size; cells recurse over ordered
children. A leaf token never discards its enclosing numeric class or dimensions. -/
mutual
  inductive CacheValue where
    | leaf (className : String) (dimensions : List Nat) (values : List CacheAtom)
    | cell (dimensions : List Nat) (values : CacheValues)
    deriving DecidableEq
  inductive CacheValues where
    | nil
    | cons (head : CacheValue) (tail : CacheValues)
    deriving DecidableEq
end

def typedValueMatch (a b : CacheValue) : Bool := decide (a = b)

theorem typed_value_match_iff (a b : CacheValue) :
    typedValueMatch a b = true ↔ a = b := by simp [typedValueMatch]

theorem typed_class_change_misses (a b : String) (dims : List Nat)
    (values : List CacheAtom) (h : a ≠ b) :
    typedValueMatch (.leaf a dims values) (.leaf b dims values) = false := by
  simp [typedValueMatch, h]

theorem typed_cell_dimensions_miss (a b : List Nat) (values : CacheValues)
    (h : a ≠ b) :
    typedValueMatch (.cell a values) (.cell b values) = false := by
  simp [typedValueMatch, h]

/-- The fixed framing is {defaults,{adc_resolution,resolution,block_name,blk},
drawing_version,3,varargin...}. The defaults are a scalar double and character
row by construction; each remaining evaluated argument retains its full type
and shape through CacheValue. Ordered arguments are not converted to a map. -/
structure CacheKey where
  defaultsResolution : Number
  defaultsBlockName : String
  drawingVersion : Nat
  arguments : List CacheValue
  deriving DecidableEq

def drawingKey (p : Parameters) (arguments : List CacheValue) : CacheKey :=
  ⟨p.resolution, p.blockName, 3, arguments⟩

/-- Missing/malformed userdata is represented by saved=none. This includes an
outer/defaults cell with a different class, shape or fixed framing from the
current call; CacheKey is the canonical framing projection, not a coercion of
such mismatches. An empty state hash is none. Hashing and MATLAB evaluation are
external; equality never relies on collision freedom. -/
structure CacheSnapshot where
  version : Nat
  hash : Option Nat
  key : CacheKey
  deriving DecidableEq

structure CacheContext where
  saved : Option CacheSnapshot
  currentHash : Nat
  arguments : List CacheValue
  deriving DecidableEq

def emptyCacheContext : CacheContext := ⟨none, 0, []⟩

def exactCacheHit (p : Parameters) (ctx : CacheContext) : Bool :=
  match ctx.saved with
  | none => false
  | some saved => decide (saved.version = 3 ∧ saved.hash = some ctx.currentHash ∧
      saved.key = drawingKey p ctx.arguments)

theorem exact_cache_hit_iff (p : Parameters) (ctx : CacheContext) :
    exactCacheHit p ctx = true ↔
      ∃ saved, ctx.saved = some saved ∧ saved.version = 3 ∧
        saved.hash = some ctx.currentHash ∧ saved.key = drawingKey p ctx.arguments := by
  cases h : ctx.saved <;> simp [exactCacheHit, h]

theorem hash_collision_forces_miss (p : Parameters) (ctx : CacheContext)
    (saved : CacheSnapshot) (hs : ctx.saved = some saved)
    (different : saved.key ≠ drawingKey p ctx.arguments) :
    exactCacheHit p ctx = false := by
  simp [exactCacheHit, hs, different]

theorem typed_argument_change_forces_miss (p : Parameters) (ctx : CacheContext)
    (saved : CacheSnapshot) (hs : ctx.saved = some saved)
    (different : saved.key.arguments ≠ ctx.arguments) :
    exactCacheHit p ctx = false := by
  apply hash_collision_forces_miss p ctx saved hs
  intro h
  exact different (congrArg CacheKey.arguments h)

theorem block_rename_forces_miss (p : Parameters) (ctx : CacheContext)
    (saved : CacheSnapshot) (hs : ctx.saved = some saved)
    (different : saved.key.defaultsBlockName ≠ p.blockName) :
    exactCacheHit p ctx = false := by
  apply hash_collision_forces_miss p ctx saved hs
  intro h
  exact different (congrArg CacheKey.defaultsBlockName h)

theorem stale_snapshot_version_misses (p : Parameters) (ctx : CacheContext)
    (saved : CacheSnapshot) (hs : ctx.saved = some saved) (old : saved.version ≠ 3) :
    exactCacheHit p ctx = false := by simp [exactCacheHit, hs, old]

theorem empty_snapshot_hash_misses (p : Parameters) (ctx : CacheContext)
    (saved : CacheSnapshot) (hs : ctx.saved = some saved) (empty : saved.hash = none) :
    exactCacheHit p ctx = false := by simp [exactCacheHit, hs, empty]

/-- The fixed defaults/drawing-version framing adds four entries, so the parity
of the trailing argument list is exactly the parity tested by save_state. -/
def argumentsWritable (ctx : CacheContext) : Bool := decide (ctx.arguments.length % 2 = 0)

/-- save_state returns without a write for an odd name/value list. Otherwise
it writes a usable drawing key only for non-library blocks. The caller supplies
the resolved hash; failures of host field assignment remain host exceptions. -/
def saveExactCache (p : Parameters) (ctx : CacheContext) (isLibrary : Bool) : CacheContext :=
  if argumentsWritable ctx then
    { ctx with saved := if isLibrary then none
        else some ⟨3, some ctx.currentHash, drawingKey p ctx.arguments⟩ }
  else ctx

def invalidateExactCache (ctx : CacheContext) : CacheContext := { ctx with saved := none }

theorem successful_save_exact_cache (p : Parameters) (ctx : CacheContext)
    (writable : argumentsWritable ctx = true) :
    exactCacheHit p (saveExactCache p ctx false) = true := by
  simp [saveExactCache, exactCacheHit, writable]

theorem library_save_not_cached (p : Parameters) (ctx : CacheContext)
    (writable : argumentsWritable ctx = true) :
    exactCacheHit p (saveExactCache p ctx true) = false := by
  simp [saveExactCache, exactCacheHit, writable]

theorem rejected_save_preserves_cache (p : Parameters) (ctx : CacheContext)
    (isLibrary : Bool) (rejected : argumentsWritable ctx = false) :
    saveExactCache p ctx isLibrary = ctx := by simp [saveExactCache, rejected]

theorem invalidated_cache_misses (p : Parameters) (ctx : CacheContext) :
    exactCacheHit p (invalidateExactCache ctx) = false := rfl

inductive InitOutcome where
  | cached
  | rejectedResolution
  | rejectedMask
  | drawn (width : Width)
  deriving DecidableEq

/-- Public source initializer: validate before the exact versioned typed cache,
then check mask type before invalidation and graph mutation on a miss. -/
def initializeExactGraph (ctx : CacheContext) (maskMatches : Bool)
    (p : Parameters) : InitOutcome :=
  if validResolution p.resolution then
    if exactCacheHit p ctx then .cached
    else if maskMatches then .drawn (selectedWidth p.resolution) else .rejectedMask
  else .rejectedResolution

/-- Independent complete branch relation. It does not call the executable
initializer or selectedWidth. The typed cache relation is shared deliberately. -/
def InitializationContract (ctx : CacheContext) (maskMatches : Bool)
    (p : Parameters) (result : InitOutcome) : Prop :=
  (¬ValidResolution p.resolution ∧ result = .rejectedResolution) ∨
  (ValidResolution p.resolution ∧ exactCacheHit p ctx = true ∧ result = .cached) ∨
  (ValidResolution p.resolution ∧ exactCacheHit p ctx = false ∧
    maskMatches = false ∧ result = .rejectedMask) ∨
  (ValidResolution p.resolution ∧ exactCacheHit p ctx = false ∧
    maskMatches = true ∧ ∃ w, result = .drawn w ∧ WidthContract p.resolution w)

theorem exact_initialization_contract (ctx : CacheContext) (maskMatches : Bool)
    (p : Parameters) :
    InitializationContract ctx maskMatches p (initializeExactGraph ctx maskMatches p) := by
  by_cases valid : ValidResolution p.resolution
  · cases hit : exactCacheHit p ctx <;> cases maskMatches
    · simp [InitializationContract, initializeExactGraph, validResolution, valid, hit]
    · simp [InitializationContract, initializeExactGraph, validResolution, valid, hit,
        configuration_partition]
    · simp [InitializationContract, initializeExactGraph, validResolution, valid, hit]
    · simp [InitializationContract, initializeExactGraph, validResolution, valid, hit]
  · simp [InitializationContract, initializeExactGraph, validResolution, valid]

/-- Restated baseline declaration now quantifies an exact typed cache context. -/
theorem initialization_contract (ctx : CacheContext) (maskMatches : Bool)
    (p : Parameters) :
    InitializationContract ctx maskMatches p (initializeExactGraph ctx maskMatches p) :=
  exact_initialization_contract ctx maskMatches p

theorem resolution_validation_precedes_cache (ctx : CacheContext)
    (maskMatches : Bool) (p : Parameters) (invalid : ¬ValidResolution p.resolution) :
    initializeExactGraph ctx maskMatches p = .rejectedResolution := by
  simp [initializeExactGraph, validResolution, invalid]

theorem exact_cached_iff (ctx : CacheContext) (maskMatches : Bool) (p : Parameters) :
    initializeExactGraph ctx maskMatches p = .cached ↔
      ValidResolution p.resolution ∧ exactCacheHit p ctx = true := by
  by_cases valid : ValidResolution p.resolution <;>
    cases hit : exactCacheHit p ctx <;> cases maskMatches <;>
    simp [initializeExactGraph, validResolution, valid, hit]

/-- Restated cache witness: legal resolution and the exact version-three key
are required before a cache hit can bypass the mask check. -/
theorem cache_precedes_mask_check (ctx : CacheContext) (p : Parameters)
    (valid : ValidResolution p.resolution) (hit : exactCacheHit p ctx = true) :
    initializeExactGraph ctx false p = .cached := by
  simp [initializeExactGraph, validResolution, valid, hit]

theorem mismatch_rejected_before_redraw (ctx : CacheContext) (p : Parameters)
    (valid : ValidResolution p.resolution) (miss : exactCacheHit p ctx = false) :
    initializeExactGraph ctx false p = .rejectedMask := by
  simp [initializeExactGraph, validResolution, valid, miss]

theorem exact_uncached_matching_redraw (ctx : CacheContext) (p : Parameters)
    (valid : ValidResolution p.resolution) (miss : exactCacheHit p ctx = false) :
    initializeExactGraph ctx true p = .drawn (selectedWidth p.resolution) := by
  simp [initializeExactGraph, validResolution, valid, miss]

theorem uncached_matching_redraw (ctx : CacheContext) (p : Parameters)
    (valid : ValidResolution p.resolution) (miss : exactCacheHit p ctx = false) :
    initializeExactGraph ctx true p = .drawn (selectedWidth p.resolution) :=
  exact_uncached_matching_redraw ctx p valid miss

/-- Ignored rate/input fields do not affect this initializer when the resolved
arguments and default resolution/name remain unchanged. -/
theorem initializer_irrelevance (ctx : CacheContext) (maskMatches : Bool)
    (p q : Parameters) (hres : p.resolution = q.resolution)
    (hname : p.blockName = q.blockName) :
    initializeExactGraph ctx maskMatches p = initializeExactGraph ctx maskMatches q := by
  simp only [initializeExactGraph, exactCacheHit, drawingKey, hres, hname]
  rfl

/-- The two resolution popup values are 8 and 12, not 8 and 16. -/
def maskResolution : Width → Number
  | .w8 => .finite 8
  | .w16 => .finite 12

def MaskInputs (n : Int) : Prop := n = 3 ∨ n = 6 ∨ n = 12

def MaskSelectable (p : Parameters) : Prop :=
  MaskInputs p.snapInputs ∧
    (p.resolution = .finite 8 ∨ p.resolution = .finite 12)

/-- A mask selection with arbitrary finite sample rate and naming context. -/
def maskMode (inputs : Int) (w : Width) (rate : Rat) (name : String) : Parameters :=
  { resolution := maskResolution w
    sampleRate := rate
    snapInputs := inputs
    blockName := name }

theorem mask_resolution_width (w : Width) :
    selectedWidth (maskResolution w) = w := by cases w <;> rfl

theorem mask_mode_selectable (inputs : Int) (w : Width) (rate : Rat)
    (name : String) (h : MaskInputs inputs) :
    MaskSelectable (maskMode inputs w rate name) := by
  cases w
  · exact ⟨h, Or.inl rfl⟩
  · exact ⟨h, Or.inr rfl⟩

/-- Productive witnesses for all six popup modes, quantified over both other
fields; no sample-rate positivity or upper bound is assumed by the source. -/
theorem mask_mode_productive (inputs : Int) (w : Width) (rate : Rat)
    (name : String) (h : MaskInputs inputs) :
    MaskSelectable (maskMode inputs w rate name) ∧
    initializeExactGraph emptyCacheContext true (maskMode inputs w rate name) = .drawn w := by
  refine ⟨mask_mode_selectable inputs w rate name h, ?_⟩
  cases w <;> rfl

/-- The mask partition is exactly the product of its three and two choices. -/
theorem canonical_mask_exhaustive (p : Parameters) :
    MaskSelectable p ↔
    (p.snapInputs = 3 ∨ p.snapInputs = 6 ∨ p.snapInputs = 12) ∧
    (p.resolution = maskResolution .w8 ∨ p.resolution = maskResolution .w16) := by
  rfl

theorem mask_defaults_selectable : MaskSelectable maskDefaults :=
  ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

theorem mask_defaults_redraw :
    initializeExactGraph emptyCacheContext true maskDefaults = .drawn .w8 := rfl

/-- Exposes that zero/negative rate and a non-popup input count are not rejected
by this initializer; hardware usefulness is a separate question. -/
theorem unvalidated_sample_rate_and_input_count :
    initializeExactGraph emptyCacheContext true { maskDefaults with sampleRate := 0, snapInputs := 0 }
      = .drawn .w8 ∧
    initializeExactGraph emptyCacheContext true { maskDefaults with sampleRate := -1, snapInputs := -3 }
      = .drawn .w8 := ⟨rfl, rfl⟩

/-- The early guard rejects zero, negative, fractional and nonfinite resolutions,
even if an exact cache context is supplied. Positive integral 17 remains legal. -/
theorem invalid_resolution_rejected (ctx : CacheContext) (maskMatches : Bool) :
    initializeExactGraph ctx maskMatches { maskDefaults with resolution := .finite (-1) }
      = .rejectedResolution ∧
    initializeExactGraph ctx maskMatches { maskDefaults with resolution := .finite 0 }
      = .rejectedResolution ∧
    initializeExactGraph ctx maskMatches
      { maskDefaults with resolution := .finite ({ num := 17, den := 2 } : Rat) }
      = .rejectedResolution ∧
    initializeExactGraph ctx maskMatches { maskDefaults with resolution := .nan }
      = .rejectedResolution ∧ ValidResolution (.finite 17) := by
  have hneg : ¬ValidResolution (.finite (-1)) := by decide
  have hzero : ¬ValidResolution (.finite 0) := by decide
  have hfrac : ¬ValidResolution (.finite ({ num := 17, den := 2 } : Rat)) := by decide
  have hnan : ¬ValidResolution .nan := by decide
  have h17 : ValidResolution (.finite 17) := by decide
  simp [initializeExactGraph, validResolution, hneg, hzero, hfrac, hnan, h17]

/-- The backend's independent width branch in `snap_adc.py` lines 18--24.
This records that calculation only, not success of HDL generation. -/
def backendWidth : Number → Width
  | .finite q => if q ≤ 8 then .w8 else if q ≤ 16 then .w16 else .w8
  | .negInf => .w8
  | .posInf => .w8
  | .nan => .w8

theorem backend_width_agreement (q : Rat) (h : q ≤ 16) :
    backendWidth (.finite q) = selectedWidth (.finite q) := by
  by_cases h8 : q ≤ 8 <;> simp [backendWidth, selectedWidth, h8, h]

/-- A preserved out-of-popup discrepancy; the backend is not privately repaired. -/
theorem backend_17_discrepancy :
    selectedWidth (.finite 17) = .w16 ∧
    backendWidth (.finite 17) = .w8 := ⟨rfl, rfl⟩

/-! ## Source and backend gateway names -/

def AsciiAlnum (c : Char) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
  (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
  (97 ≤ c.toNat ∧ c.toNat ≤ 122)

instance instDecidableAsciiAlnum (c : Char) : Decidable (AsciiAlnum c) := by
  unfold AsciiAlnum
  infer_instance

/-- clear_name preserves underscores before collapsing runs. -/
def matlabNameChar (c : Char) : Char :=
  if AsciiAlnum c ∨ c = '_' then c else '_'

/-- gateway_name(clean_stem=True) treats every non-alphanumeric character as
a separator. Its maximal-run regex and strip share the normal form below. -/
def jasperNameChar (c : Char) : Char := if AsciiAlnum c then c else '_'

theorem sanitizer_character_agreement (c : Char) : matlabNameChar c = jasperNameChar c := by
  by_cases h : AsciiAlnum c
  · simp [matlabNameChar, jasperNameChar, h]
  · by_cases hu : c = '_'
    · simp [matlabNameChar, jasperNameChar, hu]
    · simp [matlabNameChar, jasperNameChar, h, hu]

def collapseNameSeparators : List Char → Bool → List Char
  | [], _ => []
  | c :: cs, previousSeparator =>
    if c = '_' then
      if previousSeparator then collapseNameSeparators cs true
      else '_' :: collapseNameSeparators cs true
    else c :: collapseNameSeparators cs false

def normalizeNameSeparators (cs : List Char) : List Char :=
  ((collapseNameSeparators cs true).reverse.dropWhile (fun c => c == '_')).reverse

/-- Total normal form of the successful clear_name calculation. The actual
MATLAB helper can raise on an empty/all-separator stem; execution claims use
UsableGatewayPath rather than silently totalizing that source exception. -/
def cleanNameMatlab (path : String) : String :=
  String.ofList (normalizeNameSeparators (path.toList.map matlabNameChar))

def cleanNameJasper (path : String) : String :=
  String.ofList (normalizeNameSeparators (path.toList.map jasperNameChar))

def UsableGatewayPath (path : String) : Prop := cleanNameMatlab path ≠ ""

theorem clean_name_normal_form_agreement (path : String) :
    cleanNameMatlab path = cleanNameJasper path := by
  have h : matlabNameChar = jasperNameChar := funext sanitizer_character_agreement
  simp [cleanNameMatlab, cleanNameJasper, h]

/-- Both callers use the original full block path. The backend records it in
gateway_source_path before toolflow may rewrite fullpath/fullname. -/
def maskGatewayName (gatewaySourcePath suffix : String) : String :=
  cleanNameMatlab gatewaySourcePath ++ "_" ++ suffix

def jasperGatewayName (gatewaySourcePath suffix : String) : String :=
  cleanNameJasper gatewaySourcePath ++ "_" ++ suffix

theorem gateway_name_agreement (gatewaySourcePath suffix : String)
    (_usable : UsableGatewayPath gatewaySourcePath) :
    maskGatewayName gatewaySourcePath suffix = jasperGatewayName gatewaySourcePath suffix := by
  simp [maskGatewayName, jasperGatewayName, clean_name_normal_form_agreement]

def gatewaySuffixes : List String :=
  ["a1", "a2", "a3", "a4", "b1", "b2", "b3", "b4", "c1", "c2", "c3", "c4"]

theorem all_gateway_names_agree (path : String) (_usable : UsableGatewayPath path) :
    gatewaySuffixes.map (maskGatewayName path) =
      gatewaySuffixes.map (jasperGatewayName path) := by
  have h : maskGatewayName path = jasperGatewayName path := by
    funext suffix
    exact gateway_name_agreement path suffix _usable
  rw [h]

theorem repeated_underscore_name_agreement :
    maskGatewayName "top__level/ADC___snap" "a1" = "top_level_ADC_snap_a1" ∧
    jasperGatewayName "top__level/ADC___snap" "a1" = "top_level_ADC_snap_a1" := by decide

/-! ## Required clock resource consumed by design-rule checking -/

def syncRegisterRequires (previous : List String) : List String := previous ++ ["wb_clk"]

def ResourceSatisfied (requirements available : List String) : Prop :=
  ∀ resource, resource ∈ requirements → resource ∈ available

/-- sw_reg_sync appends wb_clk to the requires attribute read by toolflow DRC.
This is a requirement of the generated child, not the parent HAD1511 list. -/
theorem sync_register_clock_requirement (previous available : List String) :
    ResourceSatisfied (syncRegisterRequires previous) available ↔
      ResourceSatisfied previous available ∧ "wb_clk" ∈ available := by
  simp [ResourceSatisfied, syncRegisterRequires, List.mem_append, or_imp, forall_and]

def firstChildRequires (isFirst : Bool) (previous : List String) : List String :=
  if isFirst then syncRegisterRequires previous else []

theorem first_child_clock_requirement (previous available : List String) :
    ResourceSatisfied (firstChildRequires true previous) available ↔
      ResourceSatisfied previous available ∧ "wb_clk" ∈ available :=
  sync_register_clock_requirement previous available

theorem repeated_instance_has_no_new_clock_child (previous available : List String) :
    ResourceSatisfied (firstChildRequires false previous) available := by
  simp [firstChildRequires, ResourceSatisfied]

/-! ## Exact sampled two-state snapshot control

Each step is one rising fabric clock edge. Both VHDL processes read the old
history and frame clock. Physical clocks, metastability, and non-binary std_logic
states are outside this resolved synchronous model. The deterministic phase,
history, reset, 11-bit counter, write enable and address behavior are modeled.
-/

structure SnapshotState where
  frameClock : Bool
  olderRequest : Bool
  newerRequest : Bool
  counter : Fin 2048
  deriving DecidableEq

def snapshotReset : SnapshotState := ⟨false, false, false, 0⟩

def snapshotStart (s : SnapshotState) : Bool :=
  decide (s.olderRequest = false ∧ s.newerRequest = true ∧ s.frameClock = true)

def snapshotCounterNext (s : SnapshotState) : Fin 2048 :=
  if snapshotStart s then 0
  else if h : s.counter.val < 1024 then ⟨s.counter.val + 1, by omega⟩
  else s.counter

def snapshotStep (s : SnapshotState) (reset request : Bool) : SnapshotState :=
  if reset then snapshotReset else
    { frameClock := !s.frameClock
      olderRequest := if s.frameClock then s.newerRequest else s.olderRequest
      newerRequest := if s.frameClock then request else s.newerRequest
      counter := snapshotCounterNext s }

def snapshotWriteEnable (s : SnapshotState) : Bool := decide (s.counter.val < 1024)

def snapshotAddress (s : SnapshotState) : Fin 1024 :=
  ⟨s.counter.val % 1024, Nat.mod_lt _ (by decide)⟩

def SnapshotControlContract (s : SnapshotState) (reset request : Bool)
    (result : SnapshotState) : Prop :=
  if reset then result = snapshotReset else
    result.frameClock = !s.frameClock ∧
    result.olderRequest = (if s.frameClock then s.newerRequest else s.olderRequest) ∧
    result.newerRequest = (if s.frameClock then request else s.newerRequest) ∧
    result.counter.val =
      (if s.olderRequest = false ∧ s.newerRequest = true ∧ s.frameClock = true then 0
       else if s.counter.val < 1024 then s.counter.val + 1 else s.counter.val)

theorem snapshot_start_iff (s : SnapshotState) :
    snapshotStart s = true ↔
      s.olderRequest = false ∧ s.newerRequest = true ∧ s.frameClock = true := by
  simp [snapshotStart]

/-- The complete independent next-state relation, including old-signal phase. -/
theorem snapshot_control_contract (s : SnapshotState) (reset request : Bool) :
    SnapshotControlContract s reset request (snapshotStep s reset request) := by
  cases reset with
  | true => rfl
  | false =>
    by_cases edge : s.olderRequest = false ∧ s.newerRequest = true ∧ s.frameClock = true <;>
      by_cases active : s.counter.val < 1024 <;>
      simp [SnapshotControlContract, snapshotStep, snapshotCounterNext, snapshotStart, edge, active]

theorem snapshot_output_contract (s : SnapshotState) :
    (snapshotWriteEnable s = true ↔ s.counter.val < 1024) ∧
    (snapshotAddress s).val = s.counter.val % 1024 := by
  simp [snapshotWriteEnable, snapshotAddress]

/-- Reset starts at address zero with write enable asserted, as the VHDL does. -/
theorem snapshot_reset_writes (s : SnapshotState) (request : Bool) :
    snapshotStep s true request = snapshotReset ∧
    snapshotWriteEnable snapshotReset = true ∧ (snapshotAddress snapshotReset).val = 0 := by
  simp [snapshotStep, snapshotReset, snapshotWriteEnable, snapshotAddress]

theorem snapshot_sampled_assertion_restarts (s : SnapshotState) (request : Bool)
    (edge : snapshotStart s = true) :
    (snapshotStep s false request).counter.val = 0 := by
  simp [snapshotStep, snapshotCounterNext, edge]

/-- A sampled release (10) does not start a new window on either phase. This
does not confuse the current raw request with the old sampled history. -/
theorem snapshot_release_no_restart (s : SnapshotState) (request : Bool)
    (old : s.olderRequest = true) (new : s.newerRequest = false) :
    snapshotStart s = false ∧
    (snapshotStep s false request).counter.val =
      (if s.counter.val < 1024 then s.counter.val + 1 else s.counter.val) := by
  by_cases active : s.counter.val < 1024 <;>
    simp [snapshotStart, snapshotStep, snapshotCounterNext, old, new, active]

theorem snapshot_start_consumed_once (s : SnapshotState) (request nextRequest : Bool)
    (edge : snapshotStart s = true) :
    snapshotStart (snapshotStep s false request) = false ∧
    snapshotStart (snapshotStep (snapshotStep s false request) false nextRequest) = false := by
  rcases (snapshot_start_iff s).mp edge with ⟨old, new, phase⟩
  simp [snapshotStart, snapshotStep, new, phase]

/-- Sampling a newly asserted request at old frame=true produces history 01
on the low phase. The next edge restores the high phase; the following edge
consumes that history. No reset or counter restart occurs one phase early. -/
theorem snapshot_sampled_phase_contract (s : SnapshotState) (later finalRequest : Bool)
    (old : s.olderRequest = false) (new : s.newerRequest = false)
    (phase : s.frameClock = true) :
    snapshotStart (snapshotStep s false true) = false ∧
    snapshotStart (snapshotStep (snapshotStep s false true) false later) = true ∧
    (snapshotStep (snapshotStep (snapshotStep s false true) false later)
      false finalRequest).counter.val = 0 := by
  simp [snapshotStart, snapshotStep, snapshotCounterNext, old, new, phase]

theorem snapshot_counter_increments (s : SnapshotState) (request : Bool)
    (noEdge : snapshotStart s = false) (active : s.counter.val < 1024) :
    (snapshotStep s false request).counter.val = s.counter.val + 1 := by
  simp [snapshotStep, snapshotCounterNext, noEdge, active]

theorem snapshot_counter_stops (s : SnapshotState) (request : Bool)
    (noEdge : snapshotStart s = false) (stopped : 1024 ≤ s.counter.val) :
    (snapshotStep s false request).counter = s.counter ∧ snapshotWriteEnable s = false := by
  have h : ¬s.counter.val < 1024 := by omega
  simp [snapshotStep, snapshotCounterNext, noEdge, h, snapshotWriteEnable]

theorem snapshot_reachable_counter_bound (s : SnapshotState) (reset request : Bool)
    (bound : s.counter.val ≤ 1024) :
    (snapshotStep s reset request).counter.val ≤ 1024 := by
  cases reset
  · cases edge : snapshotStart s
    · by_cases active : s.counter.val < 1024
      · simp [snapshotStep, snapshotCounterNext, edge, active]; omega
      · simpa [snapshotStep, snapshotCounterNext, edge, active] using bound
    · simp [snapshotStep, snapshotCounterNext, edge]
  · simp [snapshotStep, snapshotReset]

theorem snapshot_last_write_then_stop (s : SnapshotState) (request : Bool)
    (noEdge : snapshotStart s = false) (last : s.counter.val = 1023) :
    snapshotWriteEnable s = true ∧ (snapshotAddress s).val = 1023 ∧
    (snapshotStep s false request).counter.val = 1024 ∧
    snapshotWriteEnable (snapshotStep s false request) = false ∧
    (snapshotAddress (snapshotStep s false request)).val = 0 := by
  simp [snapshotWriteEnable, snapshotAddress, snapshotStep, snapshotCounterNext, noEdge, last]
  decide

end Casper.Blocks.SnapAdc
