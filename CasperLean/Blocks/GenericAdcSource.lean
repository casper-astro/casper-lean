import Std

/-!
Source-bound declarations for the exact `xps_library/ADCs/generic_adc` mask.
The checker binds these constants to pinned source bytes.  These declarations
do not claim that Lean executes MATLAB or supplies unspecified vendor defaults.
-/

namespace Casper.Blocks.GenericAdc

/-- Resolved integer mask values.  Negative and zero values are retained. -/
structure RawConfig where
  inputs : Int
  outputs : Int
  bits : Int
  interleaved : Bool
  overRange : Bool
  sync : Bool
  dataValid : Bool
  deriving DecidableEq

namespace Source

def catalogEntry : String := "xps_library/ADCs/generic_adc"
def repository : String := "xzackli/mlib_devel"
def sourceRef : String := "refs/heads/m2025a"
def sourceRefKind : String := "branch"
def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def libraryPath : String := "xps_library/xps_library.slx"
def librarySha256 : String :=
  "3e91ad42ece677c56eb6ba1d1526648423e30f2b447e54ba0b59178510496bbe"
def maskSID : String := "258:268"
def graphMember : String := "simulink/systems/system_258_268.xml"
def graphSha256 : String :=
  "488e3308f4a32c9b5b5865ffd042141cd470412257d893d8aac2f4eee6d68ef6"
def initializerPath : String := "xps_library/generic_adc_init.m"
def initializerSha256 : String :=
  "a6a5b8770a1c5d2a9d0bac427b84b6d518f78c0cebb74b2abf5eff5763ffb66a"
def commonPath : String := "xps_library/adc_common.m"
def commonSha256 : String :=
  "656b01bb1a3eecc85885cc12faeada3eb824cd93326c07258823a567f9e1b9c0"

def maskDefaults : RawConfig :=
  ⟨1, 4, 8, false, false, true, false⟩

def initializerDefaults : RawConfig :=
  ⟨2, 4, 8, false, false, false, false⟩

/-- `strcmp(value, 'on')`: no other raw string enables a branch. -/
def enabled (value : String) : Bool := value == "on"

theorem enabled_iff (value : String) : enabled value = true ↔ value = "on" := by
  simp [enabled]

theorem defaults_are_distinct :
    maskDefaults.inputs = 1 ∧ initializerDefaults.inputs = 2 ∧
    maskDefaults.sync = true ∧ initializerDefaults.sync = false ∧
    maskDefaults ≠ initializerDefaults := by
  decide

/-- The integer-resolved part of the guard runs before any cache lookup.
    Nonnumeric, nonscalar, nonreal and nonfinite host values remain outside RawConfig. -/
def interleaveAllowed (c : RawConfig) : Bool :=
  if c.interleaved then decide (2 ≤ c.outputs ∧ c.outputs % 2 = 0) else true

def Legal (c : RawConfig) : Prop := interleaveAllowed c = true ∧ 0 < c.bits

/-- Resolved cache identity. Arguments are opaque class-and-value tokens for the
    remaining evaluated name/value pairs; their host interpretation is external.
    The defaults and every represented mask field participate in equality. -/
structure CacheKey where
  defaults : RawConfig
  parameters : RawConfig
  drawingVersion : Nat
  gatewayPrefix : String
  arguments : List (String × String)
  deriving DecidableEq

def drawingKey (c : RawConfig) (gatewayName : String)
    (arguments : List (String × String)) : CacheKey :=
  ⟨initializerDefaults, c, 1, gatewayName, arguments⟩

/-- Prefix is the result of clear_name(blk), not the unsanitized block path.
    eligible summarizes the shared cache helpers' library/persistence/record-shape prerequisites. -/
structure CacheContext where
  gatewayPrefix : String
  arguments : List (String × String)
  saved : Option CacheKey
  eligible : Bool
  deriving DecidableEq

def exactCacheHit (saved : Option CacheKey) (current : CacheKey)
    (eligible : Bool) : Bool := eligible && decide (saved = some current)

inductive InitializationDecision where
  | invalidInterleaving | invalidBitWidth | retainCachedGraph | rebuild | maskTypeMismatch
  deriving DecidableEq

/-- The repaired initializer validates before lookup, checks the exact prefixed
    key, then checks the mask type before invalidating/drawing on a miss. -/
def initializationDecision (c : RawConfig) (ctx : CacheContext)
    (maskTypeMatches : Bool) : InitializationDecision :=
  if interleaveAllowed c then
    if 0 < c.bits then
      if exactCacheHit ctx.saved (drawingKey c ctx.gatewayPrefix ctx.arguments) ctx.eligible then
        .retainCachedGraph
      else if maskTypeMatches then .rebuild else .maskTypeMismatch
    else .invalidBitWidth
  else .invalidInterleaving

theorem interleave_allowed_iff (c : RawConfig) :
    interleaveAllowed c = true ↔
      c.interleaved = false ∨ (2 ≤ c.outputs ∧ c.outputs % 2 = 0) := by
  cases h : c.interleaved <;> simp [interleaveAllowed, h]

theorem exact_cache_hit_iff (saved : Option CacheKey) (current : CacheKey)
    (eligible : Bool) :
    exactCacheHit saved current eligible = true ↔ eligible = true ∧ saved = some current := by
  simp [exactCacheHit]

/-- Restatement of the baseline cache witness: a matching exact cache is used
    only after successful guards; its key now includes the gateway gatewayName. -/
theorem cache_hit_priority (c : RawConfig) (ctx : CacheContext) (maskTypeMatches : Bool)
    (legal : Legal c)
    (hit : exactCacheHit ctx.saved (drawingKey c ctx.gatewayPrefix ctx.arguments) ctx.eligible = true) :
    initializationDecision c ctx maskTypeMatches = .retainCachedGraph := by
  simp [initializationDecision, legal.1, legal.2, hit]

theorem cache_miss_checks_mask (c : RawConfig) (ctx : CacheContext)
    (maskTypeMatches : Bool) (legal : Legal c)
    (miss : exactCacheHit ctx.saved (drawingKey c ctx.gatewayPrefix ctx.arguments) ctx.eligible = false) :
    initializationDecision c ctx maskTypeMatches =
      (if maskTypeMatches then .rebuild else .maskTypeMismatch) := by
  simp [initializationDecision, legal.1, legal.2, miss]

theorem invalid_interleave_precedes_cache (c : RawConfig) (ctx : CacheContext)
    (maskTypeMatches : Bool) (h : interleaveAllowed c = false) :
    initializationDecision c ctx maskTypeMatches = .invalidInterleaving := by
  simp [initializationDecision, h]

theorem invalid_width_precedes_cache (c : RawConfig) (ctx : CacheContext)
    (maskTypeMatches : Bool) (hi : interleaveAllowed c = true) (hb : c.bits ≤ 0) :
    initializationDecision c ctx maskTypeMatches = .invalidBitWidth := by
  simp [initializationDecision, hi, show ¬ 0 < c.bits from by omega]

theorem cached_iff_legal_exact (c : RawConfig) (ctx : CacheContext) (maskTypeMatches : Bool) :
    initializationDecision c ctx maskTypeMatches = .retainCachedGraph ↔
      Legal c ∧ ctx.eligible = true ∧
      ctx.saved = some (drawingKey c ctx.gatewayPrefix ctx.arguments) := by
  cases hi : interleaveAllowed c <;>
    by_cases hb : 0 < c.bits <;>
    cases he : exactCacheHit ctx.saved (drawingKey c ctx.gatewayPrefix ctx.arguments) ctx.eligible <;>
    cases hm : maskTypeMatches <;>
    simp [initializationDecision, Legal, hi, hb, he, hm, ← exact_cache_hit_iff]

/-- A renamed block can reuse the graph only if its sanitized gatewayName is unchanged. -/
theorem cache_prefix_change_misses (c : RawConfig) (oldPrefix gatewayName : String)
    (args : List (String × String)) (eligible : Bool) (hne : oldPrefix ≠ gatewayName) :
    exactCacheHit (some (drawingKey c oldPrefix args)) (drawingKey c gatewayName args) eligible = false := by
  have hk : drawingKey c oldPrefix args ≠ drawingKey c gatewayName args := by
    intro h
    exact hne (congrArg CacheKey.gatewayPrefix h)
  simp [exactCacheHit, hk]

theorem cache_prefix_change_rebuild (c : RawConfig) (oldPrefix gatewayName : String)
    (args : List (String × String)) (eligible : Bool) (legal : Legal c) (hne : oldPrefix ≠ gatewayName) :
    initializationDecision c ⟨gatewayName, args, some (drawingKey c oldPrefix args), eligible⟩ true = .rebuild := by
  apply cache_miss_checks_mask c _ true legal
  exact cache_prefix_change_misses c oldPrefix gatewayName args eligible hne

theorem initialization_contract (c : RawConfig) (ctx : CacheContext) (maskTypeMatches : Bool) :
    (interleaveAllowed c = false →
      initializationDecision c ctx maskTypeMatches = .invalidInterleaving) ∧
    (interleaveAllowed c = true → c.bits ≤ 0 →
      initializationDecision c ctx maskTypeMatches = .invalidBitWidth) ∧
    (Legal c →
      initializationDecision c ctx maskTypeMatches =
        if exactCacheHit ctx.saved (drawingKey c ctx.gatewayPrefix ctx.arguments) ctx.eligible
        then .retainCachedGraph else if maskTypeMatches then .rebuild else .maskTypeMismatch) := by
  refine ⟨invalid_interleave_precedes_cache c ctx maskTypeMatches,
    invalid_width_precedes_cache c ctx maskTypeMatches, ?_⟩
  intro legal
  simp [initializationDecision, legal.1, legal.2]

/-- Invalidation happens before any graph mutation. Failed drawing has no valid key. -/
def invalidateCache (ctx : CacheContext) : CacheContext :=
  { ctx with saved := none, eligible := false }

/-- save_state is reached only after adc_common and clean_blocks return normally.
    cacheable is independent of the previous hit: it requires a non-library save,
    persistence, and a valid exact parameter record (including unique field names
    and the helper's typed-value checks). Library saves retain no valid drawing key. -/
def saveCache (c : RawConfig) (ctx : CacheContext) (cacheable : Bool) : CacheContext :=
  { ctx with
    saved := if cacheable then some (drawingKey c ctx.gatewayPrefix ctx.arguments) else none
    eligible := cacheable }

theorem failed_draw_not_cached (c : RawConfig) (ctx : CacheContext) :
    exactCacheHit (invalidateCache ctx).saved
      (drawingKey c ctx.gatewayPrefix ctx.arguments) (invalidateCache ctx).eligible = false := by
  simp [invalidateCache, exactCacheHit]

theorem successful_draw_exact_cache (c : RawConfig) (ctx : CacheContext)
    (cacheable : Bool) (eligibleSave : cacheable = true) :
    exactCacheHit (saveCache c ctx cacheable).saved
      (drawingKey c ctx.gatewayPrefix ctx.arguments) (saveCache c ctx cacheable).eligible = true := by
  simp [saveCache, exactCacheHit, eligibleSave]

theorem mask_mismatch_witness :
    initializationDecision maskDefaults ⟨"adc", [], none, false⟩ false = .maskTypeMismatch ∧
    initializationDecision maskDefaults
      ⟨"adc", [], some (drawingKey maskDefaults "adc" []), true⟩ false = .retainCachedGraph := by
  decide

/-- Fixed by generic_adc_init, not exposed as a public mask parameter. -/
def overRangePerInput : Nat := 1

def cachedGatewayQuantization : String := "Round  (unbiased: +/- Inf)"
def cachedGatewayOverflow : String := "Saturate"
def cachedGatewayPeriod : Nat := 1

/-- Unset by adc_common; the stored instance is not a universal default. -/
def initializerSetsGatewayQuantization : Bool := false
def initializerSetsGatewayOverflow : Bool := false
def initializerSetsGatewayPeriod : Bool := false
def initializerSetsDelayInitialCondition : Bool := false

theorem unset_vendor_choices :
    initializerSetsGatewayQuantization = false ∧
    initializerSetsGatewayOverflow = false ∧
    initializerSetsGatewayPeriod = false ∧
    initializerSetsDelayInitialCondition = false := by
  decide

/-- One data lane, with the common preprocessing nodes included. -/
inductive DataNode where
  | input | gain | bias | downsample | delay | gateway
  | signSlice | inverter | valueSlice | concat | reinterpret | output
  deriving DecidableEq

structure DataEdge where
  source : DataNode
  destination : DataNode
  destinationPort : Nat
  deriving DecidableEq

/-- Source output port is always one; concat has distinct high/low inputs. -/
def dataWiring : List DataEdge :=
  [⟨.input, .gain, 1⟩, ⟨.gain, .bias, 1⟩,
   ⟨.bias, .downsample, 1⟩, ⟨.downsample, .delay, 1⟩,
   ⟨.delay, .gateway, 1⟩, ⟨.gateway, .signSlice, 1⟩,
   ⟨.signSlice, .inverter, 1⟩, ⟨.gateway, .valueSlice, 1⟩,
   ⟨.inverter, .concat, 1⟩, ⟨.valueSlice, .concat, 2⟩,
   ⟨.concat, .reinterpret, 1⟩, ⟨.reinterpret, .output, 1⟩]

def dataNodeRank : DataNode → Nat
  | .input => 0
  | .gain => 1
  | .bias => 2
  | .downsample => 3
  | .delay => 4
  | .gateway => 5
  | .signSlice => 6
  | .inverter => 7
  | .valueSlice => 6
  | .concat => 8
  | .reinterpret => 9
  | .output => 10

theorem data_wiring_is_forward :
    ∀ edge ∈ dataWiring,
      dataNodeRank edge.source < dataNodeRank edge.destination := by
  decide

theorem concat_high_and_low :
    (⟨.inverter, .concat, 1⟩ : DataEdge) ∈ dataWiring ∧
    (⟨.valueSlice, .concat, 2⟩ : DataEdge) ∈ dataWiring := by
  decide

/-- Integer Delay length requested by the initializer: 2 on Downsample phase zero, 1 otherwise.
    The vendor Downsample latency this may compensate for is an unmodeled source boundary. -/
def laneDelay (lane : Nat) : Nat := if lane = 0 then 2 else 1

theorem lane_delay_partition (lane : Nat) :
    (lane = 0 ∧ laneDelay lane = 2) ∨
    (0 < lane ∧ laneDelay lane = 1) := by
  by_cases h : lane = 0
  · exact Or.inl ⟨h, by simp [laneDelay, h]⟩
  · exact Or.inr ⟨by omega, by simp [laneDelay, h]⟩

theorem fixed_over_range_aggregation : overRangePerInput = 1 := rfl

end Source
end Casper.Blocks.GenericAdc
