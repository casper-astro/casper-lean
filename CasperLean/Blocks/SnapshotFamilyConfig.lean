import Std

/-!
# Pinned snapshot initializer: resolved configuration and generated interface

This module records `casper_library/snapshot_init.m` and the `snapshot` mask in
`casper_library/casper_library_scopes.slx` at
`399af2dbf3766648359443b6389f79f72bb1368b`.  Integer inputs remain integers.
`dimensionIssue` describes the domain of the executable finite-width model;
it does not assert that MATLAB rejects a raw input. The public initializer
rejects DRAM before cache lookup or construction. The internal controller and
the independently callable DRAM geometry helper are modeled separately.

Port indices below are literal `reuse_block(..., 'Port', ...)` requests, in
source creation order.  Simulink's possible insertion/renumbering of existing
ports is an external correspondence boundary, not a fabricated source error.
-/

namespace Casper.Blocks.SnapshotFamily

/-- Resolved scalar arguments; evaluation of MATLAB expressions precedes this model. -/
structure RawConfig where
  storage : String := "bram"
  nsamples : Int := 10
  dataWidth : Int := 32
  dramDimm : Int := 1
  dramClock : Int := 200
  offset : Bool := true
  circap : Bool := true
  value : Bool := false
  extArm : Bool := false
  extCirc : Bool := false
  provideOutputs : Bool := false
  useDsp48 : Bool := true
  deriving DecidableEq, Repr

/-- Fallback defaults from snapshot_init.m:70–73. -/
def initializerDefaults : RawConfig := {}

/-- Stored library-mask values. The public mask overrides provideOutputs at invocation. -/
def libraryMaskDefaults : RawConfig :=
  { nsamples := 12, dramDimm := 2, dramClock := 250,
    value := true, provideOutputs := true }

/-- The public snapshot mask passes the literal string 'off' for provide_outputs. -/
def initializePublicMask (c : RawConfig) : RawConfig :=
  { c with provideOutputs := false }

/-- Exactly the strcmp(storage,'dram') branch; every other string follows the source else. -/
def isDram (c : RawConfig) : Bool := c.storage == "dram"

def effectiveCircular (c : RawConfig) : Bool := c.circap || c.extCirc

def effectiveSamples (c : RawConfig) : Int :=
  if isDram c then c.nsamples - 1 else c.nsamples

def effectiveWidth (c : RawConfig) : Int :=
  if isDram c then 128 else c.dataWidth

/-- The five resolved widths exposed by the library mask. -/
def knownDataWidth (w : Int) : Bool :=
  w == 8 || w == 16 || w == 32 || w == 64 || w == 128

/-- log2(width/8) on the five represented widths; unknown widths are diagnosed first. -/
def widthByteBits (w : Int) : Int :=
  if w == 8 then 0 else
  if w == 16 then 1 else
  if w == 32 then 2 else
  if w == 64 then 3 else
  if w == 128 then 4 else 0

structure Dimensions where
  dram : Bool
  circular : Bool
  nsamples : Int
  dataWidth : Int
  wordBytes : Int
  byteBits : Int
  wordSize : Int
  burstSize : Int
  counterBits : Int
  statusHighBits : Int
  addressBits : Int
  deriving DecidableEq, Repr

/-- Direct resolved dimensions; wordBytes/byteBits outside knownDataWidth are diagnostic only. -/
def dimensions (c : RawConfig) : Dimensions where
  dram := isDram c
  circular := effectiveCircular c
  nsamples := effectiveSamples c
  dataWidth := effectiveWidth c
  wordBytes := effectiveWidth c / 8
  byteBits := widthByteBits (effectiveWidth c)
  wordSize := if isDram c then 144 else effectiveWidth c
  burstSize := if isDram c then 1 else 0
  counterBits := if effectiveCircular c then 32
    else effectiveSamples c + widthByteBits (effectiveWidth c) + 1
  statusHighBits := 31 - effectiveSamples c - widthByteBits (effectiveWidth c)
  addressBits := effectiveSamples c - (if isDram c then 1 else 0)

/-- Shared-BRAM calc_add low slice: max(1,log2(32/width)) on supported widths. -/
def bramLowAddressBits (w : Int) : Int := if w == 8 then 2 else 1

/-- Positive width of the shared-BRAM msw slice; no such child exists in DRAM mode. -/
def memoryAddressShape (c : RawConfig) : Prop :=
  isDram c = true ∨ 0 < (dimensions c).nsamples - bramLowAddressBits (effectiveWidth c)

instance memoryAddressShapeDecidable (c : RawConfig) : Decidable (memoryAddressShape c) := inferInstanceAs
  (Decidable (isDram c = true ∨
    0 < (dimensions c).nsamples - bramLowAddressBits (effectiveWidth c)))

inductive DimensionIssue where
  /-- The raw resolved width is retained, but its vendor type arithmetic is not modeled. -/
  | outsideWidthDomain
  | nonpositiveAddressWidth
  | nonpositiveStatusWidth
  | nonpositiveCounterWidth
  | nonpositiveMemoryAddressWidth
  deriving DecidableEq, Repr

/-- A model-domain diagnostic, not an initializer exception or validation-order claim. -/
def dimensionIssue (c : RawConfig) : Option DimensionIssue :=
  if !(knownDataWidth (effectiveWidth c)) then some .outsideWidthDomain
  else if (dimensions c).addressBits ≤ 0 then some .nonpositiveAddressWidth
  else if (dimensions c).statusHighBits ≤ 0 then some .nonpositiveStatusWidth
  else if (dimensions c).counterBits ≤ 0 then some .nonpositiveCounterWidth
  else if ¬ memoryAddressShape c then some .nonpositiveMemoryAddressWidth
  else none

structure PortRequest where
  name : String
  index : Nat
  deriving DecidableEq, Repr

def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- Optional stop, extra value, external arm and external circ use a single counter. -/
def inputRequests (c : RawConfig) : List PortRequest :=
  [{name := "din", index := 1}, {name := "we", index := 2}, {name := "trig", index := 3}] ++
  (if effectiveCircular c then [{name := "stop", index := 4}] else []) ++
  (if c.value then [{name := "vin", index := 4 + boolNat (effectiveCircular c)}] else []) ++
  (if c.extArm then [{name := "arm", index := 4 + boolNat (effectiveCircular c) + boolNat c.value}] else []) ++
  (if c.extCirc then [{name := "circ", index := 4 + boolNat (effectiveCircular c) + boolNat c.value + boolNat c.extArm}] else [])

/-- Literal source output requests, without assuming vendor insertion/renumbering behavior. -/
def outputRequests (c : RawConfig) : List PortRequest :=
  [{name := "arm_out", index := 1}] ++
  (if isDram c then [{name := "ready", index := 2}] else []) ++
  (if c.provideOutputs then
    [{name := "out_data", index := 2 + boolNat (isDram c)},
     {name := "out_we", index := 3 + boolNat (isDram c)},
     {name := "out_done", index := 4 + boolNat (isDram c)}] else [])

structure Plan where
  raw : RawConfig
  dimensions : Dimensions
  inputs : List PortRequest
  outputs : List PortRequest
  hasOffset : Bool
  hasValue : Bool
  hasExternalArm : Bool
  hasExternalCirc : Bool
  hasOutputs : Bool
  useDsp48 : Bool
  /-- Fixed clocks after basic_ctrl/dram_munge and before add_gen. -/
  delayToAddGen : Nat
  /-- Fixed data-path clocks after basic_ctrl/dram_munge through storage inputs. -/
  delayToStorage : Nat
  /-- Compatibility field: the repaired initializer has no advisory DRAM dialog. -/
  dramOversizeDialog : Bool
  deriving DecidableEq, Repr

def plan (c : RawConfig) : Plan where
  raw := c
  dimensions := dimensions c
  inputs := inputRequests c
  outputs := outputRequests c
  hasOffset := c.offset
  hasValue := c.value
  hasExternalArm := c.extArm
  hasExternalCirc := c.extCirc
  hasOutputs := c.provideOutputs
  useDsp48 := c.useDsp48
  delayToAddGen := 5 * boolNat c.offset + 2 * boolNat (effectiveCircular c)
  delayToStorage := 2 + 5 * boolNat c.offset + 2 * boolNat (effectiveCircular c)
  dramOversizeDialog := false

/-- Independent arithmetic/interface contract for the generated planner. -/
structure PlanContract (c : RawConfig) (p : Plan) : Prop where
  raw_preserved : p.raw = c
  input_ports : p.inputs =
    [{name := "din", index := 1}, {name := "we", index := 2}, {name := "trig", index := 3}] ++
    (if c.circap || c.extCirc then [{name := "stop", index := 4}] else []) ++
    (if c.value then [{name := "vin", index := 4 + boolNat (c.circap || c.extCirc)}] else []) ++
    (if c.extArm then [{name := "arm", index := 4 + boolNat (c.circap || c.extCirc) + boolNat c.value}] else []) ++
    (if c.extCirc then [{name := "circ", index := 4 + boolNat (c.circap || c.extCirc) + boolNat c.value + boolNat c.extArm}] else [])
  output_ports : p.outputs = [{name := "arm_out", index := 1}] ++
    (if c.storage == "dram" then [{name := "ready", index := 2}] else []) ++
    (if c.provideOutputs then
      [{name := "out_data", index := 2 + boolNat (c.storage == "dram")},
       {name := "out_we", index := 3 + boolNat (c.storage == "dram")},
       {name := "out_done", index := 4 + boolNat (c.storage == "dram")}] else [])
  dram_branch : p.dimensions.dram = (c.storage == "dram")
  circular_branch : p.dimensions.circular = (c.circap || c.extCirc)
  samples : p.dimensions.nsamples = if c.storage == "dram" then c.nsamples - 1 else c.nsamples
  width : p.dimensions.dataWidth = if c.storage == "dram" then 128 else c.dataWidth
  bytes : p.dimensions.wordBytes = p.dimensions.dataWidth / 8
  bits : p.dimensions.byteBits = widthByteBits p.dimensions.dataWidth
  storage_word : p.dimensions.wordSize = if c.storage == "dram" then 144 else c.dataWidth
  burst : p.dimensions.burstSize = if c.storage == "dram" then 1 else 0
  counter : p.dimensions.counterBits = if c.circap || c.extCirc then 32
    else p.dimensions.nsamples + p.dimensions.byteBits + 1
  high_status : p.dimensions.statusHighBits = 31 - p.dimensions.nsamples - p.dimensions.byteBits
  address : p.dimensions.addressBits = p.dimensions.nsamples - p.dimensions.burstSize
  offset_stage : p.hasOffset = c.offset
  value_stage : p.hasValue = c.value
  external_arm : p.hasExternalArm = c.extArm
  external_circular : p.hasExternalCirc = c.extCirc
  public_outputs : p.hasOutputs = c.provideOutputs
  implementation_choice : p.useDsp48 = c.useDsp48
  add_pipeline : p.delayToAddGen = (if c.offset then 5 else 0) +
    (if c.circap || c.extCirc then 2 else 0)
  storage_pipeline : p.delayToStorage = 2 + (if c.offset then 5 else 0) +
    (if c.circap || c.extCirc then 2 else 0)
  warning : p.dramOversizeDialog = false

/-- The source-resolved planner meets each independently stated structural clause. -/
theorem plan_contract (c : RawConfig) : PlanContract c (plan c) := by
  cases hd : (c.storage == "dram") <;>
    cases hc : (c.circap || c.extCirc) <;> cases ho : c.offset <;>
    constructor <;>
    simp [plan, dimensions, inputRequests, outputRequests, isDram,
      effectiveCircular, effectiveSamples, effectiveWidth, boolNat, hd, hc, ho] <;> omega

/-- All raw integers survive planning, including unsupported negative/zero cases. -/
theorem plan_retains_raw (c : RawConfig) : (plan c).raw = c := rfl

/-- Unknown storage strings follow the actual initializer's non-DRAM else branch. -/
theorem unknown_storage_else (c : RawConfig) (h : c.storage ≠ "dram") :
    (dimensions c).dram = false ∧ (dimensions c).nsamples = c.nsamples ∧
    (dimensions c).dataWidth = c.dataWidth := by
  simp [dimensions, isDram, effectiveSamples, effectiveWidth, h]

/-- External circular input support forces the circular child stage. -/
theorem external_circular_forces_stage (c : RawConfig) (h : c.extCirc = true) :
    (dimensions c).circular = true := by
  simp [dimensions, effectiveCircular, h]

/-- The public mask's fixed argument differs from its hidden stored checkbox value. -/
theorem public_mask_outputs_disabled (c : RawConfig) :
    (plan (initializePublicMask c)).hasOutputs = false := rfl

/-- Source-fixed pipeline contributions; the DRAM aggregation is accounted for separately. -/
theorem pipeline_partition (c : RawConfig) :
    (plan c).delayToStorage = (plan c).delayToAddGen + 2 := by
  simp [plan]
  omega

/-- A complete domain witness is sufficient: no hidden dimensional hypothesis is required. -/
theorem dimensionIssue_none (c : RawConfig)
    (hw : knownDataWidth (effectiveWidth c) = true)
    (ha : 0 < (dimensions c).addressBits)
    (hs : 0 < (dimensions c).statusHighBits)
    (hc : 0 < (dimensions c).counterBits)
    (hm : memoryAddressShape c) : dimensionIssue c = none := by
  have hna : ¬ (dimensions c).addressBits ≤ 0 := by omega
  have hns : ¬ (dimensions c).statusHighBits ≤ 0 := by omega
  have hnc : ¬ (dimensions c).counterBits ≤ 0 := by omega
  simp [dimensionIssue, hw, hna, hns, hnc, hm]

/-- Every successful diagnosis has positive represented generated widths. -/
theorem dimensionIssue_none_widths (c : RawConfig) (h : dimensionIssue c = none) :
    knownDataWidth (effectiveWidth c) = true ∧ 0 < (dimensions c).addressBits ∧
      0 < (dimensions c).statusHighBits ∧ 0 < (dimensions c).counterBits ∧
      memoryAddressShape c := by
  unfold dimensionIssue at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all

/-- Width-table arithmetic has no hidden sign assumption. -/
theorem widthByteBits_bounds (w : Int) : 0 ≤ widthByteBits w ∧ widthByteBits w ≤ 4 := by
  unfold widthByteBits
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

theorem bramLowAddressBits_positive (w : Int) : 0 < bramLowAddressBits w := by
  unfold bramLowAddressBits
  split <;> omega

/-- Parameterized legal BRAM shapes, including every supported width and all flags. -/
theorem bram_parameterized_dimension_witness (n w : Int)
    (hw : knownDataWidth w = true) (hn : bramLowAddressBits w < n)
    (hs : n + widthByteBits w ≤ 30) (o cc v a ec po dsp : Bool) :
    dimensionIssue { nsamples := n, dataWidth := w, offset := o, circap := cc, value := v, extArm := a, extCirc := ec, provideOutputs := po, useDsp48 := dsp } = none := by
  have hb := widthByteBits_bounds w
  have hl := bramLowAddressBits_positive w
  apply dimensionIssue_none
  · simpa [effectiveWidth, isDram] using hw
  · simp [dimensions, effectiveSamples, isDram]
    omega
  · simp [dimensions, effectiveSamples, effectiveWidth, isDram]
    omega
  · cases hcc : (cc || ec) <;>
      simp [dimensions, effectiveCircular, effectiveSamples, effectiveWidth, isDram, hcc] <;>
      omega
  · simp [memoryAddressShape, dimensions, effectiveSamples, effectiveWidth, isDram]
    omega

/-- All DRAM model-domain exponents, arbitrary raw ignored width, and all Boolean flags. -/
theorem dram_parameterized_dimension_witness (n w dimm clock : Int)
    (hn : 3 ≤ n) (hs : n ≤ 27) (o cc v a ec po dsp : Bool) :
    dimensionIssue { storage := "dram", nsamples := n, dataWidth := w, dramDimm := dimm, dramClock := clock, offset := o, circap := cc, value := v, extArm := a, extCirc := ec, provideOutputs := po, useDsp48 := dsp } = none := by
  apply dimensionIssue_none
  · rfl
  · simp [dimensions, effectiveSamples, isDram]
    omega
  · simp [dimensions, effectiveSamples, effectiveWidth, isDram, widthByteBits]
    omega
  · cases hcc : (cc || ec) <;>
      simp [dimensions, effectiveCircular, effectiveSamples, effectiveWidth, isDram,
        widthByteBits, hcc] <;> omega
  · simp [memoryAddressShape, isDram]

/-- BRAM witnesses for every Boolean configuration class. -/
theorem bram_mode_witness (o cc v a ec po dsp : Bool) :
    dimensionIssue { nsamples := 2, offset := o, circap := cc, value := v, extArm := a, extCirc := ec, provideOutputs := po, useDsp48 := dsp } = none := by
  cases cc <;> cases ec <;> rfl

/-- DRAM witnesses include all Boolean classes and its smallest positive address slice. -/
theorem dram_mode_witness (o cc v a ec po dsp : Bool) :
    dimensionIssue { storage := "dram", nsamples := 3, offset := o, circap := cc, value := v, extArm := a, extCirc := ec, provideOutputs := po, useDsp48 := dsp } = none := by
  cases cc <;> cases ec <;> rfl

/-- The source diagnostics retain zero and negative dimensions rather than Nat-clamping. -/
theorem bram_zero_boundary :
    dimensionIssue { nsamples := 0 } = some .nonpositiveAddressWidth := by decide

theorem bram_negative_boundary :
    (dimensions { nsamples := -1 }).nsamples = -1 ∧
    dimensionIssue { nsamples := -1 } = some .nonpositiveAddressWidth := by decide

theorem dram_two_boundary :
    dimensionIssue { storage := "dram", nsamples := 2 } =
      some .nonpositiveAddressWidth := by decide

inductive DramGeometryIssue where
  | sampleExponent
  | sampleWidth
  deriving DecidableEq, Repr

/-- Resolved integer part of snapshot_dram_check: 64-bit samples, exponent 3..27.
Non-scalar, non-real and non-finite MATLAB values are outside RawConfig's domain. -/
def checkDramGeometry (nsamples dataWidth : Int) : Except DramGeometryIssue (Int × Int) :=
  if nsamples < 3 ∨ 27 < nsamples then .error .sampleExponent
  else if dataWidth ≠ 64 then .error .sampleWidth
  else .ok (64, nsamples)

/-- All and only legal resolved geometries pass the fixed helper. -/
theorem dram_geometry_contract (n w : Int) :
    checkDramGeometry n w = .ok (64, n) ↔ 3 ≤ n ∧ n ≤ 27 ∧ w = 64 := by
  by_cases hn : n < 3 ∨ 27 < n
  · simp [checkDramGeometry, hn]
    omega
  · have hb : 3 ≤ n ∧ n ≤ 27 := by omega
    by_cases hw : w = 64 <;>
      simp [checkDramGeometry, hn, hw, hb.1, hb.2]

/-- The geometry helper aborts an oversized capture instead of showing a dialog. -/
theorem dram_oversize_rejected (n w : Int) (h : 27 < n) :
    checkDramGeometry n w = .error .sampleExponent := by
  simp [checkDramGeometry, h]

theorem no_advisory_dram_dialog (c : RawConfig) :
    (plan c).dramOversizeDialog = false := rfl

theorem library_and_initializer_defaults_differ :
    initializerDefaults.nsamples = 10 ∧ libraryMaskDefaults.nsamples = 12 ∧
    initializerDefaults.value = false ∧ libraryMaskDefaults.value = true ∧
    initializerDefaults.dramDimm = 1 ∧ libraryMaskDefaults.dramDimm = 2 ∧
    initializerDefaults.dramClock = 200 ∧ libraryMaskDefaults.dramClock = 250 := by decide

/-- The fixed source allocates distinct input indices for every flag combination. -/
theorem input_requests_unique (c : RawConfig) :
    ((inputRequests c).map PortRequest.index).Nodup := by
  cases hc : effectiveCircular c <;> cases hv : c.value <;>
    cases ha : c.extArm <;> cases he : c.extCirc <;>
    simp [inputRequests, boolNat, hc, hv, ha, he]

theorem extra_value_precedes_external_arm :
    inputRequests { circap := false, extArm := true, value := true } =
      [{name := "din", index := 1}, {name := "we", index := 2},
       {name := "trig", index := 3}, {name := "vin", index := 4},
       {name := "arm", index := 5}] := by decide

/-- The output counter reserves arm_out and (in the latent branch) ready. -/
theorem output_requests_unique (c : RawConfig) :
    ((outputRequests c).map PortRequest.index).Nodup := by
  cases hd : isDram c <;> cases hp : c.provideOutputs <;>
    simp [outputRequests, boolNat, hd, hp]

theorem dram_ready_follows_arm :
    outputRequests { storage := "dram" } =
      [{name := "arm_out", index := 1}, {name := "ready", index := 2}] := by decide

/-- Root block names extracted from pinned xps_library.slx/system_root.xml. -/
def pinnedXpsRootNames : List String :=
  ["ADCs", "DACs", "IO", "Memory", "Platforms", "Utilities"]

/-- The source guard rejects DRAM before any storage child is requested. -/
def requestedMemoryChild (c : RawConfig) : Option String :=
  if isDram c then none else some "xps_library/Memory/shared_bram"

inductive ChildResolution where
  | sharedBramPresent
  | dramRejected
  deriving DecidableEq, Repr

/-- A source-construction diagnosis, separate from internal command-emission semantics. -/
def childResolution (c : RawConfig) : ChildResolution :=
  if isDram c then .dramRejected else .sharedBramPresent

/-- The fixed source never requests the absent child, for every DRAM configuration. -/
theorem dram_guard_no_child (c : RawConfig) (h : c.storage = "dram") :
    requestedMemoryChild c = none ∧ childResolution c = .dramRejected := by
  simp [requestedMemoryChild, childResolution, isDram, h]

/-- Library no-op precedes validation; the DRAM error precedes cache lookup and redraw. -/
inductive InitializationDisposition where
  | libraryNoop
  | dramUnsupported
  | unchangedNoop
  | redraw
  deriving DecidableEq, Repr

def initializationDisposition (c : RawConfig) (inLibrary sameState hasOutputPorts : Bool) :
    InitializationDisposition :=
  if inLibrary then .libraryNoop
  else if isDram c then .dramUnsupported
  else if sameState && hasOutputPorts then .unchangedNoop
  else .redraw

theorem library_return_priority (c : RawConfig) (s p : Bool) :
    initializationDisposition c true s p = .libraryNoop := rfl

theorem missing_arm_output_forces_redraw (c : RawConfig) (h : isDram c = false) (s : Bool) :
    initializationDisposition c false s false = .redraw := by
  simp [initializationDisposition, h]

theorem dram_rejection_precedes_cache (c : RawConfig) (h : isDram c = true) (s p : Bool) :
    initializationDisposition c false s p = .dramUnsupported := by
  simp [initializationDisposition, h]

theorem redraw_requires_non_dram (c : RawConfig) (l s p : Bool)
    (h : initializationDisposition c l s p = .redraw) : isDram c = false := by
  unfold initializationDisposition at h
  split at h <;> simp_all
  split at h <;> simp_all

/-- A raw latent plan is executable only after the public source guard succeeds. -/
def publicPlan (c : RawConfig) : Option Plan :=
  if isDram c then none else some (plan c)

theorem public_dram_rejected (c : RawConfig) (h : isDram c = true) :
    publicPlan c = none := by simp [publicPlan, h]

theorem public_bram_plan (c : RawConfig) (h : isDram c = false) :
    publicPlan c = some (plan c) ∧ PlanContract c (plan c) :=
  ⟨by simp [publicPlan, h], plan_contract c⟩

end Casper.Blocks.SnapshotFamily
