import Std
import Init.Data.Rat.Lemmas

/-!
Resolved Jasper yellow-block planner for `xps_library/IO/vla_dts`.

This file models the guarded Python planner and its supported mux setting.
The post-admission helper functions remain separately usable components. It does not identify the generated receiver with the Simulink constant
source. Raw Python object types, string-to-float conversion, Tcl rendering and
vendor IP execution remain external. `Frequency` records both the supplied text
and the already resolved numeric value; no parsing correctness is assumed here.
-/
namespace Casper.Blocks.VlaDts.Backend

inductive PortChoice where
  | qsfpABC | firefly0 | firefly1
  deriving DecidableEq

def portName : PortChoice → String
  | .qsfpABC => "qsfp_a_b_c"
  | .firefly0 => "firefly0"
  | .firefly1 => "firefly1"

structure Parameters where
  port : PortChoice
  isMaster : Bool
  muxFactorBits : Int
  fullname : String
  gatewaySourcePath : String
  uniqueName : String
  instanceNumber : Nat
  isFirst : Bool
  usePR : Option Bool

structure PhysicalClock where
  pinName : String
  pinIndex : Int
  deriving DecidableEq

structure Frequency where
  text : String
  value : Rat
  deriving DecidableEq

structure PinConfig where
  physClocks : Option (List PhysicalClock)
  channels : Option (List String)
  clockMap : Option (List String)

structure DtsConfig where
  ports : Option (PortChoice → Option PinConfig)
  referenceFrequency : Option Frequency
  lineRate : Option String
  qpllNumerator : Option String

inductive Error where
  | unsupportedInstance | unsupportedMux | unsupportedPlatform
  | missingDts | missingPorts | missingPort | missingPhysClocks
  | shortPhysClocks | missingReferenceFrequency | missingChannels
  | missingLineRate | missingQpllNumerator | missingClockMap | shortClockMap
  deriving DecidableEq

/-- Python's forward `if c not in unique_clocks: append(c)` loop. -/
def collectClocks (acc : List PhysicalClock) : List PhysicalClock → List PhysicalClock
  | [] => acc
  | c :: cs => collectClocks (if c ∈ acc then acc else acc ++ [c]) cs

/-- Python's first matching list index, with an unused sentinel for absence. -/
def clockIndex (c : PhysicalClock) : List PhysicalClock → Nat
  | [] => 0
  | a :: as => if c = a then 0 else clockIndex c as + 1

structure ClockPlan where
  unique : List PhysicalClock
  indices : List Nat
  deriving DecidableEq

def planClocks (cs : List PhysicalClock) : ClockPlan :=
  let distinct := collectClocks [] cs
  ⟨distinct, cs.map (fun c => clockIndex c distinct)⟩

/-- Independent characterization of stable deduplication. Each source prefix
has the same members as some output prefix. Together with no duplicates and
complete membership, this forbids sorting, dropped clocks and late duplicates
changing the order. The index equation identifies physical clocks, not just
payloads or counts. This predicate does not call `collectClocks` or `planClocks`.
-/
def ClockContract (input : List PhysicalClock) (result : ClockPlan) : Prop :=
  result.unique.Nodup ∧
  (∀ c, c ∈ result.unique ↔ c ∈ input) ∧
  (∀ before after, input = before ++ after →
    ∃ front back, result.unique = front ++ back ∧
      ∀ c, c ∈ front ↔ c ∈ before) ∧
  result.indices.map (fun i => result.unique[i]?) = input.map some

theorem collectClocks_members (acc cs : List PhysicalClock) (c : PhysicalClock) :
    c ∈ collectClocks acc cs ↔ c ∈ acc ∨ c ∈ cs := by
  induction cs generalizing acc with
  | nil => simp [collectClocks]
  | cons a cs ih =>
    by_cases h : a ∈ acc
    · simp only [collectClocks, h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro hc; rcases hc with ha | hs
        · exact Or.inl ha
        · exact Or.inr (Or.inr hs)
      · intro hc; rcases hc with ha | ha | hs
        · exact Or.inl ha
        · subst c; exact Or.inl h
        · exact Or.inr hs
    · simp [collectClocks, h, ih, List.mem_append, or_assoc]

theorem collectClocks_nodup (acc cs : List PhysicalClock) (ha : acc.Nodup) :
    (collectClocks acc cs).Nodup := by
  induction cs generalizing acc with
  | nil => simpa [collectClocks] using ha
  | cons c cs ih =>
    simp only [collectClocks]
    split
    · exact ih _ ha
    · apply ih
      apply List.nodup_append.mpr
      refine ⟨ha, by simp, ?_⟩
      intro a ham b hbm
      simp only [List.mem_singleton] at hbm
      subst b
      intro heq
      subst a
      contradiction

theorem collectClocks_append (acc xs ys : List PhysicalClock) :
    collectClocks acc (xs ++ ys) = collectClocks (collectClocks acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, collectClocks]
    exact ih _

theorem collectClocks_prefix (acc cs : List PhysicalClock) :
    ∃ tail, collectClocks acc cs = acc ++ tail := by
  induction cs generalizing acc with
  | nil => exact ⟨[], by simp [collectClocks]⟩
  | cons c cs ih =>
    by_cases h : c ∈ acc
    · simpa only [collectClocks, h, ↓reduceIte] using ih acc
    · obtain ⟨tail, ht⟩ := ih (acc ++ [c])
      refine ⟨c :: tail, ?_⟩
      simpa [collectClocks, h, List.append_assoc] using ht

theorem clockIndex_identifies (c : PhysicalClock) (cs : List PhysicalClock)
    (h : c ∈ cs) : cs[clockIndex c cs]? = some c := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    by_cases ha : c = a
    · subst a; simp [clockIndex]
    · have hc : c ∈ cs := by simpa [List.mem_cons, ha] using h
      simpa [clockIndex, ha] using ih hc

theorem clock_contract (cs : List PhysicalClock) : ClockContract cs (planClocks cs) := by
  refine ⟨collectClocks_nodup [] cs (by simp), ?_, ?_, ?_⟩
  · intro c; simp [planClocks, collectClocks_members]
  · intro before after heq
    obtain ⟨tail, ht⟩ := collectClocks_prefix (collectClocks [] before) after
    refine ⟨collectClocks [] before, tail, ?_, ?_⟩
    · simpa [planClocks, heq, collectClocks_append] using ht
    · intro c; simp [collectClocks_members]
  · change (cs.map (fun c => clockIndex c (collectClocks [] cs))).map
        (fun i => (collectClocks [] cs)[i]?) = cs.map some
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    apply clockIndex_identifies
    exact (collectClocks_members [] cs c).mpr (Or.inr hc)

structure Initialized where
  portbase : String
  requires : List String
  provides : List String
  clocks : ClockPlan
  muxFactorBits : Nat
  deriving DecidableEq

def initializeResolved (p : Parameters) (cs : List PhysicalClock) : Initialized :=
  { portbase := "vla_dts_" ++ portName p.port
    requires := []
    provides := if p.isMaster then ["dts_clk", "dts_clk90", "dts_clk180", "dts_clk270"] else []
    clocks := planClocks cs
    muxFactorBits := 2 }

def initializeData (p : Parameters) (raw : Option DtsConfig) : Except Error Initialized :=
  match raw with
  | none => .error .missingDts
  | some d => match d.ports with
    | none => .error .missingPorts
    | some ports => match ports p.port with
      | none => .error .missingPort
      | some pc => match pc.physClocks with
        | none => .error .missingPhysClocks
        | some cs => .ok (initializeResolved p cs)

def InitializedContract (p : Parameters) (cs : List PhysicalClock) (r : Initialized) : Prop :=
  r.portbase = "vla_dts_" ++ portName p.port ∧ r.requires = [] ∧
  r.provides = (if p.isMaster then ["dts_clk", "dts_clk90", "dts_clk180", "dts_clk270"] else []) ∧
  r.muxFactorBits = 2 ∧ ClockContract cs r.clocks

def DataInitializeSpecification (p : Parameters) (raw : Option DtsConfig)
    (r : Except Error Initialized) : Prop :=
  match raw with
  | none => r = .error .missingDts
  | some d => match d.ports with
    | none => r = .error .missingPorts
    | some ports => match ports p.port with
      | none => r = .error .missingPort
      | some pc => match pc.physClocks with
        | none => r = .error .missingPhysClocks
        | some cs => ∃ out, r = .ok out ∧ InitializedContract p cs out

theorem initialize_resolved_contract (p : Parameters) (cs : List PhysicalClock) :
    InitializedContract p cs (initializeResolved p cs) := by
  exact ⟨rfl, rfl, rfl, rfl, clock_contract cs⟩

theorem initialize_data_contract (p : Parameters) (raw : Option DtsConfig) :
    DataInitializeSpecification p raw (initializeData p raw) := by
  cases raw with
  | none => rfl
  | some d =>
    cases hp : d.ports with
    | none => simp [DataInitializeSpecification, initializeData, hp]
    | some ports =>
      cases hpc : ports p.port with
      | none => simp [DataInitializeSpecification, initializeData, hp, hpc]
      | some pc =>
        cases hc : pc.physClocks with
        | none => simp [DataInitializeSpecification, initializeData, hp, hpc, hc]
        | some cs =>
          simpa [DataInitializeSpecification, initializeData, hp, hpc, hc] using
            initialize_resolved_contract p cs

/-- Missing mux uses getattr's default. finiteFloat is the exact rational
value of an already converted finite Python float, not the original mask text.
Conversion failures and nonfinite values are rejected. Float parsing and the
17-digit MATLAB export are checked source boundaries, not a rounding axiom. -/
inductive ResolvedMux where
  | missing
  | finiteFloat (value : Rat)
  | nonfinite
  | conversionFailure
  deriving DecidableEq

def MuxAccepted : ResolvedMux → Prop
  | .missing => True
  | .finiteFloat value => value = 2
  | .nonfinite => False
  | .conversionFailure => False

instance instDecidableMuxAccepted (mux : ResolvedMux) : Decidable (MuxAccepted mux) := by
  cases mux <;> unfold MuxAccepted <;> infer_instance

def muxSupported (mux : ResolvedMux) : Bool := decide (MuxAccepted mux)

theorem resolved_mux_admission (mux : ResolvedMux) :
    muxSupported mux = true ↔ mux = .missing ∨ mux = .finiteFloat 2 := by
  cases mux <;> simp [muxSupported, MuxAccepted]

theorem integer_float_two_iff (m : Int) : (m : Rat) = 2 ↔ m = 2 := by
  constructor
  · intro h
    have hn := congrArg Rat.num h
    exact hn
  · intro h
    subst m
    rfl

def admitInstance (n : Nat) : Except Error Nat :=
  if n = 0 ∨ n = 1 then .ok n else .error .unsupportedInstance

/-- The resolved raw-input adapter follows the source exception priority:
instance, float-equality mux admission, then the platform configuration tree. -/
def initializeRawBlock (p : Parameters) (mux : ResolvedMux) (raw : Option DtsConfig) :
    Except Error Initialized :=
  match admitInstance p.instanceNumber with
  | .error e => .error e
  | .ok _ => if muxSupported mux then initializeData p raw else .error .unsupportedMux

/-- Integer mask specialization. Other resolved float classes use initializeRawBlock. -/
def initializeBlock (p : Parameters) (raw : Option DtsConfig) : Except Error Initialized :=
  if p.instanceNumber = 0 ∨ p.instanceNumber = 1 then
    if p.muxFactorBits = 2 then initializeData p raw else .error .unsupportedMux
  else .error .unsupportedInstance

theorem integer_initializer_adapter (p : Parameters) (raw : Option DtsConfig) :
    initializeRawBlock p (.finiteFloat (p.muxFactorBits : Rat)) raw = initializeBlock p raw := by
  by_cases hi : p.instanceNumber = 0 ∨ p.instanceNumber = 1 <;>
    simp [initializeRawBlock, initializeBlock, admitInstance, muxSupported, MuxAccepted,
      integer_float_two_iff, hi]

def RawInitializeSpecification (p : Parameters) (mux : ResolvedMux) (raw : Option DtsConfig)
    (result : Except Error Initialized) : Prop :=
  if p.instanceNumber = 0 ∨ p.instanceNumber = 1 then
    if MuxAccepted mux then DataInitializeSpecification p raw result
    else result = .error .unsupportedMux
  else result = .error .unsupportedInstance

def InitializeSpecification (p : Parameters) (raw : Option DtsConfig)
    (result : Except Error Initialized) : Prop :=
  if p.instanceNumber = 0 ∨ p.instanceNumber = 1 then
    if p.muxFactorBits = 2 then DataInitializeSpecification p raw result
    else result = .error .unsupportedMux
  else result = .error .unsupportedInstance

theorem initialize_raw_contract (p : Parameters) (mux : ResolvedMux) (raw : Option DtsConfig) :
    RawInitializeSpecification p mux raw (initializeRawBlock p mux raw) := by
  by_cases hi : p.instanceNumber = 0 ∨ p.instanceNumber = 1
  · by_cases hm : MuxAccepted mux
    · simpa [RawInitializeSpecification, initializeRawBlock, admitInstance,
        muxSupported, hi, hm] using initialize_data_contract p raw
    · simp [RawInitializeSpecification, initializeRawBlock, admitInstance, muxSupported, hi, hm]
  · simp [RawInitializeSpecification, initializeRawBlock, admitInstance, hi]

theorem initialize_contract (p : Parameters) (raw : Option DtsConfig) :
    InitializeSpecification p raw (initializeBlock p raw) := by
  by_cases hi : p.instanceNumber = 0 ∨ p.instanceNumber = 1
  · by_cases hm : p.muxFactorBits = 2
    · simpa [InitializeSpecification, initializeBlock, hi, hm] using initialize_data_contract p raw
    · simp [InitializeSpecification, initializeBlock, hi, hm]
  · simp [InitializeSpecification, initializeBlock, hi]

theorem unsupported_instance_precedes_configuration (p : Parameters) (mux : ResolvedMux)
    (raw : Option DtsConfig) (bad : 2 ≤ p.instanceNumber) :
    initializeRawBlock p mux raw = .error .unsupportedInstance := by
  have hi : ¬(p.instanceNumber = 0 ∨ p.instanceNumber = 1) := by omega
  simp [initializeRawBlock, admitInstance, hi]

theorem unsupported_mux_precedes_configuration (p : Parameters) (mux : ResolvedMux)
    (raw : Option DtsConfig) (hi : p.instanceNumber = 0 ∨ p.instanceNumber = 1)
    (bad : ¬MuxAccepted mux) :
    initializeRawBlock p mux raw = .error .unsupportedMux := by
  simp [initializeRawBlock, admitInstance, muxSupported, hi, bad]

theorem missing_mux_uses_two (p : Parameters) (raw : Option DtsConfig) :
    initializeRawBlock p .missing raw = initializeRawBlock p (.finiteFloat 2) raw := by
  simp [initializeRawBlock, muxSupported, MuxAccepted]

theorem initialize_data_mux_two (p : Parameters) (raw : Option DtsConfig) (out : Initialized)
    (h : initializeData p raw = .ok out) : out.muxFactorBits = 2 := by
  cases raw with
  | none => simp [initializeData] at h
  | some d =>
    cases hd : d.ports with
    | none => simp [initializeData, hd] at h
    | some ports =>
      cases hp : ports p.port with
      | none => simp [initializeData, hd, hp] at h
      | some pc =>
        cases hc : pc.physClocks with
        | none => simp [initializeData, hd, hp, hc] at h
        | some cs =>
          simp [initializeData, hd, hp, hc] at h
          cases h
          rfl

theorem raw_success_admission (p : Parameters) (mux : ResolvedMux) (raw : Option DtsConfig)
    (out : Initialized) (h : initializeRawBlock p mux raw = .ok out) :
    (p.instanceNumber = 0 ∨ p.instanceNumber = 1) ∧ MuxAccepted mux ∧ out.muxFactorBits = 2 := by
  by_cases hi : p.instanceNumber = 0 ∨ p.instanceNumber = 1
  · by_cases hm : MuxAccepted mux
    · have hd : initializeData p raw = .ok out := by
        simpa [initializeRawBlock, admitInstance, muxSupported, hi, hm] using h
      exact ⟨hi, hm, initialize_data_mux_two p raw out hd⟩
    · simp [initializeRawBlock, admitInstance, muxSupported, hi, hm] at h
  · simp [initializeRawBlock, admitInstance, hi] at h

theorem admitted_backend_width (p : Parameters) (raw : Option DtsConfig) (out : Initialized)
    (h : initializeBlock p raw = .ok out) :
    (p.instanceNumber = 0 ∨ p.instanceNumber = 1) ∧ p.muxFactorBits = 2 ∧
      out.muxFactorBits = 2 ∧ 128 * 12 / 2 ^ out.muxFactorBits = 384 := by
  have hr : initializeRawBlock p (.finiteFloat (p.muxFactorBits : Rat)) raw = .ok out := by
    simpa [integer_initializer_adapter] using h
  obtain ⟨hi, hm, hw⟩ := raw_success_admission p _ raw out hr
  refine ⟨hi, (integer_float_two_iff p.muxFactorBits).mp hm, hw, ?_⟩
  rw [hw]

/-- The candidate is local to the platform object. Missing state means zero. -/
structure PlatformState where
  nextInstance : Option Nat
  deriving DecidableEq

def instanceCandidate (state : PlatformState) : Nat := state.nextInstance.getD 0

def constructorParameters (state : PlatformState) (p : Parameters) : Parameters :=
  { p with instanceNumber := instanceCandidate state,
           isFirst := decide (instanceCandidate state = 0) }

theorem constructor_metadata (state : PlatformState) (p : Parameters) :
    (constructorParameters state p).instanceNumber = instanceCandidate state ∧
    ((constructorParameters state p).isFirst = true ↔ instanceCandidate state = 0) := by
  simp [constructorParameters]

/-- Commit the candidate only after initialize and check_support both return.
The support Boolean is the resolved result of the latter host check; host
constructor failures before initialize likewise make no reservation. -/
def constructBlock (state : PlatformState) (p : Parameters) (mux : ResolvedMux)
    (raw : Option DtsConfig) (platformSupported : Bool) : PlatformState × Except Error Initialized :=
  match initializeRawBlock (constructorParameters state p) mux raw with
  | .error e => (state, .error e)
  | .ok out =>
    if platformSupported then (⟨some (instanceCandidate state + 1)⟩, .ok out)
    else (state, .error .unsupportedPlatform)

def ConstructionTransactionContract (before : PlatformState) (mux : ResolvedMux)
    (supported : Bool) (after : PlatformState × Except Error Initialized) : Prop :=
  match after.2 with
  | .error _ => after.1 = before
  | .ok out =>
    after.1.nextInstance = some (instanceCandidate before + 1) ∧
    (instanceCandidate before = 0 ∨ instanceCandidate before = 1) ∧
    MuxAccepted mux ∧ supported = true ∧ out.muxFactorBits = 2

theorem construction_transaction_contract (state : PlatformState) (p : Parameters)
    (mux : ResolvedMux) (raw : Option DtsConfig) (platformSupported : Bool) :
    ConstructionTransactionContract state mux platformSupported
      (constructBlock state p mux raw platformSupported) := by
  cases h : initializeRawBlock (constructorParameters state p) mux raw with
  | error e => simp [constructBlock, h, ConstructionTransactionContract]
  | ok out =>
    obtain ⟨hi, hm, hw⟩ := raw_success_admission (constructorParameters state p) mux raw out h
    cases platformSupported <;>
      simp [constructBlock, h, ConstructionTransactionContract, constructorParameters] at *
    exact ⟨hi, hm, hw⟩

theorem failed_construction_preserves_candidate (state : PlatformState) (p : Parameters)
    (mux : ResolvedMux) (raw : Option DtsConfig) (supported : Bool) (e : Error)
    (h : (constructBlock state p mux raw supported).2 = .error e) :
    (constructBlock state p mux raw supported).1 = state := by
  have contract := construction_transaction_contract state p mux raw supported
  simpa [ConstructionTransactionContract, h] using contract

theorem successful_construction_advances_candidate (state : PlatformState) (p : Parameters)
    (mux : ResolvedMux) (raw : Option DtsConfig) (supported : Bool) (out : Initialized)
    (h : (constructBlock state p mux raw supported).2 = .ok out) :
    (constructBlock state p mux raw supported).1.nextInstance =
      some (instanceCandidate state + 1) := by
  have contract := construction_transaction_contract state p mux raw supported
  simp only [ConstructionTransactionContract, h] at contract
  exact contract.1

theorem fresh_platform_starts_zero : instanceCandidate ⟨none⟩ = 0 := rfl

theorem third_instance_rejected_without_reservation (p : Parameters) (mux : ResolvedMux)
    (raw : Option DtsConfig) (supported : Bool) :
    constructBlock ⟨some 2⟩ p mux raw supported = (⟨some 2⟩, .error .unsupportedInstance) := by
  simp [constructBlock, constructorParameters, instanceCandidate, initializeRawBlock, admitInstance]

/-- Character normal form for the backend regex: existing underscores and
other non-alphanumeric separators all collapse to the same underscore runs. -/
def acceptedGatewayChar (c : Char) : Bool :=
  let n := c.toNat
  decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 90) ∨ n = 95 ∨ (97 ≤ n ∧ n ≤ 122))

def sanitizeGatewayChar (c : Char) : Char := if acceptedGatewayChar c then c else '_'

def squeezeGatewayName : Bool → List Char → List Char
  | _, [] => []
  | previousUnderscore, c :: cs =>
    if c = '_' then
      if previousUnderscore then squeezeGatewayName true cs else '_' :: squeezeGatewayName true cs
    else c :: squeezeGatewayName false cs

def clearGatewayName (s : String) : String :=
  String.ofList (((squeezeGatewayName true (s.toList.map sanitizeGatewayChar)).reverse.dropWhile
    (fun c => c == '_')).reverse)

/-- VLA uses default clean_stem=False: normalize the whole original path plus
suffix. fullname remains separate because toolflow can rewrite it later. -/
def gatewayName (gatewaySourcePath suffix : String) : String :=
  clearGatewayName (gatewaySourcePath ++ "_" ++ suffix)

inductive Direction where
  | input | output
  deriving DecidableEq

structure Connection where
  formal : String
  actual : String
  width : Option Nat
  parentPort : Bool
  direction : Option Direction
  deriving DecidableEq

def wire (formal actual : String) (width : Option Nat := none) : Connection :=
  ⟨formal, actual, width, false, none⟩

def pin (formal actual : String) (width : Nat) (direction : Direction) : Connection :=
  ⟨formal, actual, some width, true, some direction⟩

def simulatorConnections (p : Parameters) (muxBits : Nat) : List Connection :=
  [wire "clkout" "user_clk", wire "rst" (gatewayName p.gatewaySourcePath "rst"),
   wire "dout" (gatewayName p.gatewaySourcePath "frame_out") (some (128 * 12 / 2 ^ muxBits)),
   wire "index" (gatewayName p.gatewaySourcePath "index") (some 12),
   wire "one_sec" (gatewayName p.gatewaySourcePath "one_sec") (some 12),
   wire "ten_sec" (gatewayName p.gatewaySourcePath "ten_sec") (some 12),
   wire "locked" (gatewayName p.gatewaySourcePath "locked") (some 12),
   wire "sync" (gatewayName p.gatewaySourcePath "sync") (some 12)]

def externalConnections (_p : Parameters) (r : Initialized) : List Connection :=
  [pin "rx_p" (r.portbase ++ "_rx_p") 12 .input,
   pin "rx_n" (r.portbase ++ "_rx_n") 12 .input,
   pin "tx_p" (r.portbase ++ "_tx_p") 12 .output,
   pin "tx_n" (r.portbase ++ "_tx_n") 12 .output,
   pin "mgtrefclk_p" (r.portbase ++ "_mgtclk_p") r.clocks.unique.length .input,
   pin "mgtrefclk_n" (r.portbase ++ "_mgtclk_n") r.clocks.unique.length .input,
   wire "qsfp_modprsl" "3'b0", wire "clk_50" "clk_50"]

def clockConnections (master : Bool) : List Connection :=
  [wire "clk_mux_0" (if master then "dts_clk" else ""),
   wire "clk_mux_90" (if master then "dts_clk90" else ""),
   wire "clk_mux_180" (if master then "dts_clk180" else ""),
   wire "clk_mux_270" (if master then "dts_clk270" else "")]

structure TopPlan where
  entity : String
  instanceName : String
  wishboneName : String
  wishboneMode : String
  wishboneBytes : Nat
  parameters : List (String × Nat)
  connections : List Connection
  deriving DecidableEq

def modifyTop (p : Parameters) (r : Initialized) : Except Error TopPlan :=
  match r.clocks.indices with
  | i0 :: i1 :: i2 :: _ => .ok {
      entity := "dts_gty_rx", instanceName := p.fullname
      wishboneName := p.uniqueName, wishboneMode := "rw", wishboneBytes := 8 * 4
      parameters := [("N_REFCLOCKS", r.clocks.unique.length), ("REFCLOCK_0", i0),
        ("REFCLOCK_1", i1), ("REFCLOCK_2", i2), ("INSTANCE_NUMBER", p.instanceNumber),
        ("MUX_FACTOR_BITS", r.muxFactorBits)]
      connections := simulatorConnections p r.muxFactorBits ++ externalConnections p r ++ clockConnections p.isMaster }
  | _ => .error .shortPhysClocks

/-- Field-level independent public contract for the emitted instance. It does
not call `modifyTop` or any connection-building helper. -/
def TopContract (p : Parameters) (r : Initialized) (i0 i1 i2 : Nat) (t : TopPlan) : Prop :=
  t.entity = "dts_gty_rx" ∧ t.instanceName = p.fullname ∧
  t.wishboneName = p.uniqueName ∧ t.wishboneMode = "rw" ∧ t.wishboneBytes = 32 ∧
  t.parameters = [("N_REFCLOCKS", r.clocks.unique.length), ("REFCLOCK_0", i0),
    ("REFCLOCK_1", i1), ("REFCLOCK_2", i2), ("INSTANCE_NUMBER", p.instanceNumber),
    ("MUX_FACTOR_BITS", r.muxFactorBits)] ∧
  t.connections = [
    ⟨"clkout", "user_clk", none, false, none⟩,
    ⟨"rst", gatewayName p.gatewaySourcePath "rst", none, false, none⟩,
    ⟨"dout", gatewayName p.gatewaySourcePath "frame_out", some 384, false, none⟩,
    ⟨"index", gatewayName p.gatewaySourcePath "index", some 12, false, none⟩,
    ⟨"one_sec", gatewayName p.gatewaySourcePath "one_sec", some 12, false, none⟩,
    ⟨"ten_sec", gatewayName p.gatewaySourcePath "ten_sec", some 12, false, none⟩,
    ⟨"locked", gatewayName p.gatewaySourcePath "locked", some 12, false, none⟩,
    ⟨"sync", gatewayName p.gatewaySourcePath "sync", some 12, false, none⟩,
    ⟨"rx_p", r.portbase ++ "_rx_p", some 12, true, some .input⟩,
    ⟨"rx_n", r.portbase ++ "_rx_n", some 12, true, some .input⟩,
    ⟨"tx_p", r.portbase ++ "_tx_p", some 12, true, some .output⟩,
    ⟨"tx_n", r.portbase ++ "_tx_n", some 12, true, some .output⟩,
    ⟨"mgtrefclk_p", r.portbase ++ "_mgtclk_p", some r.clocks.unique.length, true, some .input⟩,
    ⟨"mgtrefclk_n", r.portbase ++ "_mgtclk_n", some r.clocks.unique.length, true, some .input⟩,
    ⟨"qsfp_modprsl", "3'b0", none, false, none⟩,
    ⟨"clk_50", "clk_50", none, false, none⟩,
    ⟨"clk_mux_0", (if p.isMaster then "dts_clk" else ""), none, false, none⟩,
    ⟨"clk_mux_90", (if p.isMaster then "dts_clk90" else ""), none, false, none⟩,
    ⟨"clk_mux_180", (if p.isMaster then "dts_clk180" else ""), none, false, none⟩,
    ⟨"clk_mux_270", (if p.isMaster then "dts_clk270" else ""), none, false, none⟩]

def TopSpecification (p : Parameters) (r : Initialized) (result : Except Error TopPlan) : Prop :=
  match r.clocks.indices with
  | i0 :: i1 :: i2 :: _ => ∃ t, result = .ok t ∧ TopContract p r i0 i1 i2 t
  | _ => result = .error .shortPhysClocks

theorem top_contract (p : Parameters) (r : Initialized) (h : r.muxFactorBits = 2) :
    TopSpecification p r (modifyTop p r) := by
  unfold TopSpecification modifyTop
  split <;> simp [TopContract, simulatorConnections, externalConnections, clockConnections, wire, pin, h]

theorem top_short_clocks (p : Parameters) (r : Initialized) (h : r.clocks.indices.length < 3) :
    modifyTop p r = .error .shortPhysClocks := by
  unfold modifyTop
  split
  · rename_i i0 i1 i2 tail heq
    simp [heq] at h
    omega
  · rfl

/-- Source-facing planning composes admission and initialization before any
modify_top access. The unguarded helpers above are post-admission components. -/
def planBlock (p : Parameters) (raw : Option DtsConfig) : Except Error TopPlan :=
  match initializeBlock p raw with
  | .error e => .error e
  | .ok out => modifyTop p out

def GenerationSpecification (p : Parameters) (raw : Option DtsConfig)
    (result : Except Error TopPlan) : Prop :=
  ∃ initialized, InitializeSpecification p raw initialized ∧
    match initialized with
    | .error e => result = .error e
    | .ok out => TopSpecification p out result

theorem generation_contract (p : Parameters) (raw : Option DtsConfig) :
    GenerationSpecification p raw (planBlock p raw) := by
  cases h : initializeBlock p raw with
  | error e =>
    refine ⟨.error e, ?_, ?_⟩
    · simpa [h] using initialize_contract p raw
    · simp [planBlock, h]
  | ok out =>
    refine ⟨.ok out, ?_, ?_⟩
    · simpa [h] using initialize_contract p raw
    · simpa [planBlock, h] using top_contract p out (admitted_backend_width p raw out h).2.2.1

theorem rejected_instance_has_no_plan (p : Parameters) (raw : Option DtsConfig)
    (bad : 2 ≤ p.instanceNumber) : planBlock p raw = .error .unsupportedInstance := by
  have hi : ¬(p.instanceNumber = 0 ∨ p.instanceNumber = 1) := by omega
  simp [planBlock, initializeBlock, hi]

theorem rejected_mux_has_no_plan (p : Parameters) (raw : Option DtsConfig)
    (hi : p.instanceNumber = 0 ∨ p.instanceNumber = 1) (bad : p.muxFactorBits ≠ 2) :
    planBlock p raw = .error .unsupportedMux := by
  simp [planBlock, initializeBlock, hi, bad]

theorem top_exists_iff (p : Parameters) (r : Initialized) :
    (∃ t, modifyTop p r = .ok t) ↔ 3 ≤ r.clocks.indices.length := by
  unfold modifyTop
  split
  · rename_i i0 i1 i2 tail h
    simp [h]
  · rename_i h
    constructor
    · intro ⟨t, ht⟩; cases ht
    · intro hn
      cases hi : r.clocks.indices with
      | nil => simp [hi] at hn
      | cons i0 tail =>
        cases tail with
        | nil => simp [hi] at hn
        | cons i1 tail =>
          cases tail with
          | nil => simp [hi] at hn
          | cons i2 tail => exact False.elim (h i0 i1 i2 tail hi)

/-- Mutations already made to the top before a short-clock IndexError. The
source emits N_REFCLOCKS, then accesses REFCLOCK_0, 1 and 2 in order. No
INSTANCE_NUMBER, mux parameter or data connections are emitted on this error.
-/
def failedTopPrefix (p : Parameters) (r : Initialized) : TopPlan :=
  { entity := "dts_gty_rx", instanceName := p.fullname
    wishboneName := p.uniqueName, wishboneMode := "rw", wishboneBytes := 8 * 4
    parameters := [("N_REFCLOCKS", r.clocks.unique.length)] ++
      ((r.clocks.indices.take 3).zipIdx).map
        (fun ni => ("REFCLOCK_" ++ toString ni.2, ni.1))
    connections := [] }

def modifyTopWithTrace (p : Parameters) (r : Initialized) :
    Except (Error × TopPlan) TopPlan :=
  match modifyTop p r with
  | .ok top => .ok top
  | .error e => .error (e, failedTopPrefix p r)

def FailedTopContract (p : Parameters) (r : Initialized) (top : TopPlan) : Prop :=
  top.entity = "dts_gty_rx" ∧ top.instanceName = p.fullname ∧
  top.wishboneName = p.uniqueName ∧ top.wishboneMode = "rw" ∧
  top.wishboneBytes = 32 ∧ top.connections = [] ∧
  top.parameters = (match r.clocks.indices with
    | [] => [("N_REFCLOCKS", r.clocks.unique.length)]
    | [i0] => [("N_REFCLOCKS", r.clocks.unique.length), ("REFCLOCK_0", i0)]
    | [i0, i1] => [("N_REFCLOCKS", r.clocks.unique.length), ("REFCLOCK_0", i0),
                  ("REFCLOCK_1", i1)]
    | _ => [])

theorem top_failure_prefix_contract (p : Parameters) (r : Initialized)
    (h : r.clocks.indices.length < 3) :
    ∃ emitted, modifyTopWithTrace p r = .error (.shortPhysClocks, emitted) ∧
      FailedTopContract p r emitted := by
  refine ⟨failedTopPrefix p r, ?_, ?_⟩
  · simp [modifyTopWithTrace, top_short_clocks p r h]
  · cases hi : r.clocks.indices with
    | nil => simp [FailedTopContract, failedTopPrefix, hi]
    | cons i0 tail =>
      cases tail with
      | nil =>
        simp [FailedTopContract, failedTopPrefix, hi]
        all_goals first | decide | decide +kernel | rfl
      | cons i1 tail =>
        cases tail with
        | nil =>
          simp [FailedTopContract, failedTopPrefix, hi]
          all_goals first | decide | decide +kernel | exact ⟨rfl, rfl⟩
        | cons i2 tail =>
          simp [hi] at h
          omega

theorem initialized_indices_length (p : Parameters) (cs : List PhysicalClock) :
    (initializeResolved p cs).clocks.indices.length = cs.length := by
  simp [initializeResolved, planClocks]

theorem productive_configuration (p : Parameters) (cs : List PhysicalClock)
    (h : 3 ≤ cs.length) :
    ∃ initialized top,
      InitializedContract p cs initialized ∧
      modifyTop p initialized = .ok top ∧
      TopSpecification p initialized (modifyTop p initialized) := by
  obtain ⟨top, ht⟩ := (top_exists_iff p (initializeResolved p cs)).mpr (by
    simpa [initialized_indices_length] using h)
  exact ⟨initializeResolved p cs, top, initialize_resolved_contract p cs, ht,
    top_contract p (initializeResolved p cs) rfl⟩

theorem master_slave (p : Parameters) (cs : List PhysicalClock) :
    (initializeResolved { p with isMaster := true } cs).provides =
      ["dts_clk", "dts_clk90", "dts_clk180", "dts_clk270"] ∧
    (initializeResolved { p with isMaster := false } cs).provides = [] ∧
    (clockConnections false).map Connection.actual = ["", "", "", ""] ∧
    (clockConnections true).map Connection.actual =
      ["dts_clk", "dts_clk90", "dts_clk180", "dts_clk270"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

structure PinConstraint where
  portName : String
  pinName : String
  portIndex : Nat
  ioGroupIndex : Int
  deriving DecidableEq

structure ClockConstraint where
  portName : String
  portIndex : Nat
  clockNamePrefix : String
  clockNameIndex : Nat
  frequency : Rat
  deriving DecidableEq

structure AsyncConstraint where
  groupName : String
  clockNamePrefix : String
  clockNameIndex : Nat
  otherNet : String
  includeGeneratedClocks : Bool
  deriving DecidableEq

inductive Constraint where
  | pin (value : PinConstraint)
  | clock (value : ClockConstraint)
  | asynchronous (value : AsyncConstraint)
  deriving DecidableEq

def constraintsFor (p : Parameters) (r : Initialized) (frequency : Rat)
    (i : Nat) (c : PhysicalClock) : List Constraint :=
  [.pin ⟨r.portbase ++ "_mgtclk_p", c.pinName ++ "_p", i, c.pinIndex⟩,
   .pin ⟨r.portbase ++ "_mgtclk_n", c.pinName ++ "_n", i, c.pinIndex⟩,
   .clock ⟨r.portbase ++ "_mgtclk_p", i, p.fullname ++ "_dts_clk", i, frequency⟩,
   .asynchronous ⟨"async_sysclk_dts_" ++ p.uniqueName, p.fullname ++ "_dts_clk", i, "sys_clk", true⟩,
   .asynchronous ⟨"async_axiclk_dts_" ++ p.uniqueName, p.fullname ++ "_dts_clk", i, "axil_clk", true⟩]

def emitConstraints (p : Parameters) (r : Initialized) (frequency : Rat)
    (start : Nat) : List PhysicalClock → List Constraint
  | [] => []
  | c :: cs => constraintsFor p r frequency start c ++ emitConstraints p r frequency (start + 1) cs

def genConstraints (p : Parameters) (d : DtsConfig) (r : Initialized) :
    Except Error (List Constraint) :=
  match r.clocks.unique with
  | [] => .ok []
  | _ :: _ => match d.referenceFrequency with
    | none => .error .missingReferenceFrequency
    | some f => .ok (emitConstraints p r f.value 0 r.clocks.unique)

/-- Every resolved reference clock contributes exactly the two differential-pin
bindings, one clock and two asynchronous groups, in source order. -/
theorem constraint_count (p : Parameters) (r : Initialized) (f : Rat)
    (start : Nat) (cs : List PhysicalClock) :
    (emitConstraints p r f start cs).length = 5 * cs.length := by
  induction cs generalizing start with
  | nil => simp [emitConstraints]
  | cons c cs ih => simp [emitConstraints, constraintsFor, ih]; omega

/-- The `k`th clock's five declarations are a contiguous source-ordered chunk. -/
theorem constraint_contract (p : Parameters) (r : Initialized) (f : Rat)
    (start : Nat) (cs : List PhysicalClock) :
    emitConstraints p r f start cs =
      (cs.zipIdx start).flatMap (fun ci =>
        [.pin ⟨r.portbase ++ "_mgtclk_p", ci.1.pinName ++ "_p", ci.2, ci.1.pinIndex⟩,
         .pin ⟨r.portbase ++ "_mgtclk_n", ci.1.pinName ++ "_n", ci.2, ci.1.pinIndex⟩,
         .clock ⟨r.portbase ++ "_mgtclk_p", ci.2, p.fullname ++ "_dts_clk", ci.2, f⟩,
         .asynchronous ⟨"async_sysclk_dts_" ++ p.uniqueName, p.fullname ++ "_dts_clk", ci.2, "sys_clk", true⟩,
         .asynchronous ⟨"async_axiclk_dts_" ++ p.uniqueName, p.fullname ++ "_dts_clk", ci.2, "axil_clk", true⟩]) := by
  induction cs generalizing start with
  | nil => simp [emitConstraints]
  | cons c cs ih => simp [emitConstraints, constraintsFor, List.zipIdx_cons, ih]

theorem constraints_empty_priority (p : Parameters) (d : DtsConfig) (r : Initialized)
    (h : r.clocks.unique = []) : genConstraints p d r = .ok [] := by
  simp [genConstraints, h]

theorem constraints_missing_frequency (p : Parameters) (d : DtsConfig) (r : Initialized)
    (hc : r.clocks.unique ≠ []) (hf : d.referenceFrequency = none) :
    genConstraints p d r = .error .missingReferenceFrequency := by
  cases h : r.clocks.unique with
  | nil => exact False.elim (hc h)
  | cons c cs => simp [genConstraints, h, hf]

theorem constraints_resolved (p : Parameters) (d : DtsConfig) (r : Initialized)
    (f : Frequency) (hf : d.referenceFrequency = some f) :
    genConstraints p d r = .ok (emitConstraints p r f.value 0 r.clocks.unique) := by
  cases h : r.clocks.unique <;> simp [genConstraints, h, hf, emitConstraints]

/-- Tcl's source-clock pairs, deliberately rejecting short clock lists but
ignoring surplus clock names. Empty channel lists do not access `pc['clock']`.
-/
def referencePairs : List String → Option (List String) → Except Error (List (String × String))
  | [], _ => .ok []
  | _ :: _, none => .error .missingClockMap
  | _ :: _, some [] => .error .shortClockMap
  | c :: cs, some (k :: ks) =>
      match referencePairs cs (some ks) with
      | .error e => .error e
      | .ok pairs => .ok ((c, k) :: pairs)

/-- Every successful pair identifies the same-position channel and reference
clock. No output condition is an input assumption. -/
theorem referencePairs_contract (cs ks : List String) (h : cs.length ≤ ks.length) :
    referencePairs cs (some ks) = .ok (cs.zip ks) := by
  induction cs generalizing ks with
  | nil => rfl
  | cons c cs ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      have htail : cs.length ≤ ks.length := by simpa using h
      simp [referencePairs, ih ks htail]

theorem referencePairs_short (cs ks : List String) (h : ks.length < cs.length) :
    referencePairs cs (some ks) = .error .shortClockMap := by
  induction cs generalizing ks with
  | nil => simp at h
  | cons c cs ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      have htail : ks.length < cs.length := by simpa using h
      simp [referencePairs, ih ks htail]

theorem referencePairs_complete (cs : List String) (ks : Option (List String)) :
    referencePairs cs ks =
      match cs, ks with
      | [], _ => .ok []
      | _ :: _, none => .error .missingClockMap
      | _ :: _, some clocks =>
          if cs.length ≤ clocks.length then .ok (cs.zip clocks)
          else .error .shortClockMap := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases ks with
    | none => rfl
    | some clocks =>
      by_cases h : (c :: cs).length ≤ clocks.length
      · simp [referencePairs_contract (c :: cs) clocks h]
        exact h
      · have hh : clocks.length < (c :: cs).length := by omega
        simp [referencePairs_short (c :: cs) clocks hh]
        exact hh

inductive IPValue where
  | text (s : String)
  | integer (n : Nat)
  | pairs (ps : List (String × String))
  deriving DecidableEq

abbrev IPConfig := List (String × IPValue)

def gtyConfig (p : Parameters) (channels : List String) (line qpll frequency : String)
    (pairs : List (String × String)) : IPConfig :=
  [("channel_enable", .text (String.intercalate " " channels)),
   ("tx_line_rate", .text line), ("tx_qpll_fracn_numerator", .text qpll),
   ("rx_qpll_fracn_numerator", .text qpll), ("tx_refclk_frequency", .text frequency),
   ("tx_user_data_width", .text "160"), ("tx_int_data_width", .text "80"),
   ("rx_line_rate", .text line), ("rx_refclk_frequency", .text frequency),
   ("rx_user_data_width", .text "160"), ("rx_int_data_width", .text "80"),
   ("rx_jtol_fc", .text "6.1427714"), ("rx_comma_align_word", .text "4"),
   ("rx_comma_show_realign_enable", .text "false"), ("rx_slide_mode", .text "pma"),
   ("rx_cb_max_level", .text "4"),
   ("rx_cb_val_0_0", .text "0000000000"), ("rx_cb_val_0_1", .text "0000000000"),
   ("rx_cb_val_0_2", .text "0000000000"), ("rx_cb_val_0_3", .text "0000000000"),
   ("rx_cb_val_1_0", .text "0000000000"), ("rx_cb_val_1_1", .text "0000000000"),
   ("rx_cb_val_1_2", .text "0000000000"), ("rx_cb_val_1_3", .text "0000000000"),
   ("rx_cc_val_0_0", .text "0000000000"), ("rx_cc_val_0_1", .text "0000000000"),
   ("rx_cc_val_0_2", .text "0000000000"), ("rx_cc_val_0_3", .text "0000000000"),
   ("rx_cc_val_1_0", .text "0000000000"), ("rx_cc_val_1_1", .text "0000000000"),
   ("rx_cc_val_1_2", .text "0000000000"), ("rx_cc_val_1_3", .text "0000000000"),
   ("rx_refclk_source", .pairs pairs), ("tx_refclk_source", .pairs pairs),
   ("txprogdiv_freq_val", .integer 128), ("freerun_frequency", .text "50"),
   ("enable_optional_ports", .text "txpd_in rxcdrlock_out"),
   ("locate_tx_user_clocking", .text "core"), ("locate_rx_user_clocking", .text "core"),
   ("component_name", .text ("gtwizard_dts_gtyx12_" ++ toString p.instanceNumber))]

def fifoConfig : IPConfig :=
  [("Fifo_Implementation", .text "Independent_Clocks_Block_RAM"),
   ("asymmetric_port_width", .text "true"), ("Input_Data_Width", .text "144"),
   ("Input_Depth", .text "64"), ("Output_Data_Width", .text (toString (144 / 2 ^ 2 : Nat))),
   ("Output_Depth", .text "128"), ("Reset_Type", .text "Asynchronous_Reset"),
   ("Full_Flags_Reset_Value", .text "1"), ("Almost_Full_Flag", .text "true"),
   ("Almost_Empty_Flag", .text "true"), ("Underflow_Flag", .text "true"),
   ("Overflow_Flag", .text "true"), ("Data_Count_Width", .text "6"),
   ("Write_Data_Count_Width", .text "6"), ("Read_Data_Count_Width", .text "7"),
   ("Full_Threshold_Assert_Value", .text "61"), ("Full_Threshold_Negate_Value", .text "60"),
   ("Enable_Safety_Circuit", .text "true")]

inductive TclCommand where
  | create (quiet : Bool) (ipName vendor library version moduleName : String)
  | configure (moduleName : String) (config : IPConfig)
  | moveToUserTop (moduleName : String)
  deriving DecidableEq

def ipCommands (p : Parameters) (config : IPConfig) : List TclCommand :=
  let name := "gtwizard_dts_gtyx12_" ++ toString p.instanceNumber
  let gty : List TclCommand := [.create true "gtwizard_ultrascale" "xilinx.com" "ip" "1.7" name,
              .configure name config]
  let gtyMove : List TclCommand := if p.usePR = some true then [.moveToUserTop name] else []
  let fifo : List TclCommand := [.create true "fifo_generator" "xilinx.com" "ip" "13.2" "dts_offset_fifo",
               .configure "dts_offset_fifo" fifoConfig]
  let fifoMove : List TclCommand := if p.usePR = some true then [.moveToUserTop "dts_offset_fifo"] else []
  gty ++ gtyMove ++ (if p.isFirst then fifo ++ fifoMove else [])

def makeIP (p : Parameters) (d : DtsConfig) (pc : PinConfig) : Except Error (List TclCommand) :=
  match pc.channels with
  | none => .error .missingChannels
  | some channels => match d.lineRate with
    | none => .error .missingLineRate
    | some line => match d.qpllNumerator with
      | none => .error .missingQpllNumerator
      | some qpll => match d.referenceFrequency with
        | none => .error .missingReferenceFrequency
        | some frequency => match referencePairs channels pc.clockMap with
          | .error e => .error e
          | .ok pairs => .ok (ipCommands p (gtyConfig p channels line qpll frequency.text pairs))

/-- Independent protocol invariant: two GTY commands always; optional PR move;
FIFO creation/configuration only for the first instance, then its optional move.
The exact parameter association list remains the executable static source table;
separate checked theorems below expose its bus widths and source associations.
-/
def IPContract (p : Parameters) (config : IPConfig) (out : List TclCommand) : Prop :=
  let name := "gtwizard_dts_gtyx12_" ++ toString p.instanceNumber
  out.take 2 = [.create true "gtwizard_ultrascale" "xilinx.com" "ip" "1.7" name,
                .configure name config] ∧
  out.length = 2 + (if p.usePR = some true then 1 else 0) +
    (if p.isFirst then 2 + (if p.usePR = some true then 1 else 0) else 0) ∧
  (TclCommand.create true "fifo_generator" "xilinx.com" "ip" "13.2" "dts_offset_fifo" ∈ out ↔
    p.isFirst = true) ∧
  (TclCommand.moveToUserTop name ∈ out ↔ p.usePR = some true) ∧
  (TclCommand.moveToUserTop "dts_offset_fifo" ∈ out ↔ p.isFirst = true ∧ p.usePR = some true)

theorem ip_contract (p : Parameters) (config : IPConfig) :
    IPContract p config (ipCommands p config) := by
  have hne : ∀ t : String, "dts_offset_fifo" ≠ "gtwizard_dts_gtyx12_" ++ t := by
    intro t h
    have hl := congrArg String.length h
    first
    | (rw [String.length_append] at hl
       have h1 : "dts_offset_fifo".length = 15 := by
         first | decide | rfl | decide +kernel | simp
       have h2 : "gtwizard_dts_gtyx12_".length = 20 := by
         first | decide | rfl | decide +kernel | simp
       omega)
    | (have hb := congrArg String.utf8ByteSize h
       rw [String.utf8ByteSize_append] at hb
       have h1 : "dts_offset_fifo".utf8ByteSize = 15 := by
         first | decide | rfl | decide +kernel | simp
       have h2 : "gtwizard_dts_gtyx12_".utf8ByteSize = 20 := by
         first | decide | rfl | decide +kernel | simp
       omega)
    | (simp at hl; omega)
  rcases p with ⟨port, master, mux, full, gatewayPath, unique, inst, first, pr⟩
  cases first <;> cases pr with
  | none => simp [IPContract, ipCommands]
  | some pr => cases pr <;> simp [IPContract, ipCommands, hne]

theorem ip_resolved (p : Parameters) (d : DtsConfig) (pc : PinConfig)
    (channels clocks : List String) (line qpll : String) (frequency : Frequency)
    (hc : pc.channels = some channels) (hk : pc.clockMap = some clocks)
    (hl : d.lineRate = some line) (hq : d.qpllNumerator = some qpll)
    (hf : d.referenceFrequency = some frequency) (hn : channels.length ≤ clocks.length) :
    makeIP p d pc = .ok (ipCommands p
      (gtyConfig p channels line qpll frequency.text (channels.zip clocks))) := by
  simp [makeIP, hc, hk, hl, hq, hf, referencePairs_contract channels clocks hn]

/-- The shared FIFO is recreated for the first successful candidate of each
fresh platform, rather than being tied to a process-global yellow-block count. -/
theorem constructor_fifo_firstness (state : PlatformState) (p : Parameters) (config : IPConfig) :
    (TclCommand.create true "fifo_generator" "xilinx.com" "ip" "13.2" "dts_offset_fifo" ∈
      ipCommands (constructorParameters state p) config) ↔ instanceCandidate state = 0 := by
  have h := (ip_contract (constructorParameters state p) config).2.2.1
  simpa [constructorParameters] using h

theorem ip_missing_channels_priority (p : Parameters) (d : DtsConfig) (pc : PinConfig)
    (h : pc.channels = none) : makeIP p d pc = .error .missingChannels := by
  simp [makeIP, h]

theorem ip_missing_line_priority (p : Parameters) (d : DtsConfig) (pc : PinConfig)
    (cs : List String) (hc : pc.channels = some cs) (h : d.lineRate = none) :
    makeIP p d pc = .error .missingLineRate := by
  simp [makeIP, hc, h]

theorem ip_missing_qpll_priority (p : Parameters) (d : DtsConfig) (pc : PinConfig)
    (cs : List String) (line : String) (hc : pc.channels = some cs)
    (hl : d.lineRate = some line) (h : d.qpllNumerator = none) :
    makeIP p d pc = .error .missingQpllNumerator := by
  simp [makeIP, hc, hl, h]

theorem ip_missing_frequency_priority (p : Parameters) (d : DtsConfig) (pc : PinConfig)
    (cs : List String) (line qpll : String) (hc : pc.channels = some cs)
    (hl : d.lineRate = some line) (hq : d.qpllNumerator = some qpll)
    (h : d.referenceFrequency = none) :
    makeIP p d pc = .error .missingReferenceFrequency := by
  simp [makeIP, hc, hl, hq, h]

theorem ip_clock_error (p : Parameters) (d : DtsConfig) (pc : PinConfig)
    (cs : List String) (line qpll : String) (frequency : Frequency) (e : Error)
    (hc : pc.channels = some cs) (hl : d.lineRate = some line)
    (hq : d.qpllNumerator = some qpll) (hf : d.referenceFrequency = some frequency)
    (he : referencePairs cs pc.clockMap = .error e) : makeIP p d pc = .error e := by
  simp [makeIP, hc, hl, hq, hf, he]

theorem gty_widths (p : Parameters) (channels : List String) (line qpll freq : String)
    (pairs : List (String × String)) :
    ("tx_user_data_width", IPValue.text "160") ∈ gtyConfig p channels line qpll freq pairs ∧
    ("rx_user_data_width", IPValue.text "160") ∈ gtyConfig p channels line qpll freq pairs ∧
    ("tx_int_data_width", IPValue.text "80") ∈ gtyConfig p channels line qpll freq pairs ∧
    ("rx_int_data_width", IPValue.text "80") ∈ gtyConfig p channels line qpll freq pairs ∧
    ("rx_refclk_source", IPValue.pairs pairs) ∈ gtyConfig p channels line qpll freq pairs ∧
    ("tx_refclk_source", IPValue.pairs pairs) ∈ gtyConfig p channels line qpll freq pairs := by
  simp [gtyConfig]

theorem fifo_widths :
    ("Input_Data_Width", IPValue.text "144") ∈ fifoConfig ∧
    ("Output_Data_Width", IPValue.text "36") ∈ fifoConfig ∧
    ("Input_Depth", IPValue.text "64") ∈ fifoConfig ∧
    ("Output_Depth", IPValue.text "128") ∈ fifoConfig := by
  decide

/-- The parameter-independent key column of `gtyConfig`, in source order. -/
def gtyConfigKeys : List String :=
  ["channel_enable", "tx_line_rate", "tx_qpll_fracn_numerator",
   "rx_qpll_fracn_numerator", "tx_refclk_frequency", "tx_user_data_width",
   "tx_int_data_width", "rx_line_rate", "rx_refclk_frequency", "rx_user_data_width",
   "rx_int_data_width", "rx_jtol_fc", "rx_comma_align_word",
   "rx_comma_show_realign_enable", "rx_slide_mode", "rx_cb_max_level",
   "rx_cb_val_0_0", "rx_cb_val_0_1", "rx_cb_val_0_2", "rx_cb_val_0_3",
   "rx_cb_val_1_0", "rx_cb_val_1_1", "rx_cb_val_1_2", "rx_cb_val_1_3",
   "rx_cc_val_0_0", "rx_cc_val_0_1", "rx_cc_val_0_2", "rx_cc_val_0_3",
   "rx_cc_val_1_0", "rx_cc_val_1_1", "rx_cc_val_1_2", "rx_cc_val_1_3",
   "rx_refclk_source", "tx_refclk_source", "txprogdiv_freq_val", "freerun_frequency",
   "enable_optional_ports", "locate_tx_user_clocking", "locate_rx_user_clocking",
   "component_name"]

theorem gty_config_keys (p : Parameters) (channels : List String)
    (line qpll freq : String) (pairs : List (String × String)) :
    (gtyConfig p channels line qpll freq pairs).map Prod.fst = gtyConfigKeys := rfl

theorem gty_config_keys_nodup : gtyConfigKeys.Nodup := by
  decide

theorem gty_config_unique_keys (p : Parameters) (channels : List String)
    (line qpll freq : String) (pairs : List (String × String)) :
    ((gtyConfig p channels line qpll freq pairs).map Prod.fst).Nodup := by
  rw [gty_config_keys]
  exact gty_config_keys_nodup

theorem fifo_config_unique_keys : (fifoConfig.map Prod.fst).Nodup := by
  decide

/-- The supplied adm_pcie_9h7 mapping. The third dropdown choice has a source
warning that paths from different sides of the chip cannot be split; generation
success is not hardware deployability. -/
def suppliedClocks : PortChoice → List PhysicalClock
  | .qsfpABC => List.replicate 3 ⟨"qsfp_mgt_ref_clk", 0⟩
  | .firefly0 => List.replicate 3 ⟨"firefly_ref_clk", 0⟩
  | .firefly1 => [⟨"firefly_ref_clk", 2⟩, ⟨"firefly_ref_clk", 2⟩, ⟨"firefly_ref_clk", 3⟩]

theorem supplied_clock_partition :
    (planClocks (suppliedClocks .qsfpABC)).indices = [0, 0, 0] ∧
    (planClocks (suppliedClocks .firefly0)).indices = [0, 0, 0] ∧
    (planClocks (suppliedClocks .firefly1)).indices = [0, 0, 1] ∧
    (planClocks (suppliedClocks .qsfpABC)).unique.length = 1 ∧
    (planClocks (suppliedClocks .firefly0)).unique.length = 1 ∧
    (planClocks (suppliedClocks .firefly1)).unique.length = 2 := by
  decide

/-- The repaired planner accepts exactly the two instantiated GTY branches,
and rejects every larger candidate before generating an empty HDL instance. -/
theorem gty_instance_partition (n : Nat) :
    (admitInstance n = .ok n ↔ n = 0 ∨ n = 1) ∧
    (admitInstance n = .error .unsupportedInstance ↔ 2 ≤ n) := by
  by_cases h : n = 0 ∨ n = 1
  · have hn : ¬2 ≤ n := by omega
    simp [admitInstance, h, hn]
  · have hn : 2 ≤ n := by omega
    simp [admitInstance, h, hn]

/-- Post-admission component top-plan witness for every supplied port and
master/slave choice. The source-facing admitted witness is
supplied_generation_exists below. Vendor execution and live data remain external. -/
theorem supplied_top_exists (p : Parameters) :
    ∃ top, modifyTop p (initializeResolved p (suppliedClocks p.port)) = .ok top := by
  cases hp : p.port <;>
    simp [modifyTop, initializeResolved, planClocks, suppliedClocks, collectClocks,
      clockIndex, hp, List.replicate_succ]

/-- Supplied physical-clock configuration for all three dropdown connectors.
Tcl-specific fields are intentionally absent because this witness concerns
initialization/top planning; their separate completeness contracts remain above. -/
def suppliedDtsConfig : DtsConfig :=
  { ports := some (fun port => some
      { physClocks := some (suppliedClocks port), channels := none, clockMap := none })
    referenceFrequency := none, lineRate := none, qpllNumerator := none }

theorem supplied_generation_exists (p : Parameters)
    (instanceOk : p.instanceNumber = 0 ∨ p.instanceNumber = 1)
    (muxOk : p.muxFactorBits = 2) :
    ∃ top, planBlock p (some suppliedDtsConfig) = .ok top := by
  simpa [planBlock, initializeBlock, initializeData, suppliedDtsConfig, instanceOk, muxOk]
    using supplied_top_exists p

theorem boundary_witnesses (p : Parameters)
    (instanceOk : p.instanceNumber = 0 ∨ p.instanceNumber = 1)
    (muxOk : p.muxFactorBits = 2) :
    initializeBlock p none = .error .missingDts ∧
    modifyTop p (initializeResolved p []) = .error .shortPhysClocks ∧
    referencePairs [] none = .ok [] ∧
    referencePairs ["channel"] none = .error .missingClockMap ∧
    referencePairs ["channel"] (some []) = .error .shortClockMap ∧
    admitInstance 2 = .error .unsupportedInstance ∧
    initializeBlock { p with muxFactorBits := -17 } none = .error .unsupportedMux := by
  simp [initializeBlock, initializeData, instanceOk, muxOk, modifyTop, initializeResolved,
    planClocks, collectClocks, referencePairs, admitInstance]

end Casper.Blocks.VlaDts.Backend
