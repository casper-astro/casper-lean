import CasperLean.Blocks.BaselineTapSource
import CasperLean.Blocks.BaselineTapDelay
import CasperLean.Blocks.DualPolCmacComplete

namespace CasperLean.BaselineTap
open Casper

/-- Integral resolved datapath parameters. The two selectors and unused SLR
BRAM latency retain signed source values. -/
structure Config where
  nAnts : Nat
  antSep : Nat
  nBits : Nat
  accLen : Nat
  addLatency : Nat
  multLatency : Nat
  bramLatency : Int
  multType : Int
  useBramDelay : Int
  deriving DecidableEq

def childImplementation (c : Config) : Cmac.MultiplierImplementation :=
  if c.multType = 2 then .standard else if c.multType = 1 then .embedded else .behavioral

def childConfig (c : Config) : DualPolCmac.Config :=
  ⟨c.accLen, c.nBits, (c.nBits : Int) - 1, c.multLatency,
    c.addLatency, childImplementation c⟩

def acceptedMultiplier : MultiplierImplementation → Cmac.MultiplierImplementation
  | .behavioral => .behavioral
  | .embedded => .embedded
  | .standard => .standard

theorem generated_multiplier (c : Config) :
    (childConfig c).implementation = acceptedMultiplier (multiplierImplementation c.multType) := by
  by_cases h2 : c.multType = 2
  · simp [childConfig, childImplementation, multiplierImplementation, acceptedMultiplier, h2]
  · by_cases h1 : c.multType = 1
    · simp [childConfig, childImplementation, multiplierImplementation, acceptedMultiplier, h2, h1]
    · simp [childConfig, childImplementation, multiplierImplementation, acceptedMultiplier, h2, h1]

def period (c : Config) : Nat := c.nAnts * c.accLen
def threshold (c : Config) : Nat := c.antSep * c.accLen
def counterWidth (c : Config) : Nat := Cmac.bitGrowth c.nAnts + Cmac.bitGrowth c.accLen
def inputWidth (c : Config) : Nat := (c.nBits + c.nBits) + (c.nBits + c.nBits)
def useBram (c : Config) : Bool := usesBram c.useBramDelay

def Legal (c : Config) : Prop :=
  0 < c.nAnts ∧ DualPolCmac.Legal (childConfig c) ∧
  0 < counterWidth c ∧ period c ≤ 2 ^ counterWidth c ∧
  threshold c < 2 ^ counterWidth c ∧
  2 ≤ c.accLen ∧
  (useBram c = true → 1 ≤ c.bramLatency ∧ c.bramLatency + 1 < (c.accLen : Int) ∧
    c.accLen ≤ 2 ^ 53) ∧
  period c ≤ 2 ^ 53 ∧ threshold c ≤ 2 ^ 53 ∧
  c.nAnts ≤ 2 ^ 48 ∧ c.accLen ≤ 2 ^ 48

instance instDecidableLegal (c : Config) : Decidable (Legal c) := by unfold Legal; infer_instance

def ofRaw (r : RawConfig) : Config :=
  ⟨r.nAnts.toNat, r.antSep.toNat, r.nBits.toNat, r.accLen.toNat,
    r.addLatency.toNat, r.multLatency.toNat, r.bramLatency, r.multType, r.useBramDelay⟩

def toRaw (c : Config) : RawConfig :=
  ⟨c.nAnts, c.antSep, c.nBits, c.accLen, c.addLatency, c.multLatency,
    c.bramLatency, c.multType, c.useBramDelay⟩

/-- Classification of resolved integral inputs. Parent validation precedes
vendor-domain boundaries (including unsigned constant fit and counter width).
The two nonpositive-width outcomes share casper:tapBitWidth upstream. -/
inductive Resolution where
  | nonpositiveAntennas | nonpositiveLength | emptyChild | negativeWidth
  | oneSampleAccumulation
  | negativeLatency | zeroProductLatency | negativeSeparation
  | bramSourceRejection | vendorDomainBoundary | resolved (config : Config)
  deriving DecidableEq

def resolve (r : RawConfig) : Resolution :=
  if r.addLatency < 0 ∨ r.multLatency < 0 then .negativeLatency
  else if r.addLatency + r.multLatency = 0 then .zeroProductLatency
  else if r.nBits = 0 then .emptyChild
  else if r.nBits < 0 then .negativeWidth
  else if r.nAnts ≤ 0 then .nonpositiveAntennas
  else if r.accLen ≤ 0 then .nonpositiveLength
  else if r.accLen = 1 then .oneSampleAccumulation
  else if usesBram r.useBramDelay = true ∧
    (r.bramLatency < 1 ∨ r.accLen ≤ r.bramLatency + 1) then .bramSourceRejection
  else if r.antSep < 0 then .negativeSeparation
  else if Legal (ofRaw r) then .resolved (ofRaw r) else .vendorDomainBoundary

theorem configuration_coverage (r : RawConfig) :
    resolve r = .nonpositiveAntennas ∨ resolve r = .nonpositiveLength ∨
    resolve r = .oneSampleAccumulation ∨
    resolve r = .emptyChild ∨ resolve r = .negativeWidth ∨
    resolve r = .negativeLatency ∨ resolve r = .zeroProductLatency ∨
    resolve r = .negativeSeparation ∨ resolve r = .bramSourceRejection ∨
    resolve r = .vendorDomainBoundary ∨ ∃ c, resolve r = .resolved c := by
  cases h : resolve r <;> simp [h]

theorem raw_roundtrip (c : Config) : ofRaw (toRaw c) = c := by cases c; rfl

theorem child_legal (c : Config) (h : Legal c) : DualPolCmac.Legal (childConfig c) := h.2.1

theorem length_positive (c : Config) (h : Legal c) : 0 < c.accLen := h.2.1.1

theorem period_positive (c : Config) (h : Legal c) : 0 < period c :=
  Nat.mul_pos h.1 (length_positive c h)

theorem delay_legal (c : Config) (h : Legal c) :
    useBram c = true → c.bramLatency.toNat + 1 < c.accLen := by
  intro hb
  have hbr := h.2.2.2.2.2.2.1 hb
  omega

theorem delay_bram_latency (c : Config) (h : Legal c) :
    useBram c = true → 1 ≤ c.bramLatency.toNat := by
  intro hb
  have hbr := h.2.2.2.2.2.2.1 hb
  omega

theorem delay_bram_length_limit (c : Config) (h : Legal c) :
    useBram c = true → c.accLen ≤ 2 ^ 53 := by
  intro hb
  exact (h.2.2.2.2.2.2.1 hb).2.2

theorem legal_config_resolves (c : Config) (h : Legal c) : resolve (toRaw c) = .resolved c := by
  have hn := h.1
  have hl := h.2.1
  have hb := h.2.2.2.2.2.2.1
  have hn2 : 2 ≤ c.accLen := h.2.2.2.2.2.1
  have ha : ¬((c.nAnts : Int) ≤ 0) := by omega
  have hp : ¬((c.accLen : Int) ≤ 0) := by have hh : 0 < c.accLen := hl.1; omega
  have hw : ¬((c.nBits : Int) = 0) := by have hh : 0 < c.nBits := hl.2.1; omega
  have hw' : ¬((c.nBits : Int) < 0) := by omega
  have hd : ¬((c.addLatency : Int) < 0 ∨ (c.multLatency : Int) < 0) := by omega
  have hz : ¬((c.addLatency : Int) + c.multLatency = 0) := by
    have hh := hl.2.2.1
    simp only [DualPolCmac.latency, childConfig] at hh
    omega
  have hs : ¬((c.antSep : Int) < 0) := by omega
  have ho : ¬((c.accLen : Int) = 1) := by omega
  have hr : ¬(usesBram c.useBramDelay = true ∧
      (c.bramLatency < 1 ∨ (c.accLen : Int) ≤ c.bramLatency + 1)) := by
    intro hh
    have := hb hh.1
    omega
  simp only [resolve, toRaw, ha, hp, hw, hw', hd, hz, hs, ho, hr, ite_false]
  change (if Legal (ofRaw (toRaw c)) then Resolution.resolved (ofRaw (toRaw c))
    else Resolution.vendorDomainBoundary) = _
  rw [raw_roundtrip]
  simp [h]

theorem resolved_is_legal (r : RawConfig) (c : Config) (h : resolve r = .resolved c) : Legal c := by
  unfold resolve at h
  repeat' first | split at h | contradiction
  all_goals cases h; assumption


/-- Exact fixed-source parent guards, before same_state or any child redraw. -/
def validateResolved (r : RawConfig) : Except String RawConfig :=
  if r.addLatency < 0 ∨ r.multLatency < 0 ∨ r.addLatency + r.multLatency < 1 then
    .error "casper:cmacLatency"
  else if r.nBits < 1 then .error "casper:tapBitWidth"
  else if r.nAnts < 1 then .error "casper:baselineTapAntennaCount"
  else if r.accLen < 2 then .error "casper:baselineTapAccumulationLength"
  else if usesBram r.useBramDelay = true ∧
      (r.bramLatency < 1 ∨ r.accLen ≤ r.bramLatency + 1) then
    .error "casper:tapBramDelayLength"
  else .ok r

def SourceLegal (r : RawConfig) : Prop :=
  0 ≤ r.addLatency ∧ 0 ≤ r.multLatency ∧ 1 ≤ r.addLatency + r.multLatency ∧
  1 ≤ r.nBits ∧ 1 ≤ r.nAnts ∧ 2 ≤ r.accLen ∧
  (usesBram r.useBramDelay = true → 1 ≤ r.bramLatency ∧ r.bramLatency + 1 < r.accLen)

/-- All source-legal configurations, without choosing numerical examples. -/
theorem validation_success_iff (r : RawConfig) :
    validateResolved r = .ok r ↔ SourceLegal r := by
  simp only [validateResolved, SourceLegal]
  split <;> rename_i hlat
  · simp only [reduceCtorEq, false_iff]
    omega
  · split <;> rename_i hwidth
    · simp only [reduceCtorEq, false_iff]; omega
    · split <;> rename_i hants
      · simp only [reduceCtorEq, false_iff]; omega
      · split <;> rename_i hlength
        · simp only [reduceCtorEq, false_iff]; omega
        · split <;> rename_i hbram
          · simp only [reduceCtorEq, false_iff]
            intro h
            have hb := h.2.2.2.2.2.2 hbram.1
            omega
          · simp only [true_iff]
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
            intro hb
            have hh : ¬(r.bramLatency < 1 ∨ r.accLen ≤ r.bramLatency + 1) := by
              intro he; exact hbram ⟨hb, he⟩
            omega

/-- CASPER-193: both zero latencies always fail before construction or cache reuse. -/
theorem zero_latency_rejected (r : RawConfig) (hz : r.addLatency + r.multLatency = 0) :
    validateResolved r = .error "casper:cmacLatency" := by
  simp [validateResolved, show r.addLatency + r.multLatency < 1 by omega]

/-- CASPER-193: validated scalar parameters produce a nonnegative, exact integer
CMAC sync delay; natural subtraction cannot hide a negative source expression. -/
theorem validated_sync_delay_nonnegative (r : RawConfig)
    (h : validateResolved r = .ok r) :
    0 ≤ r.addLatency + r.multLatency - 1 ∧
    (r.addLatency + r.multLatency - 1).toNat + 1 =
      r.addLatency.toNat + r.multLatency.toNat := by
  have hh := (validation_success_iff r).1 h
  have ha := hh.1
  have hm := hh.2.1
  have hs := hh.2.2.1
  omega

theorem legal_source_validation (c : Config) (h : Legal c) :
    validateResolved (toRaw c) = .ok (toRaw c) := by
  apply (validation_success_iff _).2
  have hl := (child_legal c h).2.2
  have hn := h.1
  have hw := (child_legal c h).2.1
  have hlen := h.2.2.2.2.2.1
  have hb := h.2.2.2.2.2.2.1
  simp only [DualPolCmac.latency, childConfig] at hl hw
  refine ⟨by simp [toRaw], by simp [toRaw], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [toRaw]; omega
  · simp only [toRaw]; omega
  · simp only [toRaw]; omega
  · simp only [toRaw]; omega
  · intro huse
    exact ⟨(hb huse).1, (hb huse).2.1⟩

/-- The parent's child configuration satisfies the already resealed caller guard. -/
theorem child_caller_guard (c : Config) (h : Legal c) :
    DualPolCmac.callerResolve (DualPolCmac.rawOfConfig (childConfig c)) =
      .ok (.resolved (childConfig c)) :=
  DualPolCmac.caller_legal (childConfig c) (child_legal c h)

theorem child_sync_delay_nonnegative (c : Config) (h : Legal c) :
    0 ≤ (c.addLatency : Int) + c.multLatency - 1 ∧
    (c.addLatency : Int) + c.multLatency - 1 =
      (DualPolCmac.latency (childConfig c) - 1 : Nat) :=
  DualPolCmac.caller_sync_delay_nonneg _ _ (child_caller_guard c h)


/-- Results of the fixed initializer's source-level cache and child inspections.
Helper execution is checked externally; these booleans do not assume a correct
public output or an execution-equivalence theorem. -/
structure CacheObservation where
  managedChildren : Bool
  sameState : Bool
  constantParameters : Bool
  counterParameters : Bool
  countLimited : Bool
  countUp : Bool
  compatibleCmac : Bool
  cmacParameters : Bool
  cmacPorts : Bool
  cmacWires : Bool
  baselineBranches : Bool
  delayWiresAndParameters : Bool
  deriving DecidableEq

def preliminaryCacheIntact (o : CacheObservation) : Bool :=
  o.sameState && o.constantParameters && o.counterParameters && o.countLimited &&
    o.countUp && o.compatibleCmac && o.cmacParameters

def cachedGraphIntact (o : CacheObservation) : Bool :=
  o.cmacWires && o.baselineBranches && o.delayWiresAndParameters

inductive InitializationAction where
  | reuse | redraw
  deriving DecidableEq

/-- After the redraw guard has entered and mask resolution has succeeded,
validation precedes the managed-child check and both cache decisions. -/
def initializationAction (r : RawConfig) (o : CacheObservation) :
    Except String InitializationAction :=
  match validateResolved r with
  | .error message => .error message
  | .ok _ =>
      if !o.managedChildren then .error "casper:tapMissingBlock"
      else if preliminaryCacheIntact o then
        if !o.cmacPorts then .error "casper:cmacPorts"
        else if cachedGraphIntact o then .ok .reuse else .ok .redraw
      else .ok .redraw

/-- Even a matching cached drawing cannot bypass the repaired latency guard. -/
theorem cache_cannot_bypass_latency_guard (r : RawConfig) (o : CacheObservation)
    (hz : r.addLatency + r.multLatency = 0) :
    initializationAction r o = .error "casper:cmacLatency" := by
  simp [initializationAction, zero_latency_rejected r hz]

/-- Successful validation preserves the resolved values exactly. -/
theorem validation_preserves_config (r value : RawConfig)
    (h : validateResolved r = .ok value) : value = r := by
  unfold validateResolved at h
  repeat' first | split at h | contradiction
  all_goals cases h; rfl

theorem reuse_requires_intact_children (r : RawConfig) (o : CacheObservation)
    (reuse : initializationAction r o = .ok .reuse) :
    SourceLegal r ∧ o.managedChildren = true ∧ preliminaryCacheIntact o = true ∧
      o.cmacPorts = true ∧ cachedGraphIntact o = true := by
  cases hv : validateResolved r with
  | error message => simp [initializationAction, hv] at reuse
  | ok value =>
    have same := validation_preserves_config r value hv
    subst value
    have hsource := (validation_success_iff r).1 hv
    cases hm : o.managedChildren <;>
      cases hp : preliminaryCacheIntact o <;>
      cases hports : o.cmacPorts <;>
      cases hg : cachedGraphIntact o <;>
      simp_all [initializationAction]

inductive ChildAction where
  | reuse | create | replace
  deriving DecidableEq

/-- CMAC creation/replacement depends on child identity, not on the parent's
same_state result. Compatible custom implementations retain their own identity. -/
def cmacAction (present compatible : Bool) : ChildAction :=
  if !present then .create else if !compatible then .replace else .reuse

/-- Delay inspection is independent of CMAC/parent cache state. A legacy BRAM
can remain only after its own configuration/ports pass the post-update check. -/
def delayAction (present modernCompatible retainedLegacyBram : Bool) : ChildAction :=
  if retainedLegacyBram then .reuse
  else if !present then .create else if !modernCompatible then .replace else .reuse

theorem cmac_incompatible_replaced : cmacAction true false = .replace := rfl

theorem missing_cmac_created (compatible : Bool) : cmacAction false compatible = .create := by
  simp [cmacAction]

theorem incompatible_delay_replaced : delayAction true false false = .replace := rfl

/-- Even when CMAC reuse succeeds, an incompatible delay must be replaced. -/
theorem child_cache_lifecycles_independent :
    cmacAction true true = .reuse ∧ delayAction true false false = .replace ∧
    cmacAction true false = .replace ∧ delayAction true true false = .reuse := by decide

abbrev Word (c : Config) := BitVec (inputWidth c)

structure Input (c : Config) where
  aDel : Word c
  aNdel : Word c
  aEnd : Word c
  accIn : BitVec (DualPolCmac.quadWidth (DualPolCmac.chainWordWidth (childConfig c)))
  validIn : Bool
  rst : Bool
  sync1 : Option HW.TV
  deriving DecidableEq

structure Registers (c : Config) where
  delayed : Word c
  nonDelayed : Word c
  endData : Word c
  selected : Word c
  reset : Bool
  deriving DecidableEq

structure FrontState (c : Config) where
  count : Nat
  registers : Registers c
  deriving DecidableEq

structure Startup (c : Config) where
  registers : Registers c
  child : DualPolCmac.Startup (childConfig c)

structure Output (c : Config) where
  aDelOut : Word c
  aNdelOut : Word c
  aEndOut : Word c
  accOut : BitVec (DualPolCmac.quadWidth (DualPolCmac.resultWordWidth (childConfig c)))
  validOut : Bool
  rstOut : Bool
  syncOut : Option HW.TV
  deriving DecidableEq

/-- Count-limited primitive: synchronous reset has priority over increment/wrap. -/
def countStep (n q : Nat) (reset : Bool) : Nat :=
  if reset then 0 else if q + 1 < n then q + 1 else 0

def count (n : Nat) (reset : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countStep n (count n reset t) (reset t)

/-- Independent reset-epoch age. It has no modulo counter or maximum count. -/
def age (reset : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else age reset t + 1

theorem countStep_mod (n a : Nat) (hn : 0 < n) (reset : Bool) :
    countStep n (a % n) reset = (if reset then 0 else a + 1) % n := by
  cases reset with
  | true => simp [countStep]
  | false =>
    have ha := Nat.mod_lt a hn
    have hm : (a + 1) % n = (a % n + 1) % n := by simp [Nat.add_mod]
    simp only [countStep, Bool.false_eq_true, ↓reduceIte]
    rw [hm]
    by_cases h : a % n + 1 < n
    · simp [h, Nat.mod_eq_of_lt h]
    · have he : a % n + 1 = n := by omega
      simp [h, he]

theorem count_specification (n : Nat) (hn : 0 < n) (reset : Nat → Bool) (t : Nat) :
    count n reset t = age reset t % n := by
  induction t with
  | zero => simp [count, age]
  | succ t ih => rw [count, ih, countStep_mod n _ hn, age]

theorem count_bound (n : Nat) (hn : 0 < n) (reset : Nat → Bool) (t : Nat) :
    count n reset t < n := by rw [count_specification n hn]; exact Nat.mod_lt _ hn

/-- A successful initializer keeps the public node identities and resolves the
CMAC, comparator, counter and replacement-delay parameters numerically. -/
def generatedNode (c : Config) (n : SourceNode) : SourceNode :=
  ⟨n.sid, n.kind, n.name,
    if n.sid = "2:17" then replacementDelaySource c.useBramDelay
    else if n.sid = "2:30" then "casper_library_correlator/dual_pol_cmac" else n.source,
    if n.sid = "2:17" then
      if useBram c then
        [("DelayLen", toString c.accLen), ("bram_latency", toString c.bramLatency), ("async", "off")]
      else [("DelayLen", toString c.accLen), ("async", "off")]
    else if n.sid = "2:30" then
      [("acc_len", toString c.accLen), ("n_bits_in", toString c.nBits),
       ("bin_pt_in", toString ((c.nBits : Int) - 1)),
       ("mult_latency", toString c.multLatency), ("add_latency", toString c.addLatency),
       ("multiplier_implementation", if c.multType = 2 then "standard core"
         else if c.multType = 1 then "embedded multiplier core" else "behavioral HDL")]
    else if n.sid = "2:8" then
      n.parameters.map fun entry =>
        if entry.1 = "n_bits" then (entry.1, toString (counterWidth c))
        else if entry.1 = "const" then (entry.1, toString (threshold c)) else entry
    else if n.sid = "2:10" then
      n.parameters.map fun entry =>
        if entry.1 = "n_bits" then (entry.1, toString (counterWidth c))
        else if entry.1 = "cnt_to" then (entry.1, toString (period c - 1)) else entry
    else n.parameters⟩

/-- The successful generated graph; its topology is independent of the selected
multiplier and delay implementations, whose internals are accepted child models. -/
def generatedNodes (c : Config) : List SourceNode := sourceNodes.map (generatedNode c)

def generatedWires : List SourceWire := sourceWires

/-- Actual immediate-node port arities. There are no optional parent ports. -/
def nodeInputArity (n : SourceNode) : Nat :=
  if n.kind = "Inport" ∨ n.sid = "2:8" then 0
  else if n.sid = "2:30" then 5
  else if n.sid = "2:15" then 3
  else if n.sid = "2:16" then 2 else 1

def nodeOutputArity (n : SourceNode) : Nat :=
  if n.kind = "Outport" then 0 else if n.sid = "2:30" then 2 else 1

def nodeEndpoints (n : SourceNode) (isInput : Bool) : List String :=
  (List.range (if isInput then nodeInputArity n else nodeOutputArity n)).map
    fun k => n.sid ++ (if isInput then "#in:" else "#out:") ++ toString (k + 1)

def endpointPresent (nodes : List SourceNode) (endpoint : String) (isInput : Bool) : Bool :=
  nodes.any fun n => (nodeEndpoints n isInput).contains endpoint

def incomingWires (endpoint : String) : List SourceWire :=
  generatedWires.filter fun wire => wire.destination == endpoint

/-- Actual graph-driver lookup connects source wiring with execution. -/
def driver (endpoint : String) : String :=
  ((generatedWires.find? (fun wire => wire.destination == endpoint)).map SourceWire.source).getD ""

/-- Owner identity of a checked port endpoint; endpoint existence separately
proves that the port number and direction are valid for that owner. -/
def endpointOwner (endpoint : String) : String :=
  String.ofList (endpoint.toList.takeWhile (fun character => character != '#'))

/-- Concrete paths from public inputs to each public output. A path crosses a
node only between its actual input and output ports. The CMAC and replacement
delay cross their separately verified child boundary. -/
def publicRoute (sid : String) : List SourceWire :=
  if sid = "2:19" then
    [⟨"2:1#out:1", "2:17#in:1"⟩, ⟨"2:17#out:1", "2:12#in:1"⟩,
     ⟨"2:12#out:1", "2:19#in:1"⟩]
  else if sid = "2:20" then
    [⟨"2:2#out:1", "2:13#in:1"⟩, ⟨"2:13#out:1", "2:20#in:1"⟩]
  else if sid = "2:21" then
    [⟨"2:3#out:1", "2:14#in:1"⟩, ⟨"2:14#out:1", "2:21#in:1"⟩]
  else if sid = "2:22" then
    [⟨"2:1#out:1", "2:17#in:1"⟩, ⟨"2:17#out:1", "2:12#in:1"⟩,
     ⟨"2:12#out:1", "2:30#in:1"⟩, ⟨"2:30#out:1", "2:22#in:1"⟩]
  else if sid = "2:23" then
    [⟨"2:5#out:1", "2:30#in:5"⟩, ⟨"2:30#out:2", "2:23#in:1"⟩]
  else if sid = "2:24" then
    [⟨"2:6#out:1", "2:11#in:1"⟩, ⟨"2:11#out:1", "2:24#in:1"⟩]
  else if sid = "2:25" then [⟨"2:7#out:1", "2:25#in:1"⟩]
  else []

def routeFirst (route : List SourceWire) : SourceWire :=
  route.head?.getD ⟨"", ""⟩

def routeLast (route : List SourceWire) : SourceWire :=
  route.getLast?.getD ⟨"", ""⟩

/-- A nonempty live path, including its first public input and its concrete
last driver. Every edge is present, every endpoint has a declared owner/port,
and consecutive edges cross the same internal node. -/
def GraphRouteCovers (nodes : List SourceNode) (port : SourcePort) (route : List SourceWire) : Prop :=
  route ≠ [] ∧
  (∀ wire ∈ route, wire ∈ generatedWires ∧
    endpointPresent nodes wire.source false = true ∧
    endpointPresent nodes wire.destination true = true) ∧
  (∀ pair ∈ route.zip (route.drop 1),
    endpointOwner pair.1.destination = endpointOwner pair.2.source) ∧
  endpointOwner (routeFirst route).source ∈ inputPorts.map SourcePort.sid ∧
  (routeLast route).destination = port.sid ++ "#in:1" ∧
  driver (routeLast route).destination = (routeLast route).source ∧
  (routeLast route).source ≠ ""

instance instDecidableGraphRouteCovers (nodes : List SourceNode) (port : SourcePort)
    (route : List SourceWire) : Decidable (GraphRouteCovers nodes port route) := by
  unfold GraphRouteCovers
  infer_instance

def RouteCovers (c : Config) (port : SourcePort) (route : List SourceWire) : Prop :=
  GraphRouteCovers (generatedNodes c) port route

instance instDecidableRouteCovers (c : Config) (port : SourcePort) (route : List SourceWire) :
    Decidable (RouteCovers c port route) := by unfold RouteCovers GraphRouteCovers; infer_instance

/-- Endpoint validity and a driver for every primitive input in a concrete
accepted child netlist. Input arities include public output primitives. -/
def primitiveGraphComplete {ι : Type} [DecidableEq ι] (graph : HW.Netlist ι) : Bool :=
  graph.wires.all (fun wire =>
    graph.blocks.any (fun node => decide (node.1 = wire.src) && decide (0 < wire.sp) &&
      decide (wire.sp ≤ node.2.outPorts)) &&
    graph.blocks.any (fun node => decide (node.1 = wire.dst) && decide (0 < wire.dp) &&
      decide (wire.dp ≤ node.2.arity))) &&
  graph.blocks.all (fun node => (List.range node.2.arity).all
    (fun port => (graph.driver node.1 (port + 1)).isSome))

/-- Full node/port/driver check for each represented layer of the accepted CMAC. -/
def cmacLayerComplete (nodes : List Cmac.Source.Node) (wires : List Cmac.Source.Wire) : Bool :=
  wires.all (fun wire =>
    nodes.any (fun node => node.sid == wire.src.sid && decide (0 < wire.src.port) &&
      decide (wire.src.port ≤ node.outputs)) &&
    nodes.any (fun node => node.sid == wire.dst.sid && decide (0 < wire.dst.port) &&
      decide (wire.dst.port ≤ node.inputs))) &&
  nodes.all (fun node => (List.range node.inputs).all (fun port =>
    (Cmac.Source.incoming wires (Cmac.Source.endpoint node.sid (port + 1))).length == 1))

mutual
/-- Descend through every source drawing, including converters, multipliers,
replication/packing graphs and both scalar accumulator/mux circuits. -/
def cmacDrawingComplete (drawing : Cmac.Source.Drawing) : Bool :=
  match drawing with
  | ⟨_, nodes, wires, _, _, children⟩ =>
      cmacLayerComplete nodes wires && cmacChildrenComplete children

def cmacChildrenComplete : List (Nat × Cmac.Source.Drawing) → Bool
  | [] => true
  | (_, drawing) :: rest => cmacDrawingComplete drawing && cmacChildrenComplete rest
end

/-- The dual-polarization wrapper has its own slices, mux/concat routing and
sideband outputs in addition to its four individually bridged CMAC children. -/
def dualPolGraphComplete : Bool :=
  DualPolCmac.Source.parentWires.all (fun wire =>
    DualPolCmac.Source.endpointExists DualPolCmac.Source.parentNodes wire.src false &&
    DualPolCmac.Source.endpointExists DualPolCmac.Source.parentNodes wire.dst true) &&
  DualPolCmac.Source.parentNodes.all (fun node => (List.range node.inputs).all (fun port =>
    (DualPolCmac.Source.incoming DualPolCmac.Source.parentWires
      (DualPolCmac.Source.endpoint node.sid (port + 1))).length == 1))

/-- Typed source input endpoint reader. -/
def inputData (c : Config) (x : Input c) (endpoint : String) : Word c :=
  if endpoint = "2:1#out:1" then x.aDel
  else if endpoint = "2:2#out:1" then x.aNdel
  else if endpoint = "2:3#out:1" then x.aEnd else 0

def delayedInput (c : Config) (input : Nat → Input c) (t : Nat) : Word c :=
  Delay.word (useBram c) c.accLen c.bramLatency.toNat (inputWidth c)
    (fun k => inputData c (input k) (driver "2:17#in:1")) t

def pastInput (c : Config) (input : Nat → Input c) (t : Nat) : Word c :=
  if t < c.accLen then 0 else (input (t - c.accLen)).aDel

def frontStep (c : Config) (s : FrontState c) (x : Input c) (delayed : Word c) : FrontState c :=
  ⟨countStep (period c) s.count x.rst,
    ⟨delayed, x.aNdel, x.aEnd, if s.count < threshold c then x.aEnd else x.aNdel, x.rst⟩⟩

/-- The comparator and zero-latency one-bit conversion feed Mux select. -/
def wiredSelector (c : Config) (s : FrontState c) : Bool :=
  if driver "2:15#in:1" = "2:9#out:1" ∧
      driver "2:9#in:1" = "2:16#out:1" ∧
      driver "2:16#in:1" = "2:10#out:1" ∧
      driver "2:16#in:2" = "2:8#out:1"
  then decide (s.count < threshold c) else false

def wiredFrontStep (c : Config) (s : FrontState c) (x : Input c) (delayed : Word c) : FrontState c :=
  ⟨countStep (period c) s.count
      (if driver "2:10#in:1" = "2:6#out:1" then x.rst else false),
    ⟨if driver "2:12#in:1" = "2:17#out:1" then delayed else 0,
      inputData c x (driver "2:13#in:1"), inputData c x (driver "2:14#in:1"),
      if wiredSelector c s then inputData c x (driver "2:15#in:3")
        else inputData c x (driver "2:15#in:2"),
      if driver "2:11#in:1" = "2:6#out:1" then x.rst else false⟩⟩



def frontRun (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → FrontState c
  | 0 => ⟨0, initial.registers⟩
  | t + 1 => wiredFrontStep c (frontRun c initial input t) (input t) (delayedInput c input t)

def componentRegisters (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Registers c
  | 0 => initial.registers
  | t + 1 => ⟨delayedInput c input t, (input t).aNdel, (input t).aEnd,
      if count (period c) (fun k => (input k).rst) t < threshold c
        then (input t).aEnd else (input t).aNdel, (input t).rst⟩



/-- Closed history specification: no call to frontRun, count, delay execution,
or the accepted child's execution. -/
def specifiedRegisters (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Registers c
  | 0 => initial.registers
  | t + 1 => ⟨pastInput c input t, (input t).aNdel, (input t).aEnd,
      if age (fun k => (input k).rst) t % period c < threshold c
        then (input t).aEnd else (input t).aNdel, (input t).rst⟩

def frontSpecification (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : FrontState c :=
  ⟨age (fun k => (input k).rst) t % period c, specifiedRegisters c initial input t⟩



def childInput (c : Config) (s : FrontState c) (x : Input c) : DualPolCmac.Input (childConfig c) :=
  ⟨s.registers.delayed, s.registers.selected, x.accIn, s.registers.reset, x.validIn⟩

def actualChildTrace (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → DualPolCmac.Input (childConfig c) :=
  fun t => childInput c (frontRun c initial input t) (input t)

def specifiedChildTrace (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → DualPolCmac.Input (childConfig c) :=
  fun t => childInput c (frontSpecification c initial input t) (input t)



def dataSignal (c : Config) (s : FrontState c) (endpoint : String) : Word c :=
  if endpoint = "2:12#out:1" then s.registers.delayed
  else if endpoint = "2:15#out:1" then s.registers.selected
  else if endpoint = "2:13#out:1" then s.registers.nonDelayed
  else if endpoint = "2:14#out:1" then s.registers.endData else 0

def wiredChildInput (c : Config) (s : FrontState c) (x : Input c) : DualPolCmac.Input (childConfig c) :=
  ⟨dataSignal c s (driver "2:30#in:1"), dataSignal c s (driver "2:30#in:2"),
    if driver "2:30#in:3" = "2:4#out:1" then x.accIn else 0,
    if driver "2:30#in:4" = "2:11#out:1" then s.registers.reset else false,
    if driver "2:30#in:5" = "2:5#out:1" then x.validIn else false⟩



def wiredChildTrace (c : Config) (initial : Startup c) (input : Nat → Input c) :=
  fun t => wiredChildInput c (frontRun c initial input t) (input t)



def assemble (c : Config) (r : Registers c) (out : DualPolCmac.Output (childConfig c)) (sync : Option HW.TV) : Output c :=
  ⟨r.delayed, r.nonDelayed, r.endData, out.accOut, out.validOut, r.reset, sync⟩


/-- Read public output drivers from the checked wiring table. -/
def wiredAssemble (c : Config) (s : FrontState c)
    (out : DualPolCmac.Output (childConfig c)) (x : Input c) : Output c :=
  ⟨dataSignal c s (driver "2:19#in:1"), dataSignal c s (driver "2:20#in:1"),
    dataSignal c s (driver "2:21#in:1"),
    if driver "2:22#in:1" = "2:30#out:1" then out.accOut else 0,
    if driver "2:23#in:1" = "2:30#out:2" then out.validOut else false,
    if driver "2:24#in:1" = "2:11#out:1" then s.registers.reset else false,
    if driver "2:25#in:1" = "2:7#out:1" then x.sync1 else none⟩



def execute (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  wiredAssemble c (frontRun c initial input t)
    (DualPolCmac.executeWired (childConfig c) initial.child (wiredChildTrace c initial input) t)
    (input t)

/-- Full represented state: the front counter/register recurrence and the four
accepted concrete child accumulator/mux circuits. The delay module separately
proves the actual generated RAM/SLR interpreter and memory state. -/
def childState (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :=
  DualPolCmac.runWired (childConfig c) initial.child (wiredChildTrace c initial input) t

def specifiedChildOutput (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → DualPolCmac.Output (childConfig c)
  | 0 => DualPolCmac.collect (childConfig c) (fun lane => (initial.child lane).mux1)
  | 1 => DualPolCmac.collect (childConfig c) (fun lane => (initial.child lane).mux0)
  | t + 2 => DualPolCmac.specification (childConfig c) initial.child (specifiedChildTrace c initial input) t

def specification (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  assemble c (specifiedRegisters c initial input t) (specifiedChildOutput c initial input t) (input t).sync1

end CasperLean.BaselineTap

