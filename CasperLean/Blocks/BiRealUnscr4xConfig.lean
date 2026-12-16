import CasperLean.Blocks.HilbertFamily
import CasperLean.Blocks.HilbertFamilyResolved
import CasperLean.Blocks.ReorderFamilyConfig
import CasperLean.Blocks.MirrorSpectrumFullConfig

/-! Resolved scalar frontend and exact child parameter forwarding for the
fresh bi_real_unscr_4x drawing. Raw expression evaluation, callback scheduling,
and unspecified vendor defaults are separate source correspondence boundaries. -/
namespace Casper.BiRealUnscr4x


def sourcePin : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def catalogEntry : String := "casper_library_ffts_internal/bi_real_unscr_4x"

structure RawConfig where
  nInputs : Int := 0
  fftSize : Int := 3
  nBits : Int := 18
  binPt : Int := 17
  floatingPoint : Int := 0
  floatType : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  addLatency : Int := 1
  convLatency : Int := 1
  bramLatency : Int := 2
  bramMap : String := "off"
  bramDelays : String := "off"
  dsp48Adders : String := "off"
  async : String := "off"
  cached : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq, Repr

def maskDefaults : RawConfig := {}
/-- Numeric representative; the source fallback contains the strings off/single. -/
def numericFallback : RawConfig := { nInputs := 1 }
def asynchronous (r : RawConfig) : Bool := r.async == "on"
def normalizedExp (r : RawConfig) : Int := if r.floatType = 2 then r.expWidth else 8
def normalizedFrac (r : RawConfig) : Int := if r.floatType = 2 then r.fracWidth else 24
def effectiveWidth (r : RawConfig) : Int :=
  if r.floatingPoint = 1 then normalizedExp r + normalizedFrac r else r.nBits
def effectivePoint (r : RawConfig) : Int :=
  if r.floatingPoint = 1 then 0 else r.binPt
def halfSize (r : RawConfig) : Nat := 2 ^ (r.fftSize.toNat - 1)
def mapLatency (r : RawConfig) : Nat := if r.bramMap = "on" then 3 else 1
def packedWidth (r : RawConfig) : Int := 2 * r.nInputs * effectiveWidth r
def fanoutLatency (r : RawConfig) : Nat :=
  (r.fftSize + (CasperLean.MirrorSpectrumFull.ceilLog2 (packedWidth r).toNat : Int) - 15).toNat
def requestedBram (r : RawConfig) : Bool := r.bramDelays == "on"
/-- Automatic BRAM placement falls back to SRLs when the read-before-write ring
has fewer than two addresses, while forced BRAM is validated before drawing. -/
def usesBram (r : RawConfig) : Bool :=
  (requestedBram r || decide (52 < halfSize r)) &&
    decide (1 ≤ r.bramLatency ∧ r.bramLatency + 1 < (halfSize r : Int))
def delayBramLatency (r : RawConfig) : Int := r.bramLatency
def hilbertLatency (r : RawConfig) : Int :=
  r.addLatency + if r.floatingPoint = 1 then 0 else r.convLatency
/-- The normalized floating selector controls both arithmetic and sync. -/
def syncPipelineLatency (r : RawConfig) : Int :=
  hilbertLatency r + 1 + if asynchronous r then 1 else 0

/-- Low-bit reversal, expressed independently of MATLAB floating arithmetic. -/
def reverseBits : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x => (x % 2) * 2 ^ b + reverseBits b (x / 2)

inductive MapKind where
  | even | odd | output
  deriving DecidableEq, Repr

def permutation (r : RawConfig) (kind : MapKind) : List Int :=
  (List.range (halfSize r)).map fun k =>
    match kind with
    | .even => (reverseBits (r.fftSize.toNat - 1) k : Int)
    | .odd => (reverseBits (r.fftSize.toNat - 1) (halfSize r - 1 - k) : Int)
    | .output => (halfSize r - 1 - k : Nat)

/-- Order-two reorder omits one clock in its input pipeline. The parent adds
that clock only to an order-two branch whose peer does not have order two. -/
def orderTwo (r : RawConfig) (kind : MapKind) : Bool :=
  Casper.ReorderFamily.computeOrder (permutation r kind) == .found 2

def branchMapLatency (r : RawConfig) (kind : MapKind) : Nat :=
  mapLatency r + match kind with
    | .even => if orderTwo r .even && !orderTwo r .odd then 1 else 0
    | .odd => if orderTwo r .odd && !orderTwo r .even then 1 else 0
    | .output => 0

def reorderRaw (r : RawConfig) (kind : MapKind) : Casper.ReorderFamily.RawConfig :=
  { map := permutation r kind, nBits := packedWidth r,
    mapLatency := branchMapLatency r kind, bramLatency := r.bramLatency,
    fanoutLatency := fanoutLatency r,
    nInputs := if kind = .output then 4 else 1,
    doubleBuffer := 0, softwareControlled := false, bramMap := r.bramMap == "on" }

def hilbertRaw (r : RawConfig) : Casper.Blocks.HilbertFamily.Parameters :=
  { nInputs := r.nInputs, bitWidth := effectiveWidth r, binaryPoint := effectivePoint r,
    floatingPoint := if r.floatingPoint = 1 then 1 else 0,
    floatType := if r.floatType = 2 then 2 else 1,
    expWidth := normalizedExp r, fracWidth := normalizedFrac r,
    addLatency := r.addLatency, convLatency := r.convLatency, misc := r.async }

/-- The fixed source forwards the resolved binary point once, after format
normalization; there is no duplicate key or quoted variable-name value. -/
def mirrorRaw (r : RawConfig) : CasperLean.MirrorSpectrumFull.RawConfig :=
  { nInputs := r.nInputs, fftSize := r.fftSize, inputBitwidth := effectiveWidth r,
    binPtIn := effectivePoint r, floatingPoint := if r.floatingPoint = 1 then 1 else 0,
    floatType := if r.floatType = 2 then 2 else 1, expWidth := normalizedExp r,
    fracWidth := normalizedFrac r,
    bramLatency := r.bramLatency + mapLatency r + 2 + fanoutLatency r,
    negateLatency := 0, negateMode := "logic", async := r.async }

inductive Boundary where
  | negativeFFT | negativeLanes | nonpositivePackedWidth | invalidAsync
  | negativeSyncPipeline | delayBramSourceError | delayBramMissingOutput
  | negativeDelayBramLatency | exactDelayRange | delegatedDomain
  | reorderEven (outcome : Casper.ReorderFamily.Resolution)
  | reorderOdd (outcome : Casper.ReorderFamily.Resolution)
  | hilbert (outcome : Casper.Blocks.HilbertFamily.Resolution)
  | mirror (outcome : Except CasperLean.MirrorSpectrumFull.ConfigError (Option CasperLean.MirrorSpectrumFull.Circuit))
  | reorderOutput (outcome : Casper.ReorderFamily.Resolution)
  deriving Repr

/-- Checks performed by the parent before the nonempty cache shortcut.
`validate_delay_bram` bounds the depth even when automatic placement falls back. -/
structure TimingDomain (r : RawConfig) : Prop where
  fftPositive : 0 < r.fftSize
  bramNonnegative : 0 ≤ r.bramLatency
  delayBound : (halfSize r : Int) ≤ 2^53
  forcedBram : r.bramDelays = "on" →
    1 ≤ r.bramLatency ∧ r.bramLatency + 1 < (halfSize r : Int)

instance (r : RawConfig) : Decidable (TimingDomain r) :=
  decidable_of_iff
    (0 < r.fftSize ∧ 0 ≤ r.bramLatency ∧ (halfSize r : Int) ≤ 2^53 ∧
      (r.bramDelays = "on" → 1 ≤ r.bramLatency ∧ r.bramLatency + 1 < (halfSize r : Int)))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
     fun h => ⟨h.fftPositive,h.bramNonnegative,h.delayBound,h.forcedBram⟩⟩

/-- Integer domains inherited from the freshly generated children. The four
component Hilbert bus is widest before the fixed-point saturation conversion.
Munge counts live Slice destinations, and each checked packed width is at most
MATLAB flintmax. Child resolvers additionally enforce their exact latency,
format, rounding, overflow and RAM-layout constraints. -/
structure ParentDomain (r : RawConfig) : Prop where
  timing : TimingDomain r
  lanesPositive : 0 < r.nInputs
  widthPositive : 0 < effectiveWidth r
  asyncValid : r.async = "on" ∨ r.async = "off"
  syncNonnegative : 0 ≤ syncPipelineLatency r
  srlBound : usesBram r = false → halfSize r ≤ 2147483647
  laneSliceLimit : 2 * r.nInputs ≤ 1024
  packedExact : packedWidth r ≤ 2^53
  hilbertConcatExact :
    4 * r.nInputs * (effectiveWidth r + if r.floatingPoint = 1 then 0 else 1) ≤ 2^53
  customFloatBounds : r.floatingPoint = 1 ∧ r.floatType = 2 →
    2 ≤ r.expWidth ∧ 2 ≤ r.fracWidth

instance (r : RawConfig) : Decidable (ParentDomain r) :=
  decidable_of_iff
    (TimingDomain r ∧ 0 < r.nInputs ∧ 0 < effectiveWidth r ∧
      (r.async = "on" ∨ r.async = "off") ∧ 0 ≤ syncPipelineLatency r ∧
      (usesBram r = false → halfSize r ≤ 2147483647) ∧
      2 * r.nInputs ≤ 1024 ∧ packedWidth r ≤ 2^53 ∧
      4 * r.nInputs * (effectiveWidth r + if r.floatingPoint = 1 then 0 else 1) ≤ 2^53 ∧
      (r.floatingPoint = 1 ∧ r.floatType = 2 → 2 ≤ r.expWidth ∧ 2 ≤ r.fracWidth))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩,
     fun h => ⟨h.timing,h.lanesPositive,h.widthPositive,h.asyncValid,h.syncNonnegative,
      h.srlBound,h.laneSliceLimit,h.packedExact,h.hilbertConcatExact,h.customFloatBounds⟩⟩

theorem ParentDomain.delayBound {r : RawConfig} (h : ParentDomain r) :
    (halfSize r : Int) ≤ 2^53 := h.timing.delayBound

theorem ParentDomain.fftPositive {r : RawConfig} (h : ParentDomain r) :
    0 < r.fftSize := h.timing.fftPositive

theorem selected_bram_domain (r : RawConfig) (h : usesBram r = true) :
    1 ≤ delayBramLatency r ∧ delayBramLatency r + 1 < (halfSize r : Int) := by
  simp only [usesBram, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa only [delayBramLatency] using h.2

structure Config where
  raw : RawConfig
  domain : ParentDomain raw
  even : Casper.ReorderFamily.Resolved
  odd : Casper.ReorderFamily.Resolved
  output : Casper.ReorderFamily.Resolved
  hilbert : Casper.Blocks.HilbertFamily.Config
  mirror : CasperLean.MirrorSpectrumFull.Circuit
  evenResolved : Casper.ReorderFamily.resolve (reorderRaw raw .even) = .ready even
  oddResolved : Casper.ReorderFamily.resolve (reorderRaw raw .odd) = .ready odd
  outputResolved : Casper.ReorderFamily.resolve (reorderRaw raw .output) = .ready output
  hilbertResolved : Casper.Blocks.HilbertFamily.resolve (hilbertRaw raw) = .circuit hilbert
  mirrorResolved : CasperLean.MirrorSpectrumFull.resolve (mirrorRaw raw) = .ok (some mirror)

inductive Compilation where
  | unchanged | maskError | empty
  | outside (reason : Boundary)
  | live (config : Config)

def compileOutput (r : RawConfig) (hd : ParentDomain r)
    (e o : Casper.ReorderFamily.Resolved) (h : Casper.Blocks.HilbertFamily.Config) (m : CasperLean.MirrorSpectrumFull.Circuit)
    (he : Casper.ReorderFamily.resolve (reorderRaw r .even) = .ready e)
    (ho : Casper.ReorderFamily.resolve (reorderRaw r .odd) = .ready o)
    (hh : Casper.Blocks.HilbertFamily.resolve (hilbertRaw r) = .circuit h)
    (hm : CasperLean.MirrorSpectrumFull.resolve (mirrorRaw r) = .ok (some m)) : Compilation :=
  match hx : Casper.ReorderFamily.resolve (reorderRaw r .output) with
  | .ready out => .live ⟨r, hd, e, o, out, h, m, he, ho, hx, hh, hm⟩
  | result => .outside (.reorderOutput result)

def compileMirror (r : RawConfig) (hd : ParentDomain r)
    (e o : Casper.ReorderFamily.Resolved) (h : Casper.Blocks.HilbertFamily.Config)
    (he : Casper.ReorderFamily.resolve (reorderRaw r .even) = .ready e)
    (ho : Casper.ReorderFamily.resolve (reorderRaw r .odd) = .ready o)
    (hh : Casper.Blocks.HilbertFamily.resolve (hilbertRaw r) = .circuit h) : Compilation :=
  match hm : CasperLean.MirrorSpectrumFull.resolve (mirrorRaw r) with
  | .ok (some m) => compileOutput r hd e o h m he ho hh hm
  | result => .outside (.mirror result)

def compileHilbert (r : RawConfig) (hd : ParentDomain r)
    (e o : Casper.ReorderFamily.Resolved)
    (he : Casper.ReorderFamily.resolve (reorderRaw r .even) = .ready e)
    (ho : Casper.ReorderFamily.resolve (reorderRaw r .odd) = .ready o) : Compilation :=
  match hh : Casper.Blocks.HilbertFamily.resolve (hilbertRaw r) with
  | .circuit h => compileMirror r hd e o h he ho hh
  | result => .outside (.hilbert result)

def compileOdd (r : RawConfig) (hd : ParentDomain r) (e : Casper.ReorderFamily.Resolved)
    (he : Casper.ReorderFamily.resolve (reorderRaw r .even) = .ready e) : Compilation :=
  match ho : Casper.ReorderFamily.resolve (reorderRaw r .odd) with
  | .ready o => compileHilbert r hd e o he ho
  | result => .outside (.reorderOdd result)

def compileChildren (r : RawConfig) (hd : ParentDomain r) : Compilation :=
  match he : Casper.ReorderFamily.resolve (reorderRaw r .even) with
  | .ready e => compileOdd r hd e he
  | result => .outside (.reorderEven result)

/-- Callback reentrancy and pending rollback are separate frontend outcomes.
Keeping them outside RawConfig preserves the deferred DSP witness's exact type. -/
structure FrontendState where
  redrawBlocked : Bool := false
  rollbackPending : Bool := false
  deriving DecidableEq, Repr

/-- Source-ordered resolved frontend. Mask and reentrancy checks precede the
empty case; nonempty geometry validation precedes cache reuse. Failed rollback
recovery and arbitrary MATLAB expression evaluation remain frontend boundaries. -/
def compileWithState (r : RawConfig) (state : FrontendState) : Compilation :=
  if !r.maskMatches then .maskError
  else if state.redrawBlocked then .unchanged
  else if r.fftSize = 0 ∨ r.nInputs = 0 then
    if r.cached && !state.rollbackPending then .unchanged else .empty
  else if r.fftSize < 0 then .outside .negativeFFT
  else if r.bramLatency < 0 then .outside .negativeDelayBramLatency
  else if (2^53 : Int) < halfSize r then .outside .exactDelayRange
  else if r.bramDelays = "on" ∧
      ¬ (1 ≤ r.bramLatency ∧ r.bramLatency + 1 < (halfSize r : Int)) then
    .outside .delayBramSourceError
  else if r.cached && !state.rollbackPending then .unchanged
  else if hd : ParentDomain r then compileChildren r hd
  else if r.nInputs < 0 then .outside .negativeLanes
  else if effectiveWidth r ≤ 0 then .outside .nonpositivePackedWidth
  else if ¬ (r.async = "on" ∨ r.async = "off") then .outside .invalidAsync
  else if syncPipelineLatency r < 0 then .outside .negativeSyncPipeline
  else .outside .delegatedDomain

/-- The ordinary fresh-callback entrypoint, with no pending recovery. -/
def compile (r : RawConfig) : Compilation := compileWithState r {}

theorem configuration_partition (r : RawConfig) :
    compile r = .unchanged ∨ compile r = .maskError ∨ compile r = .empty ∨
    (∃ b, compile r = .outside b) ∨ (∃ c, compile r = .live c) := by
  cases h : compile r with
  | unchanged => exact Or.inl rfl
  | maskError => exact Or.inr (Or.inl rfl)
  | empty => exact Or.inr (Or.inr (Or.inl rfl))
  | outside b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
  | live c => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)))

theorem empty_priority (r : RawConfig) (hc : r.cached = false)
    (hm : r.maskMatches = true) (hz : r.fftSize = 0 ∨ r.nInputs = 0) :
    compile r = .empty := by simp [compile, compileWithState, hc, hm, hz]

theorem cache_priority (r : RawConfig) (hc : r.cached = true)
    (hm : r.maskMatches = true)
    (hd : r.fftSize = 0 ∨ r.nInputs = 0 ∨ TimingDomain r) :
    compile r = .unchanged := by
  rcases hd with hz | hz | hd
  · simp [compile, compileWithState, hm, hc, hz]
  · simp [compile, compileWithState, hm, hc, hz]
  · have hf : ¬ r.fftSize < 0 := by have := hd.fftPositive; omega
    have hb : ¬ r.bramLatency < 0 := by have := hd.bramNonnegative; omega
    have hD : ¬ (2^53 : Int) < halfSize r := by have := hd.delayBound; omega
    have hforced : ¬ (r.bramDelays = "on" ∧
        ¬ (1 ≤ r.bramLatency ∧ r.bramLatency + 1 < (halfSize r : Int))) := by
      rintro ⟨hon,hnot⟩; exact hnot (hd.forcedBram hon)
    simp only [compile, compileWithState, hm, hc, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.true_and, ite_false, ite_true, hf, hb, hD, hforced, ite_self]

theorem mask_priority (r : RawConfig) (hc : r.cached = false)
    (hm : r.maskMatches = false) : compile r = .maskError := by
  simp [compile, compileWithState, hm]

theorem reentrant_priority (r : RawConfig) (state : FrontendState)
    (hm : r.maskMatches = true) (hr : state.redrawBlocked = true) :
    compileWithState r state = .unchanged := by
  simp [compileWithState, hm, hr]

theorem mask_default_empty : compile maskDefaults = .empty := by
  apply empty_priority <;> decide

theorem child_obligations (c : Config) :
    (mirrorRaw c.raw).binPtIn = effectivePoint c.raw ∧
    Casper.ReorderFamily.WellFormed c.even ∧ Casper.ReorderFamily.WellFormed c.odd ∧ Casper.ReorderFamily.WellFormed c.output ∧
    CasperLean.MirrorSpectrumFull.Circuit.Valid c.mirror :=
  ⟨rfl, (Casper.ReorderFamily.resolve_wellFormed _ _ c.evenResolved).1,
   (Casper.ReorderFamily.resolve_wellFormed _ _ c.oddResolved).1,
   (Casper.ReorderFamily.resolve_wellFormed _ _ c.outputResolved).1,
   CasperLean.MirrorSpectrumFull.resolve_valid _ _ c.mirrorResolved⟩

theorem child_parameters (r : RawConfig) :
    (reorderRaw r .even).nInputs = 1 ∧ (reorderRaw r .odd).nInputs = 1 ∧
    (reorderRaw r .output).nInputs = 4 ∧
    (hilbertRaw r).misc = r.async ∧ (mirrorRaw r).negateLatency = 0 ∧
    (mirrorRaw r).negateMode = "logic" := by simp [reorderRaw, hilbertRaw, mirrorRaw]

/-- Both forced and automatically selected BRAM children receive the exact
parent BRAM latency. Backend choice never changes that forwarded value. -/
theorem bram_latency_forwarded (r : RawConfig) :
    delayBramLatency r = r.bramLatency := rfl

theorem synchronous_float_phase_aligned (r : RawConfig)
    (ha : asynchronous r = false) (hf : r.floatingPoint = 1) :
    syncPipelineLatency r = r.addLatency + 1 ∧
    syncPipelineLatency r = hilbertLatency r + 1 := by
  simp [syncPipelineLatency, hilbertLatency, ha, hf]

theorem sync_arithmetic_alignment (r : RawConfig) :
    syncPipelineLatency r = hilbertLatency r + 1 + if asynchronous r then 1 else 0 := rfl

theorem normalized_mirror_parameters (r : RawConfig) :
    (mirrorRaw r).binPtIn = effectivePoint r ∧
    (mirrorRaw r).inputBitwidth = effectiveWidth r ∧
    (mirrorRaw r).expWidth = normalizedExp r ∧
    (mirrorRaw r).fracWidth = normalizedFrac r := ⟨rfl,rfl,rfl,rfl⟩

/-- Read the latency fields of an actually resolved single-buffer child.
This lemma derives the order from the child resolver instead of assuming a
latency equation supplied by the caller. -/
theorem resolved_single_buffer_delay (raw : Casper.ReorderFamily.RawConfig)
    (c : Casper.ReorderFamily.Resolved)
    (ready : Casper.ReorderFamily.resolve raw = .ready c)
    (single : Casper.ReorderFamily.effectiveDoubleBuffer raw = 0) :
    Casper.ReorderFamily.outputDelay c =
      (raw.mapLatency + if Casper.ReorderFamily.computeOrder raw.map == .found 2
        then 1 else 2).toNat + Casper.ReorderFamily.ceilBits raw.nInputs.toNat +
      (raw.bramLatency + raw.fanoutLatency).toNat := by
  obtain ⟨p, emitted, readyPlan⟩ := Casper.ReorderFamily.resolved_plan _ _ ready
  obtain ⟨_, hm, hb, hf, _, _, _, choose⟩ := Casper.ReorderFamily.planRaw_emitted _ _ emitted
  obtain ⟨order, positive, after, source⟩ := Casper.ReorderFamily.chooseOrder_plan _ _ choose
  have ho : Casper.ReorderFamily.computeOrder raw.map = .found order := by
    rcases source with ⟨hdb,_⟩ | ⟨_,ho⟩
    · rw [single] at hdb; contradiction
    · exact ho
  obtain ⟨rfl, _, _⟩ := Casper.ReorderFamily.afterOrder_plan _ _ _ after
  obtain ⟨rfl, _, _, _, _⟩ := Casper.ReorderFamily.resolvePlan_emission _ _ readyPlan
  have noDouble : (Casper.ReorderFamily.modeOf 0 order == .doubleBuffer) = false := by
    cases h1 : order == 1 <;> cases h2 : order == 2 <;>
      simp [Casper.ReorderFamily.modeOf, h1, h2] <;> rfl
  have hc : (Casper.ReorderFamily.computeOrder raw.map == .found 2) = (order == 2) := by
    rw [ho]; rfl
  rw [hc]
  simp only [Casper.ReorderFamily.outputDelay, Casper.ReorderFamily.inputDelay,
    Casper.ReorderFamily.postDelay, Casper.ReorderFamily.doubleExtra,
    Casper.ReorderFamily.resolveEmission, Casper.ReorderFamily.makeRawPlan,
    Casper.ReorderFamily.RawPlan.preDelayExpr, Casper.ReorderFamily.RawPlan.readLatencyExpr,
    Casper.ReorderFamily.RawPlan.writeFanLatencyExpr, single, noDouble]
  simp only [Int.reduceBEq, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
  split_ifs <;> simp_all [Int.toNat_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The parameter compensation exactly cancels the one-clock order-two
shortcut, for every pair of generated reorder maps. -/
theorem branch_pipeline_alignment (r : RawConfig) :
    branchMapLatency r .even + (if orderTwo r .even then 1 else 2) =
      branchMapLatency r .odd + (if orderTwo r .odd then 1 else 2) := by
  cases he : orderTwo r .even <;> cases ho : orderTwo r .odd <;>
    simp [branchMapLatency, he, ho, Nat.add_assoc]

/-- CASPER-009: both resolved input reorder outputs have the same clock age
throughout the legal parent domain, including identity/order-two small FFTs. -/
theorem front_reorder_latencies_aligned (c : Config) :
    Casper.ReorderFamily.outputDelay c.even = Casper.ReorderFamily.outputDelay c.odd := by
  rw [resolved_single_buffer_delay _ _ c.evenResolved rfl,
      resolved_single_buffer_delay _ _ c.oddResolved rfl]
  have natEq (m : Nat) (b : Bool) :
      ((m : Int) + if b then 1 else 2).toNat = m + if b then 1 else 2 := by
    cases b <;> simp [Int.toNat_add]
  have align := branch_pipeline_alignment c.raw
  simp only [orderTwo] at align
  simp only [reorderRaw, natEq, reduceCtorEq, ite_false]
  exact congrArg (fun n : Nat => n + Casper.ReorderFamily.ceilBits (1 : Int).toNat +
    (c.raw.bramLatency + (fanoutLatency c.raw : Int)).toNat) align

/-- The forwarded raw latency equals the actual resolved arithmetic pipeline. -/
theorem resolved_hilbert_latency (c : Config) :
    ((c.hilbert.addLatency + c.hilbert.convLatency : Nat) : Int) = hilbertLatency c.raw := by
  obtain ⟨g,f⟩ := Casper.Blocks.HilbertFamily.Resolved.successful_conditions _ _ c.hilbertResolved
  have ha := (Casper.Blocks.HilbertFamily.Resolved.exact_integer_fields _ _ c.hilbertResolved).2.2
  change (c.hilbert.addLatency : Int) = c.raw.addLatency at ha
  by_cases hf : c.raw.floatingPoint = 1
  · have hc : c.hilbert.convLatency = 0 := by
      simpa [hilbertRaw,hf] using f.convLatency
    simp [hc,hilbertLatency,hf,ha]
  · have hc : c.hilbert.convLatency = c.raw.convLatency.toNat := by
      simpa [hilbertRaw,hf] using f.convLatency
    have hn : 0 ≤ c.raw.convLatency := by
      have := g.fixedConvNonnegative
      simpa [hilbertRaw,hf] using this
    simp [hc,hilbertLatency,hf,ha,Int.toNat_of_nonneg hn]

theorem dsp_parameter_inert (r : RawConfig) (value : String) :
    reorderRaw { r with dsp48Adders := value } .even = reorderRaw r .even ∧
    reorderRaw { r with dsp48Adders := value } .odd = reorderRaw r .odd ∧
    reorderRaw { r with dsp48Adders := value } .output = reorderRaw r .output ∧
    hilbertRaw { r with dsp48Adders := value } = hilbertRaw r ∧
    mirrorRaw { r with dsp48Adders := value } = mirrorRaw r := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem small_fft_maps :
    permutation { fftSize := 2 } .even = [0, 1] ∧
    permutation { fftSize := 2 } .odd = [1, 0] ∧
    permutation { fftSize := 2 } .output = [1, 0] := by decide

def inputPorts (r : RawConfig) : List (String × Nat) :=
  [("sync", 1), ("even", 2), ("odd", 3)] ++
    if asynchronous r then [("en", 4)] else []
def outputPorts (r : RawConfig) : List (String × Nat) :=
  [("sync_out", 1), ("pol1_out", 2), ("pol2_out", 3), ("pol3_out", 4), ("pol4_out", 5)] ++
    if asynchronous r then [("dvalid", 6)] else []

theorem public_interface (r : RawConfig) :
    (inputPorts r).length = (if asynchronous r then 4 else 3) ∧
    (outputPorts r).length = (if asynchronous r then 6 else 5) := by
  cases h : asynchronous r <;> simp [inputPorts, outputPorts, h]

end Casper.BiRealUnscr4x

