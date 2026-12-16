import CasperLean.Blocks.BiRealUnscr2xMaps
import CasperLean.Blocks.HilbertFamily

/-! Resolved scalar configuration and the actual two reorder child invocations.
The signed parameters retain negative inputs. Outside cases are interpretation
boundaries, not invented MATLAB diagnostics. -/
namespace Casper.BiRealUnscr2x

def catalogEntry : String := "casper_library_ffts_internal/bi_real_unscr_2x"
def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"

structure Parameters where
  nInputs : Int := 0
  fftSize : Int := 0
  nBits : Int := 18
  binaryPoint : Int := 17
  async : String := "off"
  addLatency : Int := 1
  convLatency : Int := 1
  bramLatency : Int := 2
  bramMap : String := "off"
  dsp48Adders : String := "off"
  regRetiming : String := "on"
  cached : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq, Repr

def maskDefaults : Parameters := {}
def initializerDefaults : Parameters :=
  { nInputs := 1, fftSize := 4, bramMap := "on" }

/-- Exact `bi_real_unscr_2x_init.m` lines 104-107 (`CASPER-009` fix):
single-buffer order two has one fewer input pipeline cycle than order one,
so whichever branch alone has order two receives `map_latency = 2`. -/
def mapLatencyFor (p : Parameters) (odd : Bool) : Int :=
  let k := p.fftSize.toNat - 1
  let evenOrderTwo := ReorderFamily.computeOrder (evenMap k) == .found 2
  let oddOrderTwo := ReorderFamily.computeOrder (oddMap k) == .found 2
  if odd then (if oddOrderTwo && !evenOrderTwo then 2 else 1)
  else (if evenOrderTwo && !oddOrderTwo then 2 else 1)

def reorderParameters (p : Parameters) (odd : Bool) : ReorderFamily.RawConfig :=
  { map := if odd then oddMap (p.fftSize.toNat - 1) else evenMap (p.fftSize.toNat - 1),
    nBits := 0, mapLatency := mapLatencyFor p odd, bramLatency := p.bramLatency,
    fanoutLatency := 0, nInputs := 1, doubleBuffer := 0,
    softwareControlled := false, bramMap := p.bramMap == "on" }

structure Config where
  fftBits : Nat
  lanes : Nat
  width : Nat
  binaryPoint : Int
  async : Bool
  addLatency : Nat
  convLatency : Nat
  even : ReorderFamily.Resolved
  odd : ReorderFamily.Resolved
  deriving DecidableEq, Repr

def makeConfig (p : Parameters) (even odd : ReorderFamily.Resolved) : Config :=
  { fftBits := p.fftSize.toNat - 1, lanes := p.nInputs.toNat,
    width := p.nBits.toNat, binaryPoint := p.binaryPoint,
    async := p.async == "on", addLatency := p.addLatency.toNat,
    convLatency := p.convLatency.toNat, even := even, odd := odd }

def period (c : Config) : Nat := 2 ^ c.fftBits
def latency (c : Config) : Nat := c.addLatency + c.convLatency + 1
def hilbertConfig (c : Config) : Blocks.HilbertFamily.Config :=
  ⟨c.lanes, c.width, c.binaryPoint, .fixed, 8, 24,
    c.addLatency, c.convLatency, false⟩

inductive Boundary where
  | negativeLanes | negativeFFTSize | nonpositiveWidth | binaryPointAboveWidth
  | negativeAddLatency | negativeConversionLatency | negativeBramLatency
  | asyncSwitch | bramMapSwitch
  deriving DecidableEq, Repr

inductive Resolution where
  | unchanged | maskError | empty
  | outside (why : Boundary)
  | evenChild (why : ReorderFamily.Resolution)
  | oddChild (why : ReorderFamily.Resolution)
  | circuit (config : Config)
  deriving DecidableEq, Repr

def resolveChildren (p : Parameters) : Resolution :=
  match ReorderFamily.resolve (reorderParameters p false) with
  | .ready even =>
    match ReorderFamily.resolve (reorderParameters p true) with
    | .ready odd => .circuit (makeConfig p even odd)
    | result => .oddChild result
  | result => .evenChild result

def resolve (p : Parameters) : Resolution :=
  if p.cached then .unchanged
  else if !p.maskMatches then .maskError
  else if p.fftSize = 0 ∨ p.nInputs = 0 then .empty
  else if p.nInputs < 0 then .outside .negativeLanes
  else if p.fftSize < 0 then .outside .negativeFFTSize
  else if p.nBits ≤ 0 then .outside .nonpositiveWidth
  else if p.nBits < p.binaryPoint then .outside .binaryPointAboveWidth
  else if p.addLatency < 0 then .outside .negativeAddLatency
  else if p.convLatency < 0 then .outside .negativeConversionLatency
  else if p.bramLatency < 0 then .outside .negativeBramLatency
  else if p.async ≠ "on" ∧ p.async ≠ "off" then .outside .asyncSwitch
  else if p.bramMap ≠ "on" ∧ p.bramMap ≠ "off" then .outside .bramMapSwitch
  else resolveChildren p

theorem configuration_partition (p : Parameters) :
    resolve p = .unchanged ∨ resolve p = .maskError ∨ resolve p = .empty ∨
    (∃ b, resolve p = .outside b) ∨ (∃ r, resolve p = .evenChild r) ∨
    (∃ r, resolve p = .oddChild r) ∨ (∃ c, resolve p = .circuit c) := by
  cases h : resolve p <;> simp

theorem cached_priority (p : Parameters) (h : p.cached = true) :
    resolve p = .unchanged := by simp [resolve, h]

theorem mask_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = false) : resolve p = .maskError := by
  simp [resolve, hc, hm]

theorem empty_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (he : p.fftSize = 0 ∨ p.nInputs = 0) :
    resolve p = .empty := by simp [resolve, hc, hm, he]

theorem mask_default_empty : resolve maskDefaults = .empty := by decide

theorem period_positive (c : Config) : 0 < period c := by
  exact Nat.pow_pos (by decide)

theorem mapLatencyFor_exact (p : Parameters) :
    mapLatencyFor p false = 1 ∧
    mapLatencyFor p true = (if p.fftSize.toNat - 1 = 1 then 2 else 1) := by
  unfold mapLatencyFor
  dsimp only
  rw [evenMap_order, oddMap_order]
  by_cases h0 : p.fftSize.toNat - 1 = 0
  · simp [h0]
  · by_cases h1 : p.fftSize.toNat - 1 = 1
    · simp [h1]; decide
    · have hgt : ¬ p.fftSize.toNat - 1 ≤ 1 := by omega
      simp [h0, h1, hgt]

theorem mapLatencyFor_range (p : Parameters) (odd : Bool) :
    mapLatencyFor p odd = 1 ∨ mapLatencyFor p odd = 2 := by
  obtain ⟨he, ho⟩ := mapLatencyFor_exact p
  cases odd
  · exact Or.inl he
  · rw [ho]; split <;> simp

theorem child_forwarding (p : Parameters) (odd : Bool) :
    (reorderParameters p odd).nBits = 0 ∧
    (reorderParameters p odd).nInputs = 1 ∧
    (reorderParameters p odd).mapLatency = mapLatencyFor p odd ∧
    (reorderParameters p odd).bramLatency = p.bramLatency ∧
    (reorderParameters p odd).doubleBuffer = 0 ∧
    (reorderParameters p odd).softwareControlled = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dsp48_inert (p : Parameters) (flag : String) :
    resolve { p with dsp48Adders := flag } = resolve p := rfl

def inputPorts (c : Config) : List (String × Nat) :=
  [("sync", 1), ("even", 2), ("odd", 3)] ++ if c.async then [("en", 4)] else []

def outputPorts (c : Config) : List (String × Nat) :=
  [("sync_out", 1), ("pol13_out", 2), ("pol24_out", 3)] ++
    if c.async then [("dvalid", 4)] else []

theorem port_partition (c : Config) :
    inputPorts c = (if c.async then
      [("sync", 1), ("even", 2), ("odd", 3), ("en", 4)] else
      [("sync", 1), ("even", 2), ("odd", 3)]) ∧
    outputPorts c = (if c.async then
      [("sync_out", 1), ("pol13_out", 2), ("pol24_out", 3), ("dvalid", 4)] else
      [("sync_out", 1), ("pol13_out", 2), ("pol24_out", 3)]) := by
  cases h : c.async <;> simp [inputPorts, outputPorts, h]

theorem hilbert_fixed_metadata (c : Config) :
    (hilbertConfig c).mode = .fixed ∧ (hilbertConfig c).misc = false ∧
    (hilbertConfig c).lanes = c.lanes ∧ (hilbertConfig c).width = c.width ∧
    (hilbertConfig c).binaryPoint = c.binaryPoint := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- Exact successful prefix guards, in the same order as the resolved source
partition.  Their negative forms preserve the otherwise excluded signed cases. -/
structure CircuitGuards (p : Parameters) : Prop where
  notCached : p.cached = false
  maskMatches : p.maskMatches = true
  nonempty : ¬ (p.fftSize = 0 ∨ p.nInputs = 0)
  lanesNonnegative : ¬ p.nInputs < 0
  fftNonnegative : ¬ p.fftSize < 0
  widthPositive : ¬ p.nBits ≤ 0
  binaryPointBound : ¬ p.nBits < p.binaryPoint
  addNonnegative : ¬ p.addLatency < 0
  convNonnegative : ¬ p.convLatency < 0
  bramNonnegative : ¬ p.bramLatency < 0
  asyncBoolean : ¬ (p.async ≠ "on" ∧ p.async ≠ "off")
  bramMapBoolean : ¬ (p.bramMap ≠ "on" ∧ p.bramMap ≠ "off")

/-- Every parent field and both successful child invocations are part of the
configuration characterization, rather than a premise about child outputs. -/
structure CircuitFields (p : Parameters) (c : Config) : Prop where
  fftBits : c.fftBits = p.fftSize.toNat - 1
  lanes : c.lanes = p.nInputs.toNat
  width : c.width = p.nBits.toNat
  binaryPoint : c.binaryPoint = p.binaryPoint
  async : c.async = (p.async == "on")
  addLatency : c.addLatency = p.addLatency.toNat
  convLatency : c.convLatency = p.convLatency.toNat
  evenReady : ReorderFamily.resolve (reorderParameters p false) = .ready c.even
  oddReady : ReorderFamily.resolve (reorderParameters p true) = .ready c.odd

theorem successful_conditions (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) : CircuitGuards p ∧ CircuitFields p c := by
  have hCache : p.cached = false := by
    cases hc : p.cached with
    | false => rfl
    | true => rw [cached_priority p hc] at h; cases h
  have hMask : p.maskMatches = true := by
    cases hm : p.maskMatches with
    | false => rw [mask_priority p hCache hm] at h; cases h
    | true => rfl
  simp only [resolve, hCache, hMask, Bool.not_true, Bool.false_eq_true, ite_false] at h
  have hEmpty : ¬ (p.fftSize = 0 ∨ p.nInputs = 0) := by
    intro hz
    rw [ite_eq_left hz] at h
    cases h
  rw [ite_eq_right hEmpty] at h
  have hLanes : ¬ p.nInputs < 0 := by
    intro hn
    rw [ite_eq_left hn] at h
    cases h
  rw [ite_eq_right hLanes] at h
  have hFFT : ¬ p.fftSize < 0 := by
    intro hn
    rw [ite_eq_left hn] at h
    cases h
  rw [ite_eq_right hFFT] at h
  have hWidth : ¬ p.nBits ≤ 0 := by
    intro hw
    rw [ite_eq_left hw] at h
    cases h
  rw [ite_eq_right hWidth] at h
  have hPoint : ¬ p.nBits < p.binaryPoint := by
    intro hp
    rw [ite_eq_left hp] at h
    cases h
  rw [ite_eq_right hPoint] at h
  have hAdd : ¬ p.addLatency < 0 := by
    intro ha
    rw [ite_eq_left ha] at h
    cases h
  rw [ite_eq_right hAdd] at h
  have hConv : ¬ p.convLatency < 0 := by
    intro hd
    rw [ite_eq_left hd] at h
    cases h
  rw [ite_eq_right hConv] at h
  have hBram : ¬ p.bramLatency < 0 := by
    intro hb
    rw [ite_eq_left hb] at h
    cases h
  rw [ite_eq_right hBram] at h
  have hAsync : ¬ (p.async ≠ "on" ∧ p.async ≠ "off") := by
    intro hb
    rw [ite_eq_left hb] at h
    cases h
  rw [ite_eq_right hAsync] at h
  have hMap : ¬ (p.bramMap ≠ "on" ∧ p.bramMap ≠ "off") := by
    intro hb
    rw [ite_eq_left hb] at h
    cases h
  rw [ite_eq_right hMap] at h
  refine ⟨⟨hCache, hMask, hEmpty, hLanes, hFFT, hWidth, hPoint,
    hAdd, hConv, hBram, hAsync, hMap⟩, ?_⟩
  unfold resolveChildren at h
  cases he : ReorderFamily.resolve (reorderParameters p false) <;> simp [he] at h
  case ready even =>
    cases ho : ReorderFamily.resolve (reorderParameters p true) <;> simp [ho] at h
    case ready odd =>
      subst c
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, he, ho⟩

theorem successful_of_conditions (p : Parameters) (c : Config)
    (g : CircuitGuards p) (f : CircuitFields p c) : resolve p = .circuit c := by
  simp only [resolve, g.notCached, g.maskMatches, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_eq_right g.nonempty, ite_eq_right g.lanesNonnegative,
    ite_eq_right g.fftNonnegative, ite_eq_right g.widthPositive,
    ite_eq_right g.binaryPointBound, ite_eq_right g.addNonnegative,
    ite_eq_right g.convNonnegative, ite_eq_right g.bramNonnegative,
    ite_eq_right g.asyncBoolean, ite_eq_right g.bramMapBoolean]
  unfold resolveChildren
  rw [f.evenReady, f.oddReady]
  congr 1
  cases c
  rcases f with ⟨hfft, hlanes, hwidth, hpoint, hasync, hadd, hconv, _, _⟩
  simp_all [makeConfig]

theorem successful_iff (p : Parameters) (c : Config) :
    resolve p = .circuit c ↔ CircuitGuards p ∧ CircuitFields p c :=
  ⟨successful_conditions p c, fun h => successful_of_conditions p c h.1 h.2⟩

theorem positive_dimensions (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    0 < p.nInputs ∧ 0 < p.fftSize ∧ 0 < p.nBits ∧ 0 < c.lanes ∧ 0 < c.width := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hne := g.nonempty
  have hn := g.lanesNonnegative
  have hk := g.fftNonnegative
  have hw := g.widthPositive
  have hl := f.lanes
  have hwidth := f.width
  omega

theorem exact_integer_fields (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    (c.fftBits : Int) + 1 = p.fftSize ∧
    (c.lanes : Int) = p.nInputs ∧ (c.width : Int) = p.nBits ∧
    (c.addLatency : Int) = p.addLatency ∧ (c.convLatency : Int) = p.convLatency ∧
    c.binaryPoint = p.binaryPoint := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hne := g.nonempty
  have hn := g.lanesNonnegative
  have hk := g.fftNonnegative
  have hw := g.widthPositive
  have ha := g.addNonnegative
  have hd := g.convNonnegative
  have hfft := f.fftBits
  have hl := f.lanes
  have hwidth := f.width
  have hadd := f.addLatency
  have hconv := f.convLatency
  exact ⟨by omega, by omega, by omega, by omega, by omega, f.binaryPoint⟩

theorem successful_child_resolutions (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    ReorderFamily.resolve (reorderParameters p false) = .ready c.even ∧
    ReorderFamily.resolve (reorderParameters p true) = .ready c.odd ∧
    ReorderFamily.WellFormed c.even ∧ ReorderFamily.WellFormed c.odd := by
  have f := (successful_conditions p c h).2
  exact ⟨f.evenReady, f.oddReady,
    (ReorderFamily.resolve_wellFormed _ _ f.evenReady).1,
    (ReorderFamily.resolve_wellFormed _ _ f.oddReady).1⟩

/-- The Hilbert child is freshly resolved in the fixed mode inherited from its
library mask, with misc disabled and exactly the parent's evaluated fields. -/
def hilbertParameters (p : Parameters) : Blocks.HilbertFamily.Parameters :=
  { nInputs := p.nInputs, bitWidth := p.nBits, binaryPoint := p.binaryPoint,
    addLatency := p.addLatency, convLatency := p.convLatency, misc := "off" }

theorem successful_hilbert_resolution (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    Blocks.HilbertFamily.resolve (hilbertParameters p) = .circuit (hilbertConfig c) := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hn : p.nInputs ≠ 0 := fun hz => g.nonempty (Or.inr hz)
  simp only [Blocks.HilbertFamily.resolve, hilbertParameters,
    Blocks.HilbertFamily.resolvedWidth, Blocks.HilbertFamily.selectedMode,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  simp only [hn, g.lanesNonnegative, g.binaryPointBound,
    g.addNonnegative, g.convNonnegative, true_and, ite_false]
  congr 1
  cases c
  rcases f with ⟨hfft, hlanes, hwidth, hpoint, hasync, hadd, hconv, _, _⟩
  simp_all [hilbertConfig]
  have := g.widthPositive
  omega


theorem ceilBits_power_two (k : Nat) : ReorderFamily.ceilBits (2^k) = k := by
  cases k with
  | zero => decide
  | succ k =>
    have hp : 0 < 2^k := Nat.two_pow_pos k
    have hp' : 1 < 2^(k+1) := two_pow_gt_one (k+1) (by omega)
    have hlog : Nat.log2 (2^(k+1)-1) = k := by
      apply (Nat.log2_eq_iff (by omega : 2^(k+1)-1 ≠ 0)).2
      constructor
      · simp only [Nat.pow_succ]
        omega
      · omega
    simp [ReorderFamily.ceilBits, show ¬ 2^(k+1) ≤ 1 by omega, hlog]

/-- Child readiness follows from actual map order, range, and int32 delay ceiling
facts. This helper has only source configuration hypotheses, never a child output
contract. -/
theorem simple_reorder_ready (values : List Int) (order : Nat) (mapLat bram : Int)
    (useBram : Bool) (length : 0 < values.length)
    (power : 2 ^ ReorderFamily.ceilBits values.length = values.length)
    (orderClass : order = 1 ∨ order = 2)
    (orderFound : ReorderFamily.computeOrder values = .found order)
    (address : order = 1 ∨ 0 < ReorderFamily.ceilBits values.length)
    (mapRange : mapLat = 1 ∨ mapLat = 2)
    (bramNonnegative : 0 ≤ bram)
    (bramCeiling : bram ≤ ReorderFamily.maxDelay)
    (words : ∀ value ∈ values, 0 ≤ value ∧ value < (values.length : Int)) :
    let raw : ReorderFamily.RawConfig :=
      { map := values, mapLatency := mapLat, bramLatency := bram, bramMap := useBram }
    ReorderFamily.resolve raw =
      .ready (ReorderFamily.resolveEmission (ReorderFamily.makeRawPlan raw order)) := by
  let raw : ReorderFamily.RawConfig :=
    { map := values, mapLatency := mapLat, bramLatency := bram, bramMap := useBram }
  change ReorderFamily.resolve raw =
    .ready (ReorderFamily.resolveEmission (ReorderFamily.makeRawPlan raw order))
  have hempty : values.isEmpty = false := by cases values <;> simp_all
  have hrom : ReorderFamily.rawRomWordsInRange raw = true := by
    simpa [ReorderFamily.rawRomWordsInRange, raw] using words
  have hml : ReorderFamily.latencyOK mapLat = true := by
    unfold ReorderFamily.latencyOK ReorderFamily.maxDelay
    rcases mapRange with rfl | rfl <;> decide
  have hbl : ReorderFamily.latencyOK bram = true := by
    unfold ReorderFamily.latencyOK
    have h1 : decide (0 ≤ bram) = true := decide_eq_true bramNonnegative
    have h2 : decide (bram ≤ ReorderFamily.maxDelay) = true := decide_eq_true bramCeiling
    simp [h1, h2]
  have hfl : ReorderFamily.latencyOK 0 = true := by decide
  have hside : ¬ (ReorderFamily.makeRawPlan raw order).sidebandDelayExpr > ReorderFamily.maxDelay := by
    simp [ReorderFamily.makeRawPlan, ReorderFamily.RawPlan.sidebandDelayExpr,
      ReorderFamily.effectiveDoubleBuffer, raw]
    omega
  have hpre : ¬ (ReorderFamily.makeRawPlan raw order).preDelayExpr +
      (ReorderFamily.ceilBits raw.nInputs.toNat : Int) > ReorderFamily.maxDelay := by
    rcases orderClass with rfl | rfl <;> rcases mapRange with rfl | rfl <;>
      simp [ReorderFamily.makeRawPlan, ReorderFamily.RawPlan.preDelayExpr,
        ReorderFamily.effectiveDoubleBuffer, ReorderFamily.ceilBits, ReorderFamily.maxDelay, raw]
  have plan : ReorderFamily.planRaw raw = .emitted (ReorderFamily.makeRawPlan raw order) := by
    unfold ReorderFamily.planRaw
    simp only [raw, hempty, hml, hbl, hfl, Bool.false_eq_true, Bool.not_true, ite_false,
      show ¬ (1 : Int) ≤ 0 by omega, show ¬ (2 ^ ReorderFamily.ceilBits values.length ≠ values.length) by omega,
      Bool.false_and, ReorderFamily.effectiveDoubleBuffer, show ¬ ((0 : Int) ≠ 0 ∧ (0 : Int) ≠ 1) by omega]
    unfold ReorderFamily.chooseOrder
    simp only [ReorderFamily.effectiveDoubleBuffer, Bool.false_eq_true, ite_false, orderFound,
      show ((0 : Int) == 1) = false by decide]
    unfold ReorderFamily.afterOrder
    have hnotOver : ¬ ((ReorderFamily.makeRawPlan raw order).sidebandDelayExpr > ReorderFamily.maxDelay ∨
        (ReorderFamily.makeRawPlan raw order).preDelayExpr + (ReorderFamily.ceilBits raw.nInputs.toNat : Int) >
          ReorderFamily.maxDelay) := fun h => h.elim hside hpre
    exact ite_eq_right hnotOver
  rw [ReorderFamily.resolve, plan]
  change ReorderFamily.resolvePlan (ReorderFamily.makeRawPlan raw order) = _
  unfold ReorderFamily.resolvePlan
  have haddr : ¬ ((ReorderFamily.makeRawPlan raw order).mode ≠ .identity ∧
      (ReorderFamily.makeRawPlan raw order).mapBits = 0) := by
    intro ⟨hm, hb⟩
    rcases address with ho | hpos
    · apply hm
      simp [ReorderFamily.makeRawPlan, ReorderFamily.modeOf, ho]
    · simp [ReorderFamily.makeRawPlan, raw] at hb
      omega
  have hnb : ¬ (((ReorderFamily.makeRawPlan raw order).mode = .inplaceTwo ∨
      (ReorderFamily.makeRawPlan raw order).mode = .inplaceGeneral) ∧
      (ReorderFamily.makeRawPlan raw order).raw.nBits < 0) := by
    simp [ReorderFamily.makeRawPlan, raw]
  have hwide : ¬ ((ReorderFamily.makeRawPlan raw order).wide = true ∧
      ReorderFamily.packedTile (ReorderFamily.makeRawPlan raw order) = none) := by
    simp [ReorderFamily.RawPlan.wide, ReorderFamily.makeRawPlan, raw]
  have hgen : ¬ ((ReorderFamily.makeRawPlan raw order).mode = .inplaceGeneral ∧
      ReorderFamily.mapTile (ReorderFamily.makeRawPlan raw order) = none) := by
    rcases orderClass with rfl | rfl <;>
      simp [ReorderFamily.makeRawPlan, ReorderFamily.effectiveDoubleBuffer, ReorderFamily.modeOf, raw]
  simp only [haddr, hnb, hwide, hgen, ite_false]
  simp [ReorderFamily.makeRawPlan, hrom]


/-- The exact source compute_order result, including singleton and FFTSize=2. -/
def reorderOrder (p : Parameters) (odd : Bool) : Nat :=
  if odd then (if p.fftSize.toNat - 1 = 0 then 1 else 2)
  else (if p.fftSize.toNat - 1 ≤ 1 then 1 else 2)

def resolvedReorder (p : Parameters) (odd : Bool) : ReorderFamily.Resolved :=
  ReorderFamily.resolveEmission
    (ReorderFamily.makeRawPlan (reorderParameters p odd) (reorderOrder p odd))

theorem reorderOrder_class (p : Parameters) (odd : Bool) :
    reorderOrder p odd = 1 ∨ reorderOrder p odd = 2 := by
  cases odd <;> unfold reorderOrder <;> split <;> simp_all <;> omega

theorem reorderOrder_exact (p : Parameters) (odd : Bool) :
    ReorderFamily.computeOrder (reorderParameters p odd).map = .found (reorderOrder p odd) := by
  cases odd
  · simpa [reorderParameters, reorderOrder] using evenMap_order (p.fftSize.toNat-1)
  · simpa [reorderParameters, reorderOrder] using oddMap_order (p.fftSize.toNat-1)

theorem evenMap_values (k : Nat) (value : Int) (h : value ∈ evenMap k) :
    0 ≤ value ∧ value < (2^k : Nat) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  have hb := reverseBits_bound k i
  simp only [Int.ofNat_eq_natCast]
  omega

theorem oddMap_values (k : Nat) (value : Int) (h : value ∈ oddMap k) :
    0 ≤ value ∧ value < (2^k : Nat) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  have hb := oddIndex_bound k i
  simp only [Int.ofNat_eq_natCast]
  omega

theorem reorder_children_ready (p : Parameters) (odd : Bool)
    (hb : 0 ≤ p.bramLatency) (hbc : p.bramLatency ≤ ReorderFamily.maxDelay) :
    ReorderFamily.resolve (reorderParameters p odd) = .ready (resolvedReorder p odd) := by
  have hlength : 0 < (reorderParameters p odd).map.length := by
    cases odd <;>
      simpa [reorderParameters, evenMap_length, oddMap_length] using
        Nat.two_pow_pos (p.fftSize.toNat-1)
  have hpower : 2^ReorderFamily.ceilBits (reorderParameters p odd).map.length =
      (reorderParameters p odd).map.length := by
    cases odd <;>
      simp [reorderParameters, evenMap_length, oddMap_length, ceilBits_power_two]
  have haddress : reorderOrder p odd = 1 ∨
      0 < ReorderFamily.ceilBits (reorderParameters p odd).map.length := by
    by_cases hk : p.fftSize.toNat-1 = 0
    · left
      cases odd <;> simp [reorderOrder, hk]
    · right
      cases odd <;>
        simp [reorderParameters, evenMap_length, oddMap_length, ceilBits_power_two] <;> omega
  have hwords : ∀ value ∈ (reorderParameters p odd).map,
      0 ≤ value ∧ value < ((reorderParameters p odd).map.length : Int) := by
    intro value hv
    cases odd
    · simpa [reorderParameters, evenMap_length] using evenMap_values (p.fftSize.toNat-1) value hv
    · simpa [reorderParameters, oddMap_length] using oddMap_values (p.fftSize.toNat-1) value hv
  have h := simple_reorder_ready (reorderParameters p odd).map (reorderOrder p odd)
    (mapLatencyFor p odd) p.bramLatency (p.bramMap == "on") hlength hpower
    (reorderOrder_class p odd) (reorderOrder_exact p odd) haddress
    (mapLatencyFor_range p odd) hb hbc hwords
  simpa [reorderParameters, resolvedReorder] using h

theorem resolved_bram_ceiling (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    0 ≤ p.bramLatency ∧ p.bramLatency ≤ ReorderFamily.maxDelay := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  have hwf := (ReorderFamily.resolve_wellFormed _ _ f.evenReady).1
  have hpost := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hread := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbram0 : 0 ≤ p.bramLatency := by have := g.bramNonnegative; omega
  have hraw : c.even.raw = reorderParameters p false := by
    obtain ⟨plan, hplan, hres⟩ := ReorderFamily.resolved_plan _ _ f.evenReady
    have hraw1 : plan.raw = reorderParameters p false := by
      obtain ⟨_, _, _, _, _, _, _, hch⟩ := ReorderFamily.planRaw_emitted _ _ hplan
      obtain ⟨ord, _, hafter, _⟩ := ReorderFamily.chooseOrder_plan _ _ hch
      obtain ⟨hpeq, _, _⟩ := ReorderFamily.afterOrder_plan _ _ _ hafter
      rw [hpeq]; rfl
    obtain ⟨heq, _, _, _, _⟩ := ReorderFamily.resolvePlan_emission _ _ hres
    rw [heq]; exact hraw1
  have hne_wide : (ReorderFamily.makeRawPlan c.even.raw c.even.order).wide = false := by
    simp [ReorderFamily.RawPlan.wide, ReorderFamily.makeRawPlan, hraw, reorderParameters]
  have hread_eq : Int.ofNat c.even.readLatency = p.bramLatency := by
    simpa [ReorderFamily.RawPlan.readLatencyExpr, hne_wide, ReorderFamily.makeRawPlan,
      hraw, reorderParameters] using hread
  simp only [Int.ofNat_eq_natCast] at hread_eq
  unfold ReorderFamily.postDelay at hpost
  omega

/-- Exact output delay of both reorder children for every resolved configuration.
CASPER-009 is eliminated universally: at FFTSize = 2 (fftBits = 1), `odd_latency = 2`
compensates for the one-cycle shorter single-buffer order-2 input pipeline, so both
children always have identical output delay. -/
theorem child_outputDelay_exact (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    ReorderFamily.outputDelay c.even = (if c.fftBits ≤ 1 then 3 else 2) + p.bramLatency.toNat ∧
    ReorderFamily.outputDelay c.odd = (if c.fftBits ≤ 1 then 3 else 2) + p.bramLatency.toNat := by
  obtain ⟨g, f⟩ := successful_conditions p c h
  obtain ⟨hb0, hbc⟩ := resolved_bram_ceiling p c h
  have he : c.even = resolvedReorder p false :=
    ReorderFamily.Resolution.ready.inj (f.evenReady.symm.trans (reorder_children_ready p false hb0 hbc))
  have ho : c.odd = resolvedReorder p true :=
    ReorderFamily.Resolution.ready.inj (f.oddReady.symm.trans (reorder_children_ready p true hb0 hbc))
  obtain ⟨hm_even, hm_odd⟩ := mapLatencyFor_exact p
  rw [he, ho, f.fftBits]
  simp only [resolvedReorder, ReorderFamily.outputDelay, ReorderFamily.inputDelay,
    ReorderFamily.postDelay, ReorderFamily.doubleExtra, ReorderFamily.resolveEmission,
    ReorderFamily.makeRawPlan, ReorderFamily.effectiveDoubleBuffer, ReorderFamily.modeOf,
    ReorderFamily.RawPlan.preDelayExpr, ReorderFamily.RawPlan.readLatencyExpr,
    ReorderFamily.RawPlan.writeFanLatencyExpr, ReorderFamily.RawPlan.wide,
    ReorderFamily.ceilBits, reorderParameters, reorderOrder, hm_even, hm_odd]
  by_cases h0 : p.fftSize.toNat - 1 = 0
  · simp [h0, ReorderFamily.mode_beq_eq_decide]
  · by_cases h1 : p.fftSize.toNat - 1 = 1
    · simp [h1, ReorderFamily.mode_beq_eq_decide]
    · have hgt : ¬ p.fftSize.toNat - 1 ≤ 1 := by omega
      simp [h0, h1, hgt, ReorderFamily.mode_beq_eq_decide]

/-- Universal CASPER-009 closure: for every resolved configuration, `reorder_even`
and `reorder_odd` have identical physical output delay. -/
theorem child_delays_always_equal (p : Parameters) (c : Config)
    (h : resolve p = .circuit c) :
    ReorderFamily.outputDelay c.even = ReorderFamily.outputDelay c.odd := by
  obtain ⟨he, ho⟩ := child_outputDelay_exact p c h
  rw [he, ho]

theorem bram_latency_above_int32_rejected :
    resolve { nInputs := 1, fftSize := 2, bramLatency := 2147483648 } =
      .evenChild (.sourceError .badBramLatency) := by
  decide

theorem resolved_of_guards (p : Parameters) (g : CircuitGuards p)
    (hbc : p.bramLatency ≤ ReorderFamily.maxDelay) :
    resolve p = .circuit (makeConfig p (resolvedReorder p false) (resolvedReorder p true)) := by
  apply successful_of_conditions p _ g
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · apply reorder_children_ready
    · have := g.bramNonnegative; omega
    · exact hbc
  · apply reorder_children_ready
    · have := g.bramNonnegative; omega
    · exact hbc

/-- Every positive lane/width class, every FFT size starting at one, and every
nonnegative BRAM latency within the int32 child ceiling has a successful resolved
circuit. Latencies may be zero, the binary point may be negative, and both async
and BRAM-map modes remain independently quantified. -/
theorem every_positive_configuration (k n w a d bram : Nat) (binaryPoint : Int)
    (hpoint : binaryPoint ≤ (w+1 : Nat)) (hbram : bram ≤ ReorderFamily.maxDelay)
    (async useBram : Bool) :
    ∃ c, resolve {
        nInputs := (n+1 : Nat), fftSize := (k+1 : Nat), nBits := (w+1 : Nat),
        binaryPoint := binaryPoint, addLatency := a, convLatency := d, bramLatency := bram,
        async := if async then "on" else "off", bramMap := if useBram then "on" else "off" } =
        .circuit c ∧
      c.fftBits = k ∧ c.lanes = n+1 ∧ c.width = w+1 ∧
      c.binaryPoint = binaryPoint ∧ c.async = async ∧ c.addLatency = a ∧ c.convLatency = d := by
  let p : Parameters := {
    nInputs := (n+1 : Nat), fftSize := (k+1 : Nat), nBits := (w+1 : Nat),
    binaryPoint := binaryPoint, addLatency := a, convLatency := d, bramLatency := bram,
    async := if async then "on" else "off", bramMap := if useBram then "on" else "off" }
  have g : CircuitGuards p := by
    constructor
    · rfl
    · rfl
    · simp [p] <;> omega
    · simp [p] <;> omega
    · simp [p] <;> omega
    · simp [p] <;> omega
    · simpa [p] using (show ¬ ((w+1 : Nat) : Int) < binaryPoint by omega)
    · simp [p] <;> omega
    · simp [p] <;> omega
    · simp [p] <;> omega
    · cases async <;> simp [p]
    · cases useBram <;> simp [p]
  have hbc : p.bramLatency ≤ ReorderFamily.maxDelay := by
    simpa [p] using (Int.ofNat_le.mpr hbram)
  refine ⟨makeConfig p (resolvedReorder p false) (resolvedReorder p true),
    resolved_of_guards p g hbc, ?_⟩
  cases async <;> simp [makeConfig, p]

theorem resolved_switches (p : Parameters) (c : Config) (h : resolve p = .circuit c) :
    (p.async = "on" ∨ p.async = "off") ∧
    (p.bramMap = "on" ∨ p.bramMap = "off") := by
  have g := (successful_conditions p c h).1
  constructor
  · by_cases h : p.async = "on"
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun h' => g.asyncBoolean ⟨h,h'⟩)
  · by_cases h : p.bramMap = "on"
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun h' => g.bramMapBoolean ⟨h,h'⟩)

/-! ### MATLAB frontend, typed snapshot v3 cache, `strcmp`/`get_var`, `reuse_block`, and callback lifecycle -/

/-- All 11 MATLAB numeric and logical array classes. -/
inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq, BEq, Repr

def allNumericClasses : List NumericClass :=
  [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64, .logical]

def NumericClass.className : NumericClass → String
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

inductive FloatScalar where
  | finite (num : Int) (den : Nat)
  | negZero
  | posInf
  | negInf
  | nan
  deriving DecidableEq, BEq, Repr

def floatEqual (nanEq : Bool) : FloatScalar → FloatScalar → Bool
  | .nan, .nan => nanEq
  | .nan, _ | _, .nan => false
  | .posInf, .posInf => true
  | .negInf, .negInf => true
  | .posInf, _ | _, .posInf | .negInf, _ | _, .negInf => false
  | .negZero, .negZero => true
  | .negZero, .finite n d | .finite n d, .negZero => 0 < d && n == 0
  | .finite n1 d1, .finite n2 d2 => 0 < d1 && 0 < d2 && n1 * Int.ofNat d2 == n2 * Int.ofNat d1

structure ComplexScalar where
  re : FloatScalar
  im : FloatScalar := .finite 0 1
  deriving DecidableEq, BEq, Repr

def complexEqual (nanEq : Bool) (a b : ComplexScalar) : Bool :=
  floatEqual nanEq a.re b.re && floatEqual nanEq a.im b.im

inductive MatlabValue where
  | numeric (cls : NumericClass) (dims : List Nat) (elems : List ComplexScalar)
  | char (dims : List Nat) (codeUnits : List Nat)
  | cell (dims : List Nat) (elems : List MatlabValue)
  | structVal (dims : List Nat) (fields : List (String × MatlabValue))
  deriving BEq, Repr

def shapeElementCount : List Nat → Nat
  | [] => 1
  | d :: rest => d * shapeElementCount rest

def asciiToUtf16 (s : String) : List Nat :=
  s.toList.map Char.toNat

def matlabChar (s : String) : MatlabValue :=
  let units := asciiToUtf16 s
  .char [1, units.length] units

def matlabReal (cls : NumericClass) (n : Int) : MatlabValue :=
  .numeric cls [1, 1] [⟨.finite n 1, .finite 0 1⟩]

def valueClass : MatlabValue → String
  | .numeric cls _ _ => cls.className
  | .char _ _ => "char"
  | .cell _ _ => "cell"
  | .structVal _ _ => "struct"

def valueDims : MatlabValue → List Nat
  | .numeric _ dims _ => dims
  | .char dims _ => dims
  | .cell dims _ => dims
  | .structVal dims _ => dims

def listAll2 {α : Type} (p : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listAll2 p as bs
  | _, _ => false

def lookupField (fields : List (String × MatlabValue)) (name : String) : Option MatlabValue :=
  (fields.find? (fun kv => kv.1 == name)).map Prod.snd

/-- MATLAB `isequal` (`nanEq = false`) and `isequaln` (`nanEq = true`), covering
all 11 numeric/logical classes, UTF-16 BMP & surrogate pairs, `±∞`, `+0`/`-0`,
complex `imag-NaN`, empty shapes, cells, and structs. -/
def matlabEqual (nanEq : Bool) : MatlabValue → MatlabValue → Bool
  | .numeric _ d1 e1, .numeric _ d2 e2 =>
      d1 == d2 && listAll2 (complexEqual nanEq) e1 e2
  | .char d1 u1, .char d2 u2 =>
      d1 == d2 && u1 == u2
  | .cell d1 e1, .cell d2 e2 =>
      d1 == d2 && matlabEqualList nanEq e1 e2
  | .structVal d1 f1, .structVal d2 f2 =>
      d1 == d2 && f1.length == f2.length && matlabEqualFields nanEq f1 f2
  | _, _ => false
where
  matlabEqualList (nanEq : Bool) : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => matlabEqual nanEq a b && matlabEqualList nanEq as bs
    | _, _ => false
  matlabEqualFields (nanEq : Bool) : List (String × MatlabValue) → List (String × MatlabValue) → Bool
    | [], _ => true
    | (k, v) :: rest, target =>
      match lookupField target k with
      | some v' => matlabEqual nanEq v v' && matlabEqualFields nanEq rest target
      | none => false

def isequal (a b : MatlabValue) : Bool := matlabEqual false a b
def isequaln (a b : MatlabValue) : Bool := matlabEqual true a b

/-- `same_values` from `same_state.m`: exact class and shape match, recursing on
cells and delegating leaves to `isequaln`. -/
def sameValues : MatlabValue → MatlabValue → Bool
  | .cell d1 e1, .cell d2 e2 => d1 == d2 && sameValuesList e1 e2
  | a, b => valueClass a == valueClass b && valueDims a == valueDims b && isequaln a b
where
  sameValuesList : List MatlabValue → List MatlabValue → Bool
    | [], [] => true
    | a :: as, b :: bs => sameValues a b && sameValuesList as bs
    | _, _ => false

theorem matlab_equality_contracts :
    allNumericClasses.length = 11 ∧
    isequal (matlabReal .int32 1) (matlabReal .double 1) = true ∧
    isequal (matlabReal .logical 1) (matlabReal .uint8 1) = true ∧
    sameValues (matlabReal .int32 1) (matlabReal .double 1) = false ∧
    isequal (.numeric .double [1, 1] [⟨.negZero, .finite 0 1⟩]) (matlabReal .double 0) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.negInf, .finite 0 1⟩]) = false ∧
    isequal (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = true ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 2 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [0, 0] []) (.numeric .double [0, 1] []) = false ∧
    isequaln (.numeric .double [0, 1] []) (.numeric .double [1, 0] []) = false ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0041]) = true ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0061]) = false ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE00]) = true ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE01]) = false ∧
    isequal (.char [1, 1] [65]) (matlabReal .double 65) = false ∧
    sameValues (.cell [1, 1] [matlabReal .double 1]) (.cell [1, 1] [matlabReal .int32 1]) = false := by
  decide

/-- Cell-element char comparison used by `get_var.m` (`strcmp(varname, varargin(1:2:end))`):
requires row shape `[1, len]` for nonempty patterns and NEVER unwraps nested cells. -/
def matlabCharEq (pattern : String) (value : MatlabValue) : Bool :=
  let target := asciiToUtf16 pattern
  match value with
  | .char dims units =>
      if target.isEmpty then units.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && units == target
  | _ => false

/-- Standalone `strcmp(value, pattern)` as used in `if strcmp(async, 'on')`:
accepts row char `[1, len]` or nonempty cellstr whose elements satisfy `matlabCharEq`;
rejects column char `[len, 1]`, nested cell `{{'on'}}`, empty cell `{}`, and non-char. -/
def matlabStrcmp (pattern : String) (value : MatlabValue) : Bool :=
  match value with
  | .char dims units => matlabCharEq pattern (.char dims units)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Odd-indexed key lookup from `get_var.m` (`names = varargin(1:2:end);
i = find(strcmp(varname, names), 1)`): uses `matlabCharEq` (never unwrapping
nested scalar cells), first match wins, `'defaults'` searched only on miss. -/
def lookupOddKey (key : String) : List MatlabValue → Option MatlabValue
  | k :: v :: rest =>
      if matlabCharEq key k then some v else lookupOddKey key rest
  | _ => none

def getVarFuel : Nat → String → List MatlabValue → Option MatlabValue
  | 0, _, _ => none
  | fuel + 1, name, args =>
      match lookupOddKey name args with
      | some v => some v
      | none =>
          match lookupOddKey "defaults" args with
          | some (.cell _ defaultArgs) => getVarFuel fuel name defaultArgs
          | _ => none

def getVar (name : String) (args : List MatlabValue) : Option MatlabValue :=
  getVarFuel (args.length + 4) name args

/-- Exact `defaults` cell from `bi_real_unscr_2x_init.m` lines 48-60. -/
def biRealUnscr2xDefaultsCell : List MatlabValue :=
  [ matlabChar "n_inputs", matlabReal .double 1,
    matlabChar "FFTSize", matlabReal .double 4,
    matlabChar "n_bits", matlabReal .double 18,
    matlabChar "bin_pt", matlabReal .double 17,
    matlabChar "async", matlabChar "off",
    matlabChar "add_latency", matlabReal .double 1,
    matlabChar "conv_latency", matlabReal .double 1,
    matlabChar "bram_latency", matlabReal .double 2,
    matlabChar "bram_map", matlabChar "on",
    matlabChar "dsp48_adders", matlabChar "off",
    matlabChar "reg_retiming", matlabChar "on" ]

/-- Exact `state_args` from `bi_real_unscr_2x_init.m` line 61. -/
def biRealUnscr2xStateArgs (varargin : List MatlabValue) : List MatlabValue :=
  [ matlabChar "defaults", .cell [1, biRealUnscr2xDefaultsCell.length] biRealUnscr2xDefaultsCell,
    matlabChar "draw_version", matlabReal .double 1,
    matlabChar "vmc_parameter_version", matlabReal .double 1 ] ++ varargin

theorem strcmp_and_get_var_contracts :
    -- Standalone strcmp: positive (row char, 1x1 scalar cellstr) and negative (column char, nested cell, empty cell, non-char)
    matlabStrcmp "on" (matlabChar "on") = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "off"]) = false ∧
    matlabStrcmp "on" (.cell [0, 0] []) = false ∧
    matlabStrcmp "on" (matlabReal .double 1) = false ∧
    matlabStrcmp "on" (.char [2, 1] (asciiToUtf16 "on")) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) = false ∧
    matlabCharEq "" (.char [0, 0] []) = true ∧
    -- Cell-element get_var: positive odd-key lookup, first-key precedence, value-slot immunity, defaults fallback
    getVar "async" [matlabChar "async", matlabChar "on"] = some (matlabChar "on") ∧
    getVar "FFTSize" [matlabChar "FFTSize", matlabReal .double 5,
                      matlabChar "FFTSize", matlabReal .double 2] = some (matlabReal .double 5) ∧
    getVar "async" [matlabChar "other", matlabChar "async",
                    matlabChar "defaults", .cell [1, biRealUnscr2xDefaultsCell.length] biRealUnscr2xDefaultsCell] =
      some (matlabChar "off") ∧
    getVar "bram_map" [matlabChar "defaults", .cell [1, biRealUnscr2xDefaultsCell.length] biRealUnscr2xDefaultsCell] =
      some (matlabChar "on") ∧
    -- Cell-element get_var: negative cases (never unwraps nested cells or column char keys)
    getVar "async" [.cell [1, 1] [matlabChar "async"], matlabChar "on"] = none ∧
    getVar "bram_map" [.cell [1, 1] [matlabChar "defaults"],
                       .cell [1, biRealUnscr2xDefaultsCell.length] biRealUnscr2xDefaultsCell] = none ∧
    getVar "async" [.char [5, 1] (asciiToUtf16 "async"), matlabChar "on"] = none ∧
    getVar "missing_key" [matlabChar "defaults", .cell [1, biRealUnscr2xDefaultsCell.length] biRealUnscr2xDefaultsCell] =
      none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure SavedUserData where
  version : Option Nat
  stateHash : Option Nat
  snapshot : Option (List MatlabValue)
  parameters : List (String × MatlabValue)
  deriving BEq, Repr

def pairsToParams : List MatlabValue → List (String × MatlabValue)
  | .char _ units :: v :: rest =>
      (String.ofList (units.map Char.ofNat), v) :: pairsToParams rest
  | _ :: _ :: rest => pairsToParams rest
  | _ => []

def sameStateCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (stateArgs : List MatlabValue) (computedHash : Nat) : Bool :=
  if isLibrary then false
  else
    match ud with
    | none => false
    | some saved =>
      saved.version == some 3 &&
      saved.stateHash == some computedHash &&
      match saved.snapshot with
      | some snap =>
          sameValues (.cell [1, snap.length] snap) (.cell [1, stateArgs.length] stateArgs)
      | none => false

def saveStateRecord (isLibrary : Bool) (stateArgs : List MatlabValue)
    (paramArgs : List MatlabValue) (computedHash : Nat) : SavedUserData :=
  if isLibrary then
    { version := none, stateHash := none, snapshot := none, parameters := pairsToParams paramArgs }
  else
    { version := some 3, stateHash := some computedHash, snapshot := some stateArgs,
      parameters := pairsToParams paramArgs }

/-- Matches `casper_library/invalidate_state.m`: clears ONLY `ud.state` (`stateHash := none`),
leaving `version`, `snapshot`, and `parameters` intact while forcing `same_state` to miss. -/
def invalidateStateRecord (ud : Option SavedUserData) : Option SavedUserData :=
  ud.map fun s => { s with stateHash := none }

def saveStateApply (isLibrary separateKey userDataPersistent : Bool)
    (previous : Option SavedUserData) (stateArgs paramArgs : List MatlabValue)
    (computedHash : Nat) : Bool × Option SavedUserData :=
  let next := saveStateRecord isLibrary stateArgs paramArgs computedHash
  if separateKey && userDataPersistent then
    match previous with
    | some prev =>
      let sameMeta := prev.version == next.version && prev.stateHash == next.stateHash
      let sameKey := sameStateCheck isLibrary (some prev) stateArgs computedHash
      let sameParams :=
        prev.parameters.length == next.parameters.length &&
        next.parameters.all fun (name, val) =>
          match lookupField prev.parameters name with
          | some prevVal => valueClass prevVal == valueClass val && isequaln prevVal val
          | none => false
      if sameMeta && sameKey && sameParams then (false, some prev)
      else (true, some next)
    | none => (true, some next)
  else
    (true, some next)

def sameStateExactCheck (isLibrary : Bool) (ud : Option SavedUserData)
    (args : List MatlabValue) (computedHash : Nat) : Bool :=
  if !sameStateCheck isLibrary ud args computedHash then false
  else
    match ud with
    | none => false
    | some saved =>
      let expected := pairsToParams args
      saved.parameters.length == expected.length &&
      expected.all fun (name, val) =>
        match lookupField saved.parameters name with
        | some savedVal => valueClass savedVal == valueClass val && isequaln savedVal val
        | none => false

/-- Universal non-vacuous theorem: `invalidate_state` forces `same_state` to miss
for ANY prior `SavedUserData` (populated or otherwise) and ANY subsequent query,
while preserving `version`, `snapshot`, and `parameters`. -/
theorem invalidateState_always_misses (oldUd : SavedUserData) (isLibrary : Bool)
    (args : List MatlabValue) (h : Nat) :
    sameStateCheck isLibrary (invalidateStateRecord (some oldUd)) args h = false ∧
    invalidateStateRecord (some oldUd) = some { oldUd with stateHash := none } := by
  constructor
  · cases isLibrary <;> simp [sameStateCheck, invalidateStateRecord]
  · rfl

theorem cache_lifecycle_contracts :
    let args := biRealUnscr2xStateArgs [matlabChar "FFTSize", matlabReal .double 2, matlabChar "n_inputs", matlabReal .double 1]
    let argsInt32 := biRealUnscr2xStateArgs [matlabChar "FFTSize", matlabReal .int32 2, matlabChar "n_inputs", matlabReal .double 1]
    let paramDouble := [matlabChar "FFTSize", matlabReal .double 2]
    let paramInt32 := [matlabChar "FFTSize", matlabReal .int32 2]
    let saved := saveStateRecord false args args 42
    let savedSep := saveStateRecord false args paramDouble 42
    let invalidated := invalidateStateRecord (some saved)
    sameStateCheck false (some saved) args 42 = true ∧
    sameStateCheck true (some saved) args 42 = false ∧
    sameStateCheck false (some { saved with version := some 2 }) args 42 = false ∧
    sameStateCheck false (some saved) argsInt32 42 = false ∧
    sameStateCheck false invalidated args 42 = false ∧
    (invalidated.map fun s => s.stateHash) = some none ∧
    (invalidated.map fun s => s.snapshot) = some (some args) ∧
    (invalidated.map fun s => s.parameters) = some saved.parameters ∧
    sameStateExactCheck false (some saved) args 42 = true ∧
    sameStateExactCheck false (some { saved with parameters := pairsToParams argsInt32 }) args 42 = false ∧
    (saveStateApply false true true (some savedSep) args paramDouble 42).1 = false ∧
    (saveStateApply false true true (some savedSep) args paramInt32 42).1 = true ∧
    (saveStateApply false false true (some saved) args args 42).1 = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
         by decide, rfl, rfl,
         by decide, by decide,
         by decide, by decide, by decide⟩

/-! ### `reuse_block` preserved omitted parameters, handle lookup, and path escaping -/

structure BlockRecord where
  name : String
  source : String
  linkStatus : String := "resolved"
  params : List (String × String) := []
  deriving DecidableEq, BEq, Repr

def setParamOne (params : List (String × String)) (k v : String) : List (String × String) :=
  match params with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k' == k then (k, v) :: rest else (k', v') :: setParamOne rest k v

def applyParamUpdates (params updates : List (String × String)) : List (String × String) :=
  updates.foldl (fun acc (k, v) => setParamOne acc k v) params

def getParamStr (params : List (String × String)) (k : String) : Option String :=
  (params.find? (fun kv => kv.1 == k)).map Prod.snd

def escapeChildName (name : String) : String :=
  String.ofList (name.toList.flatMap fun ch => if ch == '/' then ['/', '/'] else [ch])

inductive ReuseOutcome where
  | block (record : BlockRecord)
  | multipleBlocksError
  deriving DecidableEq, BEq, Repr

/-- Exact `reuse_block.m` direct-child handle lookup and omitted-parameter preservation. -/
def reuseBlockHandles (found : List BlockRecord) (name refblk : String)
    (libDefaults updates : List (String × String)) (forceReuse : Bool := false) : ReuseOutcome :=
  match found with
  | [] =>
      .block { name := name, source := refblk, linkStatus := "resolved",
               params := applyParamUpdates libDefaults updates }
  | [blk] =>
      if blk.source == refblk || forceReuse then
        .block { blk with params := applyParamUpdates blk.params updates }
      else
        .block { name := name, source := refblk, linkStatus := "resolved",
                 params := applyParamUpdates libDefaults updates }
  | _ :: _ :: _ => .multipleBlocksError

theorem reuse_block_preserves_omitted_params :
    let prevReorder : BlockRecord :=
      { name := "reorder_even", source := "casper_library_reorder/reorder",
        params := [("n_bits", "32"), ("fanout_latency", "1"), ("map_latency", "1")] }
    let reusedReorder := reuseBlockHandles [prevReorder] "reorder_even" "casper_library_reorder/reorder"
      [("n_bits", "0"), ("fanout_latency", "0"), ("map_latency", "2")]
      [("map", "[0 1]"), ("map_latency", "1"), ("n_inputs", "1"), ("bram_latency", "2"),
       ("double_buffer", "0"), ("bram_map", "off")]
    let replacedBlock := reuseBlockHandles [prevReorder] "reorder_even" "built-in/Terminator"
      [("term_default", "on")] []
    let dupError := reuseBlockHandles [prevReorder, prevReorder] "reorder_even" "casper_library_reorder/reorder" [] []
    (match reusedReorder with
     | .block b => getParamStr b.params "n_bits" = some "32" ∧
                   getParamStr b.params "fanout_latency" = some "1" ∧
                   getParamStr b.params "bram_latency" = some "2"
     | .multipleBlocksError => False) ∧
    (match replacedBlock with
     | .block b => getParamStr b.params "n_bits" = none ∧
                   getParamStr b.params "term_default" = some "on"
     | .multipleBlocksError => False) ∧
    dupError = .multipleBlocksError ∧
    escapeChildName "a/b" = "a//b" := by
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ### Double widening, numeric literal forwarding, and short-circuit callback execution -/

/-- Exact `bi_real_unscr_2x_init.m` lines 91-98: scalar parameters are cast to
`double` before computing `output_latency = add_latency + conv_latency + 1` and
formatting child parameters via `num2str(...)`. -/
def outputLatencyDouble (addLat convLat : Int) : Int :=
  addLat + convLat + 1

def uint8SaturatingAdd (a b : Nat) : Nat := min 255 (a + b)

def syncDelayForwardedParams (p : Parameters) : List (String × String) :=
  [ ("ShowName", "on"),
    ("latency", toString (outputLatencyDouble p.addLatency p.convLatency)),
    ("reg_retiming", "on") ]

def enDelayForwardedParams (p : Parameters) : List (String × String) :=
  [ ("latency", toString (outputLatencyDouble p.addLatency p.convLatency)),
    ("reg_retiming", "on") ]

def hilbertForwardedParams (p : Parameters) : List (String × String) :=
  [ ("n_inputs", toString p.nInputs),
    ("BitWidth", toString p.nBits),
    ("bin_pt_in", toString p.binaryPoint),
    ("add_latency", toString p.addLatency),
    ("conv_latency", toString p.convLatency),
    ("misc", "off") ]

theorem double_widening_and_numeric_forwarding :
    let p : Parameters := { nInputs := 1, fftSize := 3, nBits := 18, binaryPoint := 17,
                            addLatency := 200, convLatency := 100, bramLatency := 2 }
    outputLatencyDouble 200 100 = 301 ∧
    uint8SaturatingAdd (uint8SaturatingAdd 200 100) 1 = 255 ∧
    getParamStr (syncDelayForwardedParams p) "latency" = some "301" ∧
    getParamStr (enDelayForwardedParams p) "latency" = some "301" ∧
    getParamStr (hilbertForwardedParams p) "BitWidth" = some "18" ∧
    getParamStr (hilbertForwardedParams p) "bin_pt_in" = some "17" ∧
    getParamStr (hilbertForwardedParams p) "add_latency" = some "200" ∧
    getParamStr (hilbertForwardedParams p) "conv_latency" = some "100" ∧
    getParamStr (hilbertForwardedParams p) "misc" = some "off" := by
  decide

inductive ChildFailure where
  | none
  | reorderEven
  | reorderOdd
  | hilbert
  deriving DecidableEq, BEq, Repr

inductive CallbackOutcome where
  | cacheHit
  | maskMismatch
  | emptyDrawn
  | reorderEvenError
  | reorderOddError
  | hilbertError
  | drawn
  deriving DecidableEq, BEq, Repr

structure CallbackState where
  outcome : CallbackOutcome
  userData : Option SavedUserData
  linesDeleted : Bool
  blocksCleaned : Bool
  stateSaved : Bool
  deriving BEq, Repr

/-- Ordered callback lifecycle of `bi_real_unscr_2x_init.m`:
1. `same_state(blk, state_args{:})` (returns early with `userData` unchanged on hit);
2. `check_mask_type(blk, 'bi_real_unscr_2x')`;
3. `munge_block` and 10 `get_var` lookups;
4. early empty branch (`FFTSize == 0 | n_inputs == 0`): `delete_lines` (which calls
   `invalidate_state`), `clean_blocks`, `save_state(blk, state_args{:})`;
5. `double` casts, `map_even`/`map_odd`, `even_latency`/`odd_latency`;
6. `delete_lines(blk)` -> `invalidate_state(blk)` BEFORE child `reuse_block`/`set_param`;
7. short-circuiting child callbacks (`reorder_even`, `reorder_odd`, `hilbert`);
8. `clean_blocks(blk)` and `save_state(blk, state_args{:})`. -/
def runInitCallback (isLibrary : Bool) (prevUd : Option SavedUserData)
    (stateArgs : List MatlabValue) (computedHash : Nat)
    (maskMatches : Bool) (isEmpty : Bool) (childFail : ChildFailure) : CallbackState :=
  if sameStateCheck isLibrary prevUd stateArgs computedHash then
    { outcome := .cacheHit, userData := prevUd,
      linesDeleted := false, blocksCleaned := false, stateSaved := false }
  else if !maskMatches then
    { outcome := .maskMismatch, userData := prevUd,
      linesDeleted := false, blocksCleaned := false, stateSaved := false }
  else if isEmpty then
    let invUd := invalidateStateRecord prevUd
    let (_, savedUd) := saveStateApply isLibrary false true invUd stateArgs stateArgs computedHash
    { outcome := .emptyDrawn, userData := savedUd,
      linesDeleted := true, blocksCleaned := true, stateSaved := true }
  else
    let invUd := invalidateStateRecord prevUd
    match childFail with
    | .reorderEven =>
        { outcome := .reorderEvenError, userData := invUd,
          linesDeleted := true, blocksCleaned := false, stateSaved := false }
    | .reorderOdd =>
        { outcome := .reorderOddError, userData := invUd,
          linesDeleted := true, blocksCleaned := false, stateSaved := false }
    | .hilbert =>
        { outcome := .hilbertError, userData := invUd,
          linesDeleted := true, blocksCleaned := false, stateSaved := false }
    | .none =>
        let (_, savedUd) := saveStateApply isLibrary false true invUd stateArgs stateArgs computedHash
        { outcome := .drawn, userData := savedUd,
          linesDeleted := true, blocksCleaned := true, stateSaved := true }

/-- Non-vacuous universal cache-clearing theorem: for ANY prior `SavedUserData`
(including a populated, previously matching cache) and ANY child callback failure
(`reorder_even`, `reorder_odd`, or `hilbert`), `delete_lines` invokes
`invalidate_state` before the child runs, so the aborted redraw leaves `stateHash = none`,
preserves `version`/`snapshot`/`parameters`, never calls `save_state`, and guarantees
`sameStateCheck = false` for all subsequent arguments and hashes. -/
theorem child_error_invalidates_general_cache (oldUd : SavedUserData)
    (stateArgs : List MatlabValue) (computedHash : Nat)
    (childFail : ChildFailure) (hfail : childFail ≠ .none)
    (hmiss : sameStateCheck false (some oldUd) stateArgs computedHash = false) :
    let res := runInitCallback false (some oldUd) stateArgs computedHash true false childFail
    res.userData = some { oldUd with stateHash := none } ∧
    res.linesDeleted = true ∧
    res.blocksCleaned = false ∧
    res.stateSaved = false ∧
    (∀ qArgs qHash, sameStateCheck false res.userData qArgs qHash = false) := by
  cases childFail with
  | none => contradiction
  | reorderEven =>
      simp only [runInitCallback, hmiss, Bool.false_eq_true, ite_false, Bool.not_true,
        invalidateStateRecord, Option.map_some, true_and]
      intro qArgs qHash
      simp [sameStateCheck]
  | reorderOdd =>
      simp only [runInitCallback, hmiss, Bool.false_eq_true, ite_false, Bool.not_true,
        invalidateStateRecord, Option.map_some, true_and]
      intro qArgs qHash
      simp [sameStateCheck]
  | hilbert =>
      simp only [runInitCallback, hmiss, Bool.false_eq_true, ite_false, Bool.not_true,
        invalidateStateRecord, Option.map_some, true_and]
      intro qArgs qHash
      simp [sameStateCheck]

/-- Concrete populated non-empty cache witness: a cache that hits on `prevArgs`
is invalidated on a subsequent failing redraw (e.g. `hilbert` error), forcing
even `prevArgs` to miss afterward while preserving `snapshot` and `parameters`. -/
theorem populated_cache_invalidated_on_child_error :
    let prevArgs := biRealUnscr2xStateArgs [matlabChar "FFTSize", matlabReal .double 3, matlabChar "n_inputs", matlabReal .double 1]
    let nextArgs := biRealUnscr2xStateArgs [matlabChar "FFTSize", matlabReal .double 4, matlabChar "n_inputs", matlabReal .double 1]
    let populated := saveStateRecord false prevArgs prevArgs 77
    let afterErr := runInitCallback false (some populated) nextArgs 88 true false .hilbert
    sameStateCheck false (some populated) prevArgs 77 = true ∧
    afterErr.outcome = .hilbertError ∧
    afterErr.stateSaved = false ∧
    sameStateCheck false afterErr.userData prevArgs 77 = false ∧
    sameStateCheck false afterErr.userData nextArgs 88 = false ∧
    (afterErr.userData.map fun s => s.snapshot) = some (some prevArgs) ∧
    (afterErr.userData.map fun s => s.parameters) = some populated.parameters := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl⟩

end Casper.BiRealUnscr2x
