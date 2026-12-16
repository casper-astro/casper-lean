import Std

/-!
Configuration and source-construction boundary for the exact catalog entry
`casper_library_downconverter/cosin`, based on
`6989d899ee09873333fdad1b6c182869bcfa027f` with the quarter-wave endpoint fix.

The active configuration below is a resolved integer/mode representation. `RawConfig`
retains signed integer parameters, including negative binary points. `resolveRaw` reports
adapter-domain limitations separately from source faults; its adapter checks are not a
claim about the order in which MATLAB or vendor primitives reject arbitrary expressions.
In particular, the signed storage exponent is normalized before conversion to `Nat`.
-/

namespace Casper.Blocks.CosinFamily

inductive Wave where
  | cos | negSin | negCos | sin
  deriving DecidableEq, Repr

def waveIndex : Wave → Nat
  | .cos => 0
  | .negSin => 1
  | .negCos => 2
  | .sin => 3

def waveName : Wave → String
  | .cos => "cos"
  | .negSin => "-sin"
  | .negCos => "-cos"
  | .sin => "sin"

def isCosine : Wave → Bool
  | .cos | .negCos => true
  | .negSin | .sin => false

theorem waveIndex_lt_four (w : Wave) : waveIndex w < 4 := by
  cases w <;> decide

inductive Memory where
  | block | distributed
  deriving DecidableEq, Repr

inductive Format where
  | fixed | single | custom
  deriving DecidableEq, Repr

/-- The source tests the evaluated radiobutton against the integer 2. -/
def selectFormat (floating : Bool) (selection : Int) : Format :=
  if floating then if selection = 2 then .custom else .single else .fixed

structure Config where
  output0 : Wave := .cos
  output1 : Wave := .negSin
  hasSecond : Bool := true
  indepTheta : Bool := false
  phaseNumerator : Int := 0
  phaseDenominator : Nat := 1
  fraction : Nat := 3
  store : Nat := 3
  tableBits : Nat := 5
  width : Nat := 18
  binaryPoint : Int := 17
  bramLatency : Nat := 2
  addLatency : Nat := 1
  muxLatency : Nat := 1
  negLatency : Nat := 1
  convLatency : Nat := 1
  packed : Bool := false
  misc : Bool := false
  memory : Memory := .block
  format : Format := .fixed
  expWidth : Nat := 8
  fracWidth : Nat := 24
  deriving DecidableEq, Repr

/-- Fallback values in `cosin_init.m:47–73`; these differ from the library mask. -/
def initializerDefaults : Config := {}

/-- Mask/library values in `casper_library_downconverter_initialize.m:59–84,383`. -/
def libraryDefaults : Config :=
  { output0 := .sin, output1 := .cos, fraction := 0, store := 0,
    tableBits := 0, bramLatency := 1 }

def correctedStore (c : Config) : Nat :=
  if c.store < c.fraction ∨ (c.fraction ≤ 2 ∧ 2 < c.store)
  then c.fraction else c.store

/-- The three source branches all force the same storage/packing pair. -/
def forceFullStorage (c : Config) : Bool :=
  decide (c.tableBits + c.fraction < 3 ∨ 2 < c.fraction ∨ c.phaseNumerator ≠ 0)

def normalizedStore (c : Config) : Nat :=
  if forceFullStorage c then c.fraction else correctedStore c

def normalizedPacked (c : Config) : Bool := c.packed || forceFullStorage c

structure Geometry where
  store : Nat
  packed : Bool
  fullBits : Nat
  lookupBits : Nat
  lookup0 : Wave
  lookup1 : Wave
  deriving DecidableEq, Repr

def wideFixed (c : Config) : Bool := c.format == .fixed && c.width > 32

def negativeBasis (w : Wave) : Wave := if isCosine w then .negCos else .negSin

def useSymmetry (c : Config) : Bool :=
  !normalizedPacked c || normalizedStore c > c.fraction

def negativeRail (c : Config) : Bool :=
  wideFixed c && useSymmetry c && (normalizedStore c == 1 || normalizedStore c == 2)

def needsEndpoint (c : Config) : Bool :=
  normalizedStore c == 2 && useSymmetry c

def selectLookup (c : Config) (w : Wave) : Wave :=
  if negativeRail c then negativeBasis w else w

def derive (c : Config) : Geometry :=
  let s := normalizedStore c
  let p := normalizedPacked c
  let basis := if s = 2 then Wave.sin else Wave.cos
  { store := s, packed := p, fullBits := c.tableBits + c.fraction,
    lookupBits := c.tableBits + c.fraction - s,
    lookup0 := selectLookup c (if p then c.output0 else basis),
    lookup1 := selectLookup c (if p then c.output1 else basis) }

def addressBits (c : Config) : Nat :=
  if (derive c).packed && (derive c).store == c.fraction then c.tableBits
  else (derive c).fullBits

def difference (c : Config) : Nat := addressBits c - (derive c).lookupBits

def paired (c : Config) : Bool :=
  (derive c).packed && c.format == .fixed && c.hasSecond && !c.indepTheta && !wideFixed c

def lookupDepth (c : Config) : Nat := 2 ^ (derive c).lookupBits

/-- Independent staged presentation following lines 182–218 in source order. -/
def stagedStorage (c : Config) : Nat × Bool :=
  let s0 := correctedStore c
  let s1 := if c.tableBits + c.fraction < 3 then c.fraction else s0
  let p1 := if c.tableBits + c.fraction < 3 then true else c.packed
  let s2 := if 2 < c.fraction then c.fraction else s1
  let p2 := if 2 < c.fraction then true else p1
  let s3 := if c.phaseNumerator ≠ 0 then c.fraction else s2
  let p3 := if c.phaseNumerator ≠ 0 then true else p2
  (s3, p3)

theorem derive_storage_matches_source_stages (c : Config) :
    ((derive c).store, (derive c).packed) = stagedStorage c := by
  by_cases hsmall : c.tableBits + c.fraction < 3 <;>
    by_cases hfraction : 2 < c.fraction <;>
    by_cases hphase : c.phaseNumerator ≠ 0 <;>
    simp [derive, normalizedStore, normalizedPacked, forceFullStorage,
      stagedStorage, hsmall, hfraction, hphase]

theorem normalizedStore_ge_fraction (c : Config) : c.fraction ≤ (derive c).store := by
  simp only [derive]
  unfold normalizedStore
  split
  · exact Nat.le_refl _
  · unfold correctedStore
    split
    · exact Nat.le_refl _
    · omega

theorem normalizedStore_le_fullBits (c : Config) :
    (derive c).store ≤ (derive c).fullBits := by
  by_cases hf : c.tableBits + c.fraction < 3 ∨ 2 < c.fraction ∨
      c.phaseNumerator ≠ 0
  · simp [derive, normalizedStore, forceFullStorage, hf] <;> omega
  · by_cases hs : c.store < c.fraction ∨ (c.fraction ≤ 2 ∧ 2 < c.store)
    · simp [derive, normalizedStore, forceFullStorage, hf, correctedStore, hs] <;> omega
    · simp [derive, normalizedStore, forceFullStorage, hf, correctedStore, hs] <;> omega

/-- The endpoint slice always has the quarter-wave reflection mux to tap. -/
theorem needsEndpoint_difference (c : Config) (h : needsEndpoint c = true) :
    difference c = 2 := by
  have hs : normalizedStore c = 2 := eq_of_beq (Bool.and_eq_true_iff.mp h).1
  have hu := (Bool.and_eq_true_iff.mp h).2
  have hd : (normalizedPacked c && normalizedStore c == c.fraction) = false := by
    cases hp : normalizedPacked c
    · rfl
    · simp [useSymmetry, hp] at hu
      simp [Nat.ne_of_gt hu]
  have hb := normalizedStore_le_fullBits c
  rw [hs] at hd
  simp only [difference, addressBits, derive, hd, Bool.false_eq_true, ↓reduceIte, hs] at hb ⊢
  omega

theorem normalized_partition (c : Config) :
    ((derive c).store = c.fraction ∧ (derive c).packed = true) ∨
      (c.fraction ≤ (derive c).store ∧ (derive c).store ≤ 2 ∧
       3 ≤ (derive c).fullBits ∧ c.phaseNumerator = 0) := by
  by_cases h : c.tableBits + c.fraction < 3 ∨ 2 < c.fraction ∨
      c.phaseNumerator ≠ 0
  · left
    simp [derive, normalizedStore, normalizedPacked, forceFullStorage, h]
  · right
    by_cases hs : c.store < c.fraction ∨ (c.fraction ≤ 2 ∧ 2 < c.store)
    · simp [derive, normalizedStore, forceFullStorage, h, correctedStore, hs] <;> omega
    · simp [derive, normalizedStore, forceFullStorage, h, correctedStore, hs] <;> omega

theorem lookupBits_positive (c : Config) (ht : 0 < c.tableBits)
    : 0 < (derive c).lookupBits := by
  have hp := normalized_partition c
  simp only [derive] at hp ⊢
  rcases hp with h | h <;> omega

def addressLatency (c : Config) : Nat := c.addLatency + c.muxLatency + c.convLatency

def outputConvertLatency (c : Config) : Nat :=
  if c.format = .fixed then 0 else c.convLatency

def finalLatency (c : Config) : Nat := c.negLatency + c.muxLatency

def totalLatency (c : Config) : Nat :=
  addressLatency c + c.bramLatency + outputConvertLatency c + finalLatency c

def resolvedExpWidth (c : Config) : Nat := if c.format = .custom then c.expWidth else 8
def resolvedFracWidth (c : Config) : Nat := if c.format = .custom then c.fracWidth else 24

theorem fixed_latency (c : Config) (h : c.format = .fixed) :
    totalLatency c = c.addLatency + c.muxLatency + c.convLatency +
      c.bramLatency + c.negLatency + c.muxLatency := by
  simp [totalLatency, addressLatency, outputConvertLatency, finalLatency, h, Nat.add_assoc]

theorem floating_latency (c : Config) (h : c.format ≠ .fixed) :
    totalLatency c = c.addLatency + c.muxLatency + c.convLatency +
      c.bramLatency + c.convLatency + c.negLatency + c.muxLatency ∧ outputConvertLatency c = c.convLatency := by
  simp [totalLatency, addressLatency, outputConvertLatency, finalLatency, h, Nat.add_assoc]

inductive SourceFault where
  | wordTooWide | inexactOffset
  deriving DecidableEq, Repr

/-- Limit checks of draw_fixed_waveform_rom and doubles2unsigned. -/
def sourceFault (c : Config) : Option SourceFault :=
  if c.tableBits = 0 ∨ c.format ≠ .fixed then none
  else if 64 < c.width then some .wordTooWide
  else if (paired c ∨ ((derive c).packed = false ∧ 53 < c.width)) ∧
      2^53 ≤ c.binaryPoint.natAbs then some .inexactOffset
  else none

structure RawConfig where
  output0 : Wave := .cos
  output1 : Option Wave := some .negSin
  indepTheta : Bool := false
  phaseNumerator : Int := 0
  phaseDenominator : Int := 1
  fraction : Int := 3
  store : Int := 3
  tableBits : Int := 5
  width : Int := 18
  binaryPoint : Int := 17
  bramLatency : Int := 2
  addLatency : Int := 1
  muxLatency : Int := 1
  negLatency : Int := 1
  convLatency : Int := 1
  packed : Bool := false
  misc : Bool := false
  memory : Memory := .block
  format : Format := .fixed
  expWidth : Int := 8
  fracWidth : Int := 24
  deriving DecidableEq, Repr

/-- Signed normalization precedes `toNat`; e.g. store=-1, fraction=0 resolves to 0. -/
def rawNormalizedStore (r : RawConfig) : Int :=
  let s := if r.store < r.fraction ∨ (r.fraction ≤ 2 ∧ 2 < r.store)
    then r.fraction else r.store
  if r.tableBits + r.fraction < 3 ∨ 2 < r.fraction ∨ r.phaseNumerator ≠ 0
    then r.fraction else s

def rawNormalizedPacked (r : RawConfig) : Bool :=
  r.packed || decide
    (r.tableBits + r.fraction < 3 ∨ 2 < r.fraction ∨ r.phaseNumerator ≠ 0)

inductive AdapterError where
  | negativeTableBits | negativeFraction | nonpositiveWidth | nonpositivePhaseDenominator
  | negativeLatency | nonpositiveFloatingWidths
  deriving DecidableEq, Repr

inductive RawResolution where
  | empty
  | adapterInvalid (reason : AdapterError)
  | sourceFault (reason : SourceFault)
  | active (config : Config)
  deriving DecidableEq, Repr

/-- The exact value adaptation, separately named for the result characterization. -/
def rawActiveConfig (r : RawConfig) (out1 : Wave) : Config :=
  { output0 := r.output0, output1 := out1, hasSecond := r.output1.isSome, indepTheta := r.indepTheta,
    phaseNumerator := r.phaseNumerator, phaseDenominator := r.phaseDenominator.toNat,
    fraction := r.fraction.toNat, store := (rawNormalizedStore r).toNat,
    tableBits := r.tableBits.toNat, width := r.width.toNat,
    binaryPoint := r.binaryPoint, bramLatency := r.bramLatency.toNat,
    addLatency := r.addLatency.toNat, muxLatency := r.muxLatency.toNat,
    negLatency := r.negLatency.toNat, convLatency := r.convLatency.toNat,
    packed := rawNormalizedPacked r, misc := r.misc, memory := r.memory, format := r.format,
    expWidth := if r.format = .custom then r.expWidth.toNat else 8,
    fracWidth := if r.format = .custom then r.fracWidth.toNat else 24 }

def adapt (r : RawConfig) : Config := rawActiveConfig r (r.output1.getD r.output0)

/--
Resolved-domain adapter, not an emulation of MATLAB's validation sequence. Empty template
configuration is represented first. Active-only restrictions retain distinct adapter errors.
Floating widths are ignored and canonicalized to 8/24 except for the custom mode.
-/
def resolveRaw (r : RawConfig) : RawResolution :=
  if r.tableBits = 0 then .empty
  else if r.tableBits < 0 then .adapterInvalid .negativeTableBits
  else if r.fraction < 0 then .adapterInvalid .negativeFraction
  else if r.width ≤ 0 then .adapterInvalid .nonpositiveWidth
  else if r.phaseDenominator ≤ 0 then .adapterInvalid .nonpositivePhaseDenominator
  else if r.bramLatency < 0 ∨ r.addLatency < 0 ∨ r.muxLatency < 0 ∨
      r.negLatency < 0 ∨ r.convLatency < 0 then .adapterInvalid .negativeLatency
  else if r.format = .custom ∧ (r.expWidth ≤ 0 ∨ r.fracWidth ≤ 0) then
    .adapterInvalid .nonpositiveFloatingWidths
  else match sourceFault (adapt r) with
    | some fault => .sourceFault fault
    | none => .active (adapt r)

theorem raw_empty_first (r : RawConfig) (h : r.tableBits = 0) : resolveRaw r = .empty := by
  simp [resolveRaw, h]

theorem raw_negative_store_normalizes (r : RawConfig) (hf : 0 ≤ r.fraction)
    (hs : r.store < 0) : rawNormalizedStore r = r.fraction := by
  have h : r.store < r.fraction := by omega
  simp [rawNormalizedStore, h]

theorem negative_binary_point_preserved :
    resolveRaw { tableBits := 3, fraction := 0, store := -1, binaryPoint := -2 } =
      .active { tableBits := 3, fraction := 0, store := 0, binaryPoint := -2 } := by
  decide

theorem library_default_empty :
    resolveRaw { output0 := .sin, output1 := some .cos, tableBits := 0, fraction := 0, store := 0, bramLatency := 1 } = .empty := by decide

theorem small_active_direct :
    resolveRaw { tableBits := 1, fraction := 0, store := 0 } =
      .active { tableBits := 1, fraction := 0, store := 0, packed := true } := by decide

theorem none_active :
    resolveRaw { output1 := none, tableBits := 3, fraction := 0, store := 0 } =
      .active { output1 := .cos, hasSecond := false, tableBits := 3, fraction := 0, store := 0 } := by decide

theorem wide_active :
    resolveRaw { tableBits := 3, fraction := 0, store := 0, packed := true, width := 64 } =
      .active { tableBits := 3, fraction := 0, store := 0, packed := true, width := 64 } ∧
    resolveRaw { width := 65 } = .sourceFault .wordTooWide := by decide

theorem fallback_forces_packing :
    (derive initializerDefaults).store = 3 ∧ (derive initializerDefaults).packed = true ∧
      (derive initializerDefaults).lookupBits = 5 := by decide

/--
Domain of the binary floating reference used by the arithmetic module. Every positive
custom exponent/precision pair, including one-bit fields, has explicit reference
semantics. The total interpreter is also defined outside this domain. This predicate
does not assert vendor legality or a vendor rounding/NaN policy.
-/
def referenceNumericDomain (c : Config) : Prop :=
  c.format = .fixed ∨ (0 < resolvedExpWidth c ∧ 0 < resolvedFracWidth c)

theorem raw_custom_one_is_active :
    resolveRaw { tableBits := 3, fraction := 0, store := 0, format := .custom, expWidth := 1, fracWidth := 1 } =
      .active { tableBits := 3, fraction := 0, store := 0, format := .custom, expWidth := 1, fracWidth := 1 } := by decide

theorem positive_custom_inside_reference_numeric_domain :
    referenceNumericDomain { format := .custom, expWidth := 1, fracWidth := 1 } := by
  simp [referenceNumericDomain, resolvedExpWidth, resolvedFracWidth]

theorem smallest_active_quarter_witness :
    resolveRaw { tableBits := 1, fraction := 2, store := 2 } =
      .active { tableBits := 1, fraction := 2, store := 2 } := by decide

theorem rawNormalizedStore_nonnegative (r : RawConfig) (hf : 0 ≤ r.fraction) :
    0 ≤ rawNormalizedStore r := by
  by_cases h : r.tableBits + r.fraction < 3 ∨ 2 < r.fraction ∨ r.phaseNumerator ≠ 0
  · simp [rawNormalizedStore, h, hf]
  · by_cases hs : r.store < r.fraction ∨ (r.fraction ≤ 2 ∧ 2 < r.store)
    · simp [rawNormalizedStore, h, hs, hf]
    · simp [rawNormalizedStore, h, hs] <;> omega

/--
An unbounded collection of raw active configurations, across all output functions,
memory/format/interface modes, signed binary points, and signed storage requests.
Setting fraction=0 with requestedStore=0/1/2 covers full/half/quarter storage;
fraction=k+3 covers every deeper requested cycle fraction and its forced packing.
-/
def activeRawWitness (tableExtra fraction : Nat) (requestedStore binaryPoint : Int)
    (out0 out1 : Wave) (independent packed misc : Bool) (memory : Memory)
    (format : Format) : RawConfig :=
  { output0 := out0, output1 := some out1, tableBits := ((tableExtra + 3 : Nat) : Int),
    fraction := (fraction : Int), store := requestedStore, binaryPoint := binaryPoint,
    indepTheta := independent, packed := packed, misc := misc,
    memory := memory, format := format }

theorem activeRawWitness_resolves (tableExtra fraction : Nat)
    (requestedStore binaryPoint : Int) (out0 out1 : Wave)
    (independent packed misc : Bool) (memory : Memory) (format : Format) :
    binaryPoint.natAbs < 2^53 → ∃ c, resolveRaw (activeRawWitness tableExtra fraction requestedStore binaryPoint
        out0 out1 independent packed misc memory format) = .active c ∧
      c.format = format ∧ c.binaryPoint = binaryPoint ∧ referenceNumericDomain c := by
  intro hbp
  have ht : (tableExtra : Int) + 3 ≠ 0 := by omega
  have hn : ¬ (tableExtra : Int) + 3 < 0 := by omega
  have hf : ¬ (fraction : Int) < 0 := by omega
  cases format <;>
    simp [activeRawWitness, resolveRaw, ht, hn, hf, adapt, rawActiveConfig, sourceFault, Nat.not_le.mpr hbp,
      referenceNumericDomain, resolvedExpWidth, resolvedFracWidth]

/--
Independent active-input domain of the resolved adapter. These are representation
conditions, not assertions about MATLAB's or a vendor's validation order. The
signed `store` and `binaryPoint` fields are intentionally unrestricted here.
-/
def rawAdapterDomain (r : RawConfig) : Prop :=
  0 < r.tableBits ∧ 0 ≤ r.fraction ∧ 0 < r.width ∧ 0 < r.phaseDenominator ∧
  0 ≤ r.bramLatency ∧ 0 ≤ r.addLatency ∧ 0 ≤ r.muxLatency ∧
  0 ≤ r.negLatency ∧ 0 ≤ r.convLatency ∧
  (r.format = .custom → 0 < r.expWidth ∧ 0 < r.fracWidth)

def rawActiveInputs (r : RawConfig) : Prop :=
  rawAdapterDomain r ∧ sourceFault (adapt r) = none

private theorem resolveRaw_ne_empty (r : RawConfig) (ht : r.tableBits ≠ 0) :
    resolveRaw r ≠ .empty := by
  intro h
  simp only [resolveRaw, ht, ↓reduceIte] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> contradiction

theorem resolveRaw_empty_iff (r : RawConfig) :
    resolveRaw r = .empty ↔ r.tableBits = 0 := by
  constructor
  · intro h
    by_cases ht : r.tableBits = 0
    · exact ht
    · exact False.elim (resolveRaw_ne_empty r ht h)
  · exact raw_empty_first r

private theorem rawAdapterDomain_of_active (r : RawConfig) (c : Config)
    (h : resolveRaw r = .active c) : rawAdapterDomain r := by
  have h0 : r.tableBits ≠ 0 := by
    intro hz
    simp [resolveRaw, hz] at h
  have ht : ¬ r.tableBits < 0 := by
    intro hn
    simp [resolveRaw, h0, hn] at h
  have hf : ¬ r.fraction < 0 := by
    intro hn
    simp [resolveRaw, h0, ht, hn] at h
  have hw : ¬ r.width ≤ 0 := by
    intro hn
    simp [resolveRaw, h0, ht, hf, hn] at h
  have hd : ¬ r.phaseDenominator ≤ 0 := by
    intro hn
    simp [resolveRaw, h0, ht, hf, hw, hn] at h
  have hl : ¬ (r.bramLatency < 0 ∨ r.addLatency < 0 ∨ r.muxLatency < 0 ∨
      r.negLatency < 0 ∨ r.convLatency < 0) := by
    intro hn
    simp [resolveRaw, h0, ht, hf, hw, hd, hn] at h
  have hc : ¬ (r.format = .custom ∧ (r.expWidth ≤ 0 ∨ r.fracWidth ≤ 0)) := by
    intro hn
    simp [resolveRaw, h0, ht, hf, hw, hd, hl, hn] at h
  have hcustom : r.format = .custom → 0 < r.expWidth ∧ 0 < r.fracWidth := by
    intro he
    simp only [he, true_and] at hc
    omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hcustom⟩

/-- Inside the adapter domain only source-construction outcomes remain. -/
theorem resolveRaw_of_adapter_domain (r : RawConfig) (h : rawAdapterDomain r) :
    resolveRaw r =
      (match sourceFault (adapt r) with
       | some e => .sourceFault e
       | none => .active (adapt r)) := by
  rcases h with ⟨ht, hf, hw, hd, hb, ha, hm, hn, hc, hcustom⟩
  have h0 : r.tableBits ≠ 0 := by omega
  have ht' : ¬ r.tableBits < 0 := by omega
  have hf' : ¬ r.fraction < 0 := by omega
  have hw' : ¬ r.width ≤ 0 := by omega
  have hd' : ¬ r.phaseDenominator ≤ 0 := by omega
  have hl : ¬ (r.bramLatency < 0 ∨ r.addLatency < 0 ∨ r.muxLatency < 0 ∨
      r.negLatency < 0 ∨ r.convLatency < 0) := by omega
  have hformat : ¬ (r.format = .custom ∧ (r.expWidth ≤ 0 ∨ r.fracWidth ≤ 0)) := by
    rintro ⟨he, hbad⟩
    have := hcustom he
    omega
  simp [resolveRaw, h0, ht', hf', hw', hd', hl, hformat]

theorem resolveRaw_active_value (r : RawConfig) (h : rawActiveInputs r) :
    resolveRaw r = .active (adapt r) := by
  rw [resolveRaw_of_adapter_domain r h.1, h.2]

theorem resolveRaw_active_characterization (r : RawConfig) (c : Config) :
    resolveRaw r = .active c ↔ rawActiveInputs r ∧ c = adapt r := by
  constructor
  · intro h
    have hd := rawAdapterDomain_of_active r c h
    rw [resolveRaw_of_adapter_domain r hd] at h
    cases he : sourceFault (adapt r) <;> simp [he] at h
    exact ⟨⟨hd, he⟩, h.symm⟩
  · rintro ⟨hv, rfl⟩
    exact resolveRaw_active_value r hv

theorem resolveRaw_active_iff (r : RawConfig) :
    (∃ c, resolveRaw r = .active c) ↔ rawActiveInputs r := by
  simp [resolveRaw_active_characterization]

theorem resolveRaw_active_has_no_source_fault (r : RawConfig) (c : Config)
    (h : resolveRaw r = .active c) : sourceFault c = none := by
  rcases (resolveRaw_active_characterization r c).mp h with ⟨hv, rfl⟩
  exact hv.2

/-- Active source execution has positive address/output widths, a defined rational
phase, and every numeric field required by the chosen reference format. -/
theorem resolveRaw_active_domain (r : RawConfig) (c : Config)
    (h : resolveRaw r = .active c) :
    0 < c.tableBits ∧ referenceNumericDomain c ∧ 0 < c.width ∧
      0 < c.phaseDenominator := by
  rcases (resolveRaw_active_characterization r c).mp h with
    ⟨hv, rfl⟩
  unfold adapt
  rcases hv.1 with ⟨ht, _hf, hw, hd, _hb, _ha, _hm, _hn, _hc, hcustom⟩
  have htNat : 0 < r.tableBits.toNat := by omega
  have hwNat : 0 < r.width.toNat := by omega
  have hdNat : 0 < r.phaseDenominator.toNat := by omega
  refine ⟨htNat, ?_, hwNat, hdNat⟩
  cases he : r.format with
  | fixed => exact Or.inl he
  | single =>
    simp [referenceNumericDomain, rawActiveConfig, he,
      resolvedExpWidth, resolvedFracWidth]
  | custom =>
    rcases hcustom he with ⟨hePositive, hpPositive⟩
    have heNat : 0 < r.expWidth.toNat := by omega
    have hpNat : 0 < r.fracWidth.toNat := by omega
    simp [referenceNumericDomain, rawActiveConfig, he,
      resolvedExpWidth, resolvedFracWidth, heNat, hpNat]

theorem adapter_and_source_faults_distinct (a : AdapterError) (s : SourceFault) :
    RawResolution.adapterInvalid a ≠ RawResolution.sourceFault s := by
  intro h
  cases h

/-- Exhaustive outcomes keep adapter rejection, source obstruction, and active execution apart. -/
theorem resolveRaw_result_partition (r : RawConfig) :
    (resolveRaw r = .empty ∧ r.tableBits = 0) ∨
    (∃ a, resolveRaw r = .adapterInvalid a) ∨
    (∃ s, resolveRaw r = .sourceFault s) ∨
    (∃ c, resolveRaw r = .active c ∧ rawActiveInputs r ∧ sourceFault c = none) := by
  cases h : resolveRaw r with
  | empty => exact Or.inl ⟨rfl, (resolveRaw_empty_iff r).mp h⟩
  | adapterInvalid a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | sourceFault s => exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))
  | active c =>
    exact Or.inr (Or.inr (Or.inr ⟨c, rfl, (resolveRaw_active_iff r).mp ⟨c, h⟩,
      resolveRaw_active_has_no_source_fault r c h⟩))

/- Exact source equations for local constructors and their compositions. -/

theorem selectFormat_equation (floating : Bool) (selection : Int) :
    selectFormat floating selection = (show Format from
      if floating then if selection = 2 then .custom else .single else .fixed) := rfl

theorem initializerDefaults_equation :
    initializerDefaults  = (show Config from
      {}) := rfl

theorem libraryDefaults_equation :
    libraryDefaults  = (show Config from
      { output0 := .sin, output1 := .cos, fraction := 0, store := 0,
        tableBits := 0, bramLatency := 1 }) := rfl

theorem correctedStore_equation (c : Config) :
    correctedStore c = (show Nat from
      if c.store < c.fraction ∨ (c.fraction ≤ 2 ∧ 2 < c.store)
      then c.fraction else c.store) := rfl

theorem forceFullStorage_equation (c : Config) :
    forceFullStorage c = (show Bool from
      decide (c.tableBits + c.fraction < 3 ∨ 2 < c.fraction ∨ c.phaseNumerator ≠ 0)) := rfl

theorem normalizedStore_equation (c : Config) :
    normalizedStore c = (show Nat from
      if forceFullStorage c then c.fraction else correctedStore c) := rfl

theorem normalizedPacked_equation (c : Config) :
    normalizedPacked c = (show Bool from
      c.packed || forceFullStorage c) := rfl

theorem wideFixed_equation (c : Config) :
    wideFixed c = (show Bool from
      c.format == .fixed && c.width > 32) := rfl

theorem negativeBasis_equation (w : Wave) :
    negativeBasis w = (show Wave from
      if isCosine w then .negCos else .negSin) := rfl

theorem useSymmetry_equation (c : Config) :
    useSymmetry c = (show Bool from
      !normalizedPacked c || normalizedStore c > c.fraction) := rfl

theorem negativeRail_equation (c : Config) :
    negativeRail c = (show Bool from
      wideFixed c && useSymmetry c && (normalizedStore c == 1 || normalizedStore c == 2)) := rfl

theorem needsEndpoint_equation (c : Config) :
    needsEndpoint c = (show Bool from
      normalizedStore c == 2 && useSymmetry c) := rfl

theorem selectLookup_equation (c : Config) (w : Wave) :
    selectLookup c w = (show Wave from
      if negativeRail c then negativeBasis w else w) := rfl

theorem derive_equation (c : Config) :
    derive c = (show Geometry from
      let s := normalizedStore c
      let p := normalizedPacked c
      let basis := if s = 2 then Wave.sin else Wave.cos
      { store := s, packed := p, fullBits := c.tableBits + c.fraction,
        lookupBits := c.tableBits + c.fraction - s,
        lookup0 := selectLookup c (if p then c.output0 else basis),
        lookup1 := selectLookup c (if p then c.output1 else basis) }) := rfl

theorem addressBits_equation (c : Config) :
    addressBits c = (show Nat from
      if (derive c).packed && (derive c).store == c.fraction then c.tableBits
      else (derive c).fullBits) := rfl

theorem difference_equation (c : Config) :
    difference c = (show Nat from
      addressBits c - (derive c).lookupBits) := rfl

theorem paired_equation (c : Config) :
    paired c = (show Bool from
      (derive c).packed && c.format == .fixed && c.hasSecond && !c.indepTheta && !wideFixed c) := rfl

theorem lookupDepth_equation (c : Config) :
    lookupDepth c = (show Nat from
      2 ^ (derive c).lookupBits) := rfl

theorem stagedStorage_equation (c : Config) :
    stagedStorage c = (show Nat × Bool from
      let s0 := correctedStore c
      let s1 := if c.tableBits + c.fraction < 3 then c.fraction else s0
      let p1 := if c.tableBits + c.fraction < 3 then true else c.packed
      let s2 := if 2 < c.fraction then c.fraction else s1
      let p2 := if 2 < c.fraction then true else p1
      let s3 := if c.phaseNumerator ≠ 0 then c.fraction else s2
      let p3 := if c.phaseNumerator ≠ 0 then true else p2
      (s3, p3)) := rfl

theorem addressLatency_equation (c : Config) :
    addressLatency c = (show Nat from
      c.addLatency + c.muxLatency + c.convLatency) := rfl

theorem outputConvertLatency_equation (c : Config) :
    outputConvertLatency c = (show Nat from
      if c.format = .fixed then 0 else c.convLatency) := rfl

theorem finalLatency_equation (c : Config) :
    finalLatency c = (show Nat from
      c.negLatency + c.muxLatency) := rfl

theorem totalLatency_equation (c : Config) :
    totalLatency c = (show Nat from
      addressLatency c + c.bramLatency + outputConvertLatency c + finalLatency c) := rfl

theorem resolvedExpWidth_equation (c : Config) :
    resolvedExpWidth c = (show Nat from
      if c.format = .custom then c.expWidth else 8) := rfl

theorem resolvedFracWidth_equation (c : Config) :
    resolvedFracWidth c = (show Nat from
      if c.format = .custom then c.fracWidth else 24) := rfl

theorem sourceFault_equation (c : Config) :
    sourceFault c = (show Option SourceFault from
      if c.tableBits = 0 ∨ c.format ≠ .fixed then none
      else if 64 < c.width then some .wordTooWide
      else if (paired c ∨ ((derive c).packed = false ∧ 53 < c.width)) ∧
          2^53 ≤ c.binaryPoint.natAbs then some .inexactOffset
      else none) := rfl

theorem rawNormalizedStore_equation (r : RawConfig) :
    rawNormalizedStore r = (show Int from
      let s := if r.store < r.fraction ∨ (r.fraction ≤ 2 ∧ 2 < r.store)
        then r.fraction else r.store
      if r.tableBits + r.fraction < 3 ∨ 2 < r.fraction ∨ r.phaseNumerator ≠ 0
        then r.fraction else s) := rfl

theorem rawNormalizedPacked_equation (r : RawConfig) :
    rawNormalizedPacked r = (show Bool from
      r.packed || decide
        (r.tableBits + r.fraction < 3 ∨ 2 < r.fraction ∨ r.phaseNumerator ≠ 0)) := rfl

theorem rawActiveConfig_equation (r : RawConfig) (out1 : Wave) :
    rawActiveConfig r out1 = (show Config from
      { output0 := r.output0, output1 := out1, hasSecond := r.output1.isSome, indepTheta := r.indepTheta,
        phaseNumerator := r.phaseNumerator, phaseDenominator := r.phaseDenominator.toNat,
        fraction := r.fraction.toNat, store := (rawNormalizedStore r).toNat,
        tableBits := r.tableBits.toNat, width := r.width.toNat,
        binaryPoint := r.binaryPoint, bramLatency := r.bramLatency.toNat,
        addLatency := r.addLatency.toNat, muxLatency := r.muxLatency.toNat,
        negLatency := r.negLatency.toNat, convLatency := r.convLatency.toNat,
        packed := rawNormalizedPacked r, misc := r.misc, memory := r.memory, format := r.format,
        expWidth := if r.format = .custom then r.expWidth.toNat else 8,
        fracWidth := if r.format = .custom then r.fracWidth.toNat else 24 }) := rfl

theorem adapt_equation (r : RawConfig) :
    adapt r = (show Config from
      rawActiveConfig r (r.output1.getD r.output0)) := rfl

theorem resolveRaw_equation (r : RawConfig) :
    resolveRaw r = (show RawResolution from
      if r.tableBits = 0 then .empty
      else if r.tableBits < 0 then .adapterInvalid .negativeTableBits
      else if r.fraction < 0 then .adapterInvalid .negativeFraction
      else if r.width ≤ 0 then .adapterInvalid .nonpositiveWidth
      else if r.phaseDenominator ≤ 0 then .adapterInvalid .nonpositivePhaseDenominator
      else if r.bramLatency < 0 ∨ r.addLatency < 0 ∨ r.muxLatency < 0 ∨
          r.negLatency < 0 ∨ r.convLatency < 0 then .adapterInvalid .negativeLatency
      else if r.format = .custom ∧ (r.expWidth ≤ 0 ∨ r.fracWidth ≤ 0) then
        .adapterInvalid .nonpositiveFloatingWidths
      else match sourceFault (adapt r) with
        | some fault => .sourceFault fault
        | none => .active (adapt r)) := rfl

theorem rawActiveInputs_equation (r : RawConfig) :
    rawActiveInputs r = (show Prop from
      rawAdapterDomain r ∧ sourceFault (adapt r) = none) := rfl

end Casper.Blocks.CosinFamily
