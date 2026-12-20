import CasperLean.Blocks.ComplexConjFullConfig

/-!
Resolved integer frontend for the fixed `mirror_spectrum` initializer. Floating
format normalization precedes the parent width calculation. The effective DSP
conjugate latency is shared by every parent timing expression, and the selector
replica depth is capped by the available data delay.

The diagnostic cases delimit the represented integer/primitive domain. MATLAB
mask evaluation, exception text, floating-point logarithm rounding and vendor
elaboration remain external correspondence boundaries. Inherited child limits
are the accepted `complex_conj` limits; they are not weakened in this parent.
-/
namespace CasperLean.MirrorSpectrumFull

def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def catalogEntry : String := "casper_library_ffts_internal/mirror_spectrum"

/-- Exact integer ceil(log2 n) for positive lane counts, with a total zero case. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

structure RawConfig where
  nInputs : Int := 0
  fftSize : Int := 8
  inputBitwidth : Int := 18
  binPtIn : Int := 17
  floatingPoint : Int := 0
  floatType : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  bramLatency : Int := 2
  negateLatency : Int := 1
  negateMode : String := "logic"
  async : String := "on"
  deriving DecidableEq, Repr

def libraryDefaults : RawConfig := {}
/-- The fallback expression input_bitwidth-1 is represented after resolution. -/
def initializerDefaults : RawConfig :=
  { nInputs := 1, negateMode := "Logic", async := "off" }

/-- `fft_float_format` selects the format before the parent bus width is read. -/
def normalizedExp (r : RawConfig) : Int := if r.floatType = 2 then r.expWidth else 8
def normalizedFrac (r : RawConfig) : Int := if r.floatType = 2 then r.fracWidth else 24

def parentWidth (r : RawConfig) : Int :=
  if r.floatingPoint = 1 then normalizedExp r + normalizedFrac r else r.inputBitwidth

def parentPoint (r : RawConfig) : Int :=
  if r.floatingPoint = 1 then 0 else r.binPtIn

/-- Kernel-reducible spelling of the string case fold used for `strcmpi`. -/
def foldMode (mode : String) : String :=
  String.ofList (mode.toList.map Char.toLower)

theorem foldMode_eq_toLower (mode : String) : foldMode mode = mode.toLower := by
  apply String.toList_injective
  simp [foldMode, String.toLower, String.toList_map]

/-- The source uses `strcmpi`; the effective value is shared by all paths. -/
def conjLatency (r : RawConfig) : Int :=
  if foldMode r.negateMode = "dsp48e" then 3 else r.negateLatency

def directDelay (r : RawConfig) : Int := 1 + r.bramLatency + conjLatency r

/-- Integer counterpart of `min(ceil(log2(n_inputs)), data_latency)` on the
nonnegative-delay domain. Negative data delays are rejected before drawing. -/
def selectDelay (r : RawConfig) : Nat :=
  min (ceilLog2 r.nInputs.toNat) (directDelay r).toNat

def preDelay (r : RawConfig) : Int := directDelay r - (selectDelay r : Int)

/-- Parameters actually forwarded to complex_conj: overflow is always Saturate. -/
def childRaw (r : RawConfig) : ComplexConjFull.RawConfig :=
  { nInputs := r.nInputs, nBits := parentWidth r, binPt := parentPoint r,
    floatingPoint := if r.floatingPoint = 1 then 1 else 0,
    floatType := if r.floatType = 2 then 2 else 1,
    expWidth := normalizedExp r, fracWidth := normalizedFrac r,
    latency := conjLatency r, overflow := "Saturate" }

def drawnChild (r : RawConfig) : ComplexConjFull.Circuit :=
  ComplexConjFull.activeCircuit (childRaw r) .saturate

structure Circuit where
  count : Nat
  fftBits : Nat
  parentWidth : Nat
  child : ComplexConjFull.Circuit
  directLatency : Nat
  selectLatency : Nat
  preLatency : Nat
  async : Bool
  deriving DecidableEq, Repr

def Circuit.Valid (c : Circuit) : Prop :=
  0 < c.count ∧ 0 < c.fftBits ∧ 0 < c.parentWidth ∧ c.child.Valid ∧
  c.child.count = c.count ∧ c.child.overflow = .saturate ∧
  c.parentWidth = c.child.width ∧
  c.preLatency + c.selectLatency = c.directLatency ∧
  c.selectLatency = min (ceilLog2 c.count) c.directLatency

instance (c : Circuit) : Decidable c.Valid := inferInstanceAs (Decidable
  (0 < c.count ∧ 0 < c.fftBits ∧ 0 < c.parentWidth ∧ c.child.Valid ∧
    c.child.count = c.count ∧ c.child.overflow = .saturate ∧
    c.parentWidth = c.child.width ∧
    c.preLatency + c.selectLatency = c.directLatency ∧
    c.selectLatency = min (ceilLog2 c.count) c.directLatency))

/-- Each public data port contains count complex parent-width words. -/
def Circuit.totalWidth (c : Circuit) : Nat := 2 * c.count * c.parentWidth
/-- Clock latency of sync, optional valid and the direct data branch, including mux. -/
def Circuit.totalLatency (c : Circuit) : Nat := c.directLatency + 1
/-- Clock latency from the independently supplied reordered input, including mux. -/
def Circuit.reorderLatency (c : Circuit) : Nat := c.child.latency + 1

def activeCircuit (r : RawConfig) (child : ComplexConjFull.Circuit) : Circuit :=
  { count := r.nInputs.toNat, fftBits := r.fftSize.toNat,
    parentWidth := (parentWidth r).toNat, child := child,
    directLatency := (directDelay r).toNat, selectLatency := selectDelay r,
    preLatency := (preDelay r).toNat, async := r.async == "on" }

inductive ConfigError where
  | negativeLaneCount (n : Int)
  | negativeFFTSize (size : Int)
  | negativeDirectDelay (latency : Int)
  | negativePreDelay (latency : Int)
  | invalidAsync (value : String)
  | nonpositiveParentWidth (width : Int)
  | childError (error : ComplexConjFull.ConfigError)
  | unexpectedEmptyChild
  | parentExceedsChild (parent child : Nat)
  | invalidResolvedShape
  deriving DecidableEq, Repr

/-- The successful empty branch precedes all represented primitive-domain checks. -/
def resolve (r : RawConfig) : Except ConfigError (Option Circuit) :=
  if r.nInputs = 0 ∨ r.fftSize = 0 then .ok none
  else if r.nInputs < 0 then .error (.negativeLaneCount r.nInputs)
  else if r.fftSize < 0 then .error (.negativeFFTSize r.fftSize)
  else if directDelay r < 0 then .error (.negativeDirectDelay (directDelay r))
  else if preDelay r < 0 then .error (.negativePreDelay (preDelay r))
  else if ¬ (r.async = "on" ∨ r.async = "off") then .error (.invalidAsync r.async)
  else if parentWidth r ≤ 0 then .error (.nonpositiveParentWidth (parentWidth r))
  else match ComplexConjFull.resolve (childRaw r) with
    | .error e => .error (.childError e)
    | .ok none => .error .unexpectedEmptyChild
    | .ok (some child) =>
      if child.width < (parentWidth r).toNat then
        .error (.parentExceedsChild (parentWidth r).toNat child.width)
      else let c := activeCircuit r child
           if c.Valid then .ok (some c) else .error .invalidResolvedShape

theorem resolve_valid (r : RawConfig) (c : Circuit)
    (h : resolve r = .ok (some c)) : c.Valid := by
  unfold resolve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · cases h
                · split at h
                  · cases h
                  · dsimp only at h
                    split at h
                    next hv => cases h; exact hv
                    next => cases h

/-- Every resolved signed configuration is rejected, empty, or an admissible circuit. -/
theorem resolution_partition (r : RawConfig) :
    (∃ e, resolve r = .error e) ∨ resolve r = .ok none ∨
      ∃ c, resolve r = .ok (some c) ∧ c.Valid := by
  cases h : resolve r with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok result =>
    cases result with
    | none => exact Or.inr (Or.inl rfl)
    | some c => exact Or.inr (Or.inr ⟨c, rfl, resolve_valid r c h⟩)

theorem zero_priority (r : RawConfig) (h : r.nInputs = 0 ∨ r.fftSize = 0) :
    resolve r = .ok none := by
  simp [resolve, h]

theorem zero_lanes_priority (r : RawConfig) (h : r.nInputs = 0) :
    resolve r = .ok none := zero_priority r (Or.inl h)

theorem zero_fft_priority (r : RawConfig) (h : r.fftSize = 0) :
    resolve r = .ok none := zero_priority r (Or.inr h)

/-- Format normalization prevents every parent/child width mismatch, including
single precision with arbitrary stale hidden custom widths. -/
theorem normalized_child_width (r : RawConfig) :
    ComplexConjFull.effectiveWidth (childRaw r) = parentWidth r := by
  by_cases hfp : r.floatingPoint = 1 <;> by_cases hft : r.floatType = 2 <;>
    simp [ComplexConjFull.effectiveWidth, ComplexConjFull.effectiveExp,
      ComplexConjFull.effectiveFrac, childRaw, parentWidth, normalizedExp,
      normalizedFrac, hfp, hft]

theorem drawn_child_width (r : RawConfig) :
    (drawnChild r).width = (parentWidth r).toNat := by
  simp [drawnChild, ComplexConjFull.activeCircuit, normalized_child_width]

/-- Every legal available data delay admits a nonnegative control pre-delay,
independently of lane count. This removes the former wide-fanout exclusion. -/
theorem pre_delay_nonnegative (r : RawConfig) (hD : 0 ≤ directDelay r) :
    0 ≤ preDelay r := by
  have hm : selectDelay r ≤ (directDelay r).toNat := Nat.min_le_right _ _
  unfold preDelay
  omega

theorem selector_depth_bounded (r : RawConfig) :
    selectDelay r ≤ ceilLog2 r.nInputs.toNat ∧
      selectDelay r ≤ (directDelay r).toNat :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem effective_delay_partition (r : RawConfig) (hD : 0 ≤ directDelay r) :
    (preDelay r).toNat + selectDelay r = (directDelay r).toNat := by
  have hA := pre_delay_nonnegative r hD
  have he : preDelay r + (selectDelay r : Int) = directDelay r := by
    simp [preDelay]
  omega

/-- All DSP spellings recognized by `strcmpi` share the same parent/child
latency. There is no use of the stale raw latency in parent delays. -/
theorem dsp_latency_shared (r : RawConfig) (hm : r.negateMode.toLower = "dsp48e") :
    (childRaw r).latency = 3 ∧ directDelay r = 1 + r.bramLatency + 3 := by
  simp [childRaw, directDelay, conjLatency, foldMode_eq_toLower, hm]

theorem effective_latency_shared (r : RawConfig) :
    (childRaw r).latency = conjLatency r ∧
      directDelay r = 1 + r.bramLatency + (childRaw r).latency := by
  simp [childRaw, directDelay]

theorem single_precision_width (r : RawConfig) (hf : r.floatingPoint = 1)
    (hs : r.floatType ≠ 2) :
    parentWidth r = 32 ∧ ComplexConjFull.effectiveWidth (childRaw r) = 32 := by
  rw [normalized_child_width]
  simp [parentWidth, normalizedExp, normalizedFrac, hf, hs]

/-- Success uses the actual accepted child domain, including the munge port
capacity and exact bus-width bound. No fanout-depth lower bound is required. -/
theorem active_success (r : RawConfig)
    (hn : 0 < r.nInputs) (hf : 0 < r.fftSize) (hw : 0 < parentWidth r)
    (hD : 0 ≤ directDelay r)
    (hmax : r.nInputs ≤ ComplexConjFull.maxComplexLanes)
    (he : 0 < ComplexConjFull.effectiveExp (childRaw r))
    (hfrac : 0 < ComplexConjFull.effectiveFrac (childRaw r))
    (hcp : ComplexConjFull.effectivePoint (childRaw r) ≤ parentWidth r)
    (hcL : 0 ≤ conjLatency r)
    (hfit : 2 * r.nInputs.toNat * (parentWidth r).toNat ≤ Casper.BusNegateFull.flintmax)
    (hasync : r.async = "on" ∨ r.async = "off") :
    resolve r = .ok (some (activeCircuit r (drawnChild r))) := by
  have hchild : ComplexConjFull.resolve (childRaw r) = .ok (some (drawnChild r)) := by
    apply ComplexConjFull.active_success
    · simpa [childRaw] using hn
    · simpa [childRaw] using hmax
    · exact he
    · exact hfrac
    · simpa [normalized_child_width] using hw
    · simpa [normalized_child_width] using hcp
    · simpa [childRaw] using hcL
    · simp [childRaw, ComplexConjFull.parseOverflow]
    · rw [normalized_child_width]
      simpa only [childRaw] using hfit
  have hA := pre_delay_nonnegative r hD
  have hbalance := effective_delay_partition r hD
  have hwidth : (parentWidth r).toNat = (drawnChild r).width :=
    (drawn_child_width r).symm
  have hv : (activeCircuit r (drawnChild r)).Valid := by
    refine ⟨Int.pos_iff_toNat_pos.mp hn, Int.pos_iff_toNat_pos.mp hf,
      Int.pos_iff_toNat_pos.mp hw, ComplexConjFull.resolve_valid _ _ hchild,
      rfl, rfl, hwidth, hbalance, rfl⟩
  simp [resolve, ne_of_gt hn, ne_of_gt hf,
    not_lt_of_ge (le_of_lt hn), not_lt_of_ge (le_of_lt hf),
    not_lt_of_ge hD, not_lt_of_ge hA, not_le_of_gt hw, hchild,
    not_lt_of_ge (le_of_eq hwidth), hasync, hv]

/-- Source names keep selector upgrade decisions distinct from conjugate upgrades. -/
def selectorName (index : Nat) : String := "sel_replicate" ++ toString index
def conjugatorName (index : Nat) : String := "complex_conj" ++ toString index

/-- Only an existing selector lacking the latency parameter is upgraded. -/
def selectorUpgrade (index : Nat) (present hasLatency : Bool) : List String :=
  if present && !hasLatency then [selectorName index] else []

/-- Independent conjugator upgrade path from the source's preceding try/catch. -/
def conjugatorUpgrade (index : Nat) (latencyQuerySucceeds : Bool) : List String :=
  if latencyQuerySucceeds then [] else [conjugatorName index]

def upgradeRequests (index : Nat) (conjugatorCurrent selectorExists selectorCurrent : Bool) :
    List String :=
  conjugatorUpgrade index conjugatorCurrent ++ selectorUpgrade index selectorExists selectorCurrent

/-- Universal CASPER-399 guarantee; no obsolete selector asks to update complex_conj. -/
theorem selector_upgrade_target (index : Nat) (present hasLatency : Bool) :
    selectorUpgrade index present hasLatency =
      if present && !hasLatency then ["sel_replicate" ++ toString index] else [] := rfl

theorem existing_legacy_selector_upgraded (index : Nat) :
    selectorUpgrade index true false = [selectorName index] := rfl

theorem missing_or_current_selector_not_upgraded (index : Nat) :
    selectorUpgrade index false false = [] ∧ selectorUpgrade index false true = [] ∧
      selectorUpgrade index true true = [] := by simp [selectorUpgrade]

/-- Upgrading one stale selector leaves the independent conjugator action list
unchanged, for every conjugator state and stream index. -/
theorem independent_upgrade_targets (index : Nat) (conjugatorCurrent : Bool) :
    upgradeRequests index conjugatorCurrent true false =
      conjugatorUpgrade index conjugatorCurrent ++ [selectorName index] := rfl

/-- Forwarded parameters plus the independent selector upgrade target. This
restates the former defect-associated declaration with the fixed action. -/
theorem child_parameters (r : RawConfig) :
    (childRaw r).nInputs = r.nInputs ∧ (childRaw r).nBits = parentWidth r ∧
    (childRaw r).binPt = parentPoint r ∧ (childRaw r).latency = conjLatency r ∧
    (childRaw r).overflow = "Saturate" ∧
    (childRaw r).expWidth = normalizedExp r ∧
    (childRaw r).fracWidth = normalizedFrac r ∧
    (∀ index, selectorUpgrade index true false = [selectorName index]) := by
  simp [childRaw, selectorUpgrade]

/-- The two control delays sum to the direct delay plus the final mux clock. -/
theorem control_latency (c : Circuit) (hc : c.Valid) :
    c.preLatency + (1 + c.selectLatency) = c.totalLatency := by
  have h := hc.2.2.2.2.2.2.2.1
  unfold Circuit.totalLatency
  omega

theorem child_valid (c : Circuit) (hc : c.Valid) : c.child.Valid := hc.2.2.2.1

theorem count_pos (c : Circuit) (hc : c.Valid) : 0 < c.count := hc.1

theorem fft_bits_pos (c : Circuit) (hc : c.Valid) : 0 < c.fftBits := hc.2.1

theorem parent_width_pos (c : Circuit) (hc : c.Valid) : 0 < c.parentWidth := hc.2.2.1

theorem child_count (c : Circuit) (hc : c.Valid) : c.child.count = c.count := hc.2.2.2.2.1

theorem child_saturate (c : Circuit) (hc : c.Valid) : c.child.overflow = .saturate := hc.2.2.2.2.2.1

theorem parent_width_le_child (c : Circuit) (hc : c.Valid) :
    c.parentWidth ≤ c.child.width := le_of_eq hc.2.2.2.2.2.2.1

theorem parent_width_eq_child (c : Circuit) (hc : c.Valid) :
    c.parentWidth = c.child.width := hc.2.2.2.2.2.2.1

theorem delay_balance (c : Circuit) (hc : c.Valid) :
    c.preLatency + c.selectLatency = c.directLatency := hc.2.2.2.2.2.2.2.1

theorem select_latency (c : Circuit) (hc : c.Valid) :
    c.selectLatency = min (ceilLog2 c.count) c.directLatency := hc.2.2.2.2.2.2.2.2

theorem library_empty : resolve libraryDefaults = .ok none := by decide

theorem initializer_active :
    resolve initializerDefaults = .ok (some
      ⟨1, 8, 18, ⟨1, 18, 17, .fixed, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩) := by decide

theorem empty_invalid_children :
    resolve { libraryDefaults with
      fftSize := -2, inputBitwidth := -7, bramLatency := -99, negateLatency := -8, binPtIn := 100 } = .ok none := by decide

theorem zero_fft_negative_lanes :
    resolve { initializerDefaults with nInputs := -5, fftSize := 0 } = .ok none := by decide

/-- The actual Counter receives the raw enum. Unknown text is not silently
coerced to off; this is a named primitive-domain adapter diagnostic. -/
theorem invalid_async_witness :
    resolve { initializerDefaults with async := "other" } =
      .error (.invalidAsync "other") := by decide

theorem zero_precedes_invalid_async :
    resolve { libraryDefaults with async := "other" } = .ok none := by decide

theorem negative_lane_witness :
    resolve { initializerDefaults with nInputs := -1 } =
      .error (.negativeLaneCount (-1)) := by decide

theorem negative_fft_witness :
    resolve { initializerDefaults with fftSize := -1 } =
      .error (.negativeFFTSize (-1)) := by decide

theorem negative_direct_delay_witness :
    resolve { initializerDefaults with bramLatency := -3, negateLatency := 0 } =
      .error (.negativeDirectDelay (-2)) := by decide

/-- Wide fanout now uses one replica clock and zero pre-delay. -/
theorem wide_fanout_resolves :
    resolve { initializerDefaults with nInputs := 16, bramLatency := 0, negateLatency := 0 } =
      .ok (some ⟨16, 8, 18, ⟨16, 18, 17, .fixed, .saturate, 0, 8, 24⟩, 1, 1, 0, false⟩) := by decide

theorem child_negative_latency_witness :
    resolve { initializerDefaults with bramLatency := 2, negateLatency := -1 } =
      .error (.childError (.negativeLatency (-1))) := by decide

/-- A negative BRAM parameter is legal in this resolved model if effective delays are legal. -/
theorem negative_bram_effective_success :
    resolve { initializerDefaults with bramLatency := -1 } = .ok (some
      ⟨1, 8, 18, ⟨1, 18, 17, .fixed, .saturate, 1, 8, 24⟩, 1, 0, 1, false⟩) := by decide

/-- The raw DSP negate latency is ignored consistently by parent and child. -/
theorem dsp_negative_constituent_success :
    resolve { initializerDefaults with
      bramLatency := 3, negateLatency := -2, negateMode := "dsp48e" } = .ok (some
      ⟨1, 8, 18, ⟨1, 18, 17, .fixed, .saturate, 3, 8, 24⟩, 7, 0, 7, false⟩) := by decide

theorem dsp_latency_witness :
    resolve { initializerDefaults with negateMode := "dsp48e" } = .ok (some
      ⟨1, 8, 18, ⟨1, 18, 17, .fixed, .saturate, 3, 8, 24⟩, 6, 0, 6, false⟩) := by decide

theorem negative_binary_point_witness :
    resolve { initializerDefaults with inputBitwidth := 1, binPtIn := -3 } = .ok (some
      ⟨1, 8, 1, ⟨1, 1, -3, .fixed, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩) := by decide

theorem fft_one_active :
    resolve { initializerDefaults with fftSize := 1 } = .ok (some
      ⟨1, 1, 18, ⟨1, 18, 17, .fixed, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩) := by decide

theorem non_power_of_two_lanes_active :
    resolve { initializerDefaults with nInputs := 3 } = .ok (some
      ⟨3, 8, 18, ⟨3, 18, 17, .fixed, .saturate, 1, 8, 24⟩, 4, 2, 2, false⟩) := by decide

theorem custom_float_witness :
    resolve { initializerDefaults with
      floatingPoint := 1, floatType := 2, expWidth := 5, fracWidth := 11 } = .ok (some
      ⟨1, 8, 16, ⟨1, 16, 0, .floating, .saturate, 1, 5, 11⟩, 4, 0, 4, false⟩) := by decide

/-- Stale narrower custom metadata cannot shrink a single-format parent. -/
theorem stale_narrow_single_normalized :
    resolve { initializerDefaults with floatingPoint := 1, expWidth := 5, fracWidth := 11 } =
      .ok (some ⟨1, 8, 32, ⟨1, 32, 0, .floating, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩) := by decide

/-- Stale wider custom metadata also normalizes to the same full-width circuit. -/
theorem stale_wide_single_normalized :
    resolve { initializerDefaults with floatingPoint := 1, expWidth := 10, fracWidth := 30 } =
      .ok (some ⟨1, 8, 32, ⟨1, 32, 0, .floating, .saturate, 1, 8, 24⟩, 4, 0, 4, false⟩) := by decide

/-- A productive family parameterization; successful lane counts obey the inherited
munge capacity, while every positive FFT counter width remains represented. -/
def productiveRaw (lanes fft : Nat) : RawConfig :=
  { initializerDefaults with
    nInputs := (lanes + 1 : Nat), fftSize := (fft + 1 : Nat),
    inputBitwidth := 1, binPtIn := 0, bramLatency := (ceilLog2 (lanes + 1) : Int),
    negateLatency := 0 }

theorem productive_configuration (lanes fft : Nat)
    (hcapacity : lanes + 1 ≤ ComplexConjFull.maxComplexLanes) :
    resolve (productiveRaw lanes fft) =
      .ok (some (activeCircuit (productiveRaw lanes fft) (drawnChild (productiveRaw lanes fft)))) := by
  apply active_success
  all_goals simp [productiveRaw, initializerDefaults, parentWidth, parentPoint,
    directDelay, childRaw, conjLatency, foldMode, normalizedExp,
    normalizedFrac, ComplexConjFull.effectivePoint, ComplexConjFull.effectiveExp,
    ComplexConjFull.effectiveFrac, ComplexConjFull.maxComplexLanes,
    Casper.BusNegateFull.flintmax] at *
  all_goals omega

theorem productive_configuration_valid (lanes fft : Nat)
    (hcapacity : lanes + 1 ≤ ComplexConjFull.maxComplexLanes) :
    (activeCircuit (productiveRaw lanes fft) (drawnChild (productiveRaw lanes fft))).Valid :=
  resolve_valid _ _ (productive_configuration lanes fft hcapacity)

end CasperLean.MirrorSpectrumFull
