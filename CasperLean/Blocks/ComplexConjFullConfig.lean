import CasperLean.Blocks.BusNegateFullConfig

/-! Frontend, evaluated MATLAB value model, `strcmp`/`get_var` semantics,
`bus_float_format`, mask UI callbacks, and `same_state` v3 / `same_state_exact` /
`save_state` / `invalidate_state` / `begin_bus_redraw` cache lifecycle for
`casper_library_misc/complex_conj` at `xzackli/mlib_devel@6989d899`.

Parent validation (`n_inputs`, `bus_float_format` or fixed `n_bits`/`bin_pt`,
`csp_latency`, and `switch overflow`) runs BEFORE `same_state`, `check_mask_type`,
and `begin_bus_redraw`/`delete_lines` (fixing CASPER-395). Child limits from
`munge_init.m` (`2 * n_inputs ≤ 1024` and `2 * n_inputs * component_width ≤ flintmax`)
are enforced during redraw after `begin_bus_redraw` invalidates the parent cache.
-/
namespace CasperLean.ComplexConjFull

open Casper.BusNegateFull (Mode Overflow Lane Class Part Number Value Token
  realNumber asInteger utf16 text view views hasNaN isequaln isequal sameValues
  outerClass row num Located handles flintmax overflowCode)

/-! ## 1. Resolved integer scalar frontend -/

structure RawConfig where
  nInputs : Int := 0
  nBits : Int := 18
  binPt : Int := 17
  floatingPoint : Int := 1
  floatType : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  latency : Int := 1
  overflow : String := "Wrap"
  deriving DecidableEq, Repr

def libraryDefaults : RawConfig := {}
def initializerDefaults : RawConfig := { nInputs := 1, floatingPoint := 0 }

/-- In `complex_conj_init.m` at 6989d899, fixed mode resets `float_type_sel = 'single'`,
`exp_width = 8`, `frac_width = 24`; only floating mode inspects `float_type`. -/
def effectiveExp (r : RawConfig) : Int :=
  if r.floatingPoint = 1 ∧ r.floatType = 2 then r.expWidth else 8

def effectiveFrac (r : RawConfig) : Int :=
  if r.floatingPoint = 1 ∧ r.floatType = 2 then r.fracWidth else 24

def effectiveWidth (r : RawConfig) : Int :=
  if r.floatingPoint = 1 then effectiveExp r + effectiveFrac r else r.nBits

def effectivePoint (r : RawConfig) : Int :=
  if r.floatingPoint = 1 then 0 else r.binPt

def effectiveMode (r : RawConfig) : Mode :=
  if r.floatingPoint = 1 then .floating else .fixed

def parseOverflow (s : String) : Option Overflow :=
  if s = "Wrap" then some .wrap
  else if s = "Saturate" then some .saturate
  else if s = "Flag as error" then some .flagError
  else none

/-- Xilinx Slice/Concat 1024-port limit reached in `munge_in`/`munge_out` (`2 * n_inputs ≤ 1024`). -/
def maxComplexLanes : Nat := 512

structure Circuit where
  count : Nat
  width : Nat
  point : Int
  mode : Mode
  overflow : Overflow
  latency : Nat
  expWidth : Int
  fracWidth : Int
  deriving DecidableEq, Repr

def Circuit.lane (c : Circuit) : Lane := ⟨c.width, c.point, c.overflow⟩
def Circuit.totalWidth (c : Circuit) : Nat := 2 * c.count * c.width

/-- Complete active circuit invariant discharged by `resolve`: positive lane count and
component width, binary point ≤ width, `munge_in`/`munge_out` 1024-division and
`flintmax` exact-offset limits, positive float field widths, and floating-mode format
consistency (`width = expWidth + fracWidth`, `point = 0`). -/
def Circuit.Valid (c : Circuit) : Prop :=
  0 < c.count ∧ 0 < c.width ∧ c.point ≤ (c.width : Int) ∧
  c.count ≤ maxComplexLanes ∧ c.totalWidth ≤ flintmax ∧
  0 < c.expWidth ∧ 0 < c.fracWidth ∧
  (c.mode = .floating → (c.width : Int) = c.expWidth + c.fracWidth ∧ c.point = 0)

instance (c : Circuit) : Decidable c.Valid := inferInstanceAs (Decidable
  (0 < c.count ∧ 0 < c.width ∧ c.point ≤ (c.width : Int) ∧
   c.count ≤ maxComplexLanes ∧ c.totalWidth ≤ flintmax ∧
   0 < c.expWidth ∧ 0 < c.fracWidth ∧
   (c.mode = .floating → (c.width : Int) = c.expWidth + c.fracWidth ∧ c.point = 0)))

inductive ConfigError where
  | negativeLaneCount (n : Int)
  | nonpositiveExpWidth (width : Int)
  | nonpositiveFracWidth (width : Int)
  | nonpositiveBitWidth (width : Int)
  | binaryPointExceedsWidth (point width : Int)
  | negativeLatency (latency : Int)
  | undefinedOverflow (text : String)
  | mungeSliceLimit (divisions : Nat)
  | busWidthLimit (totalWidth : Nat)
  | badParameter (name : String)
  | maskMismatch
  | maskEvaluation (name : String)
  | invalidResolvedShape
  deriving DecidableEq, Repr

def activeCircuit (r : RawConfig) (o : Overflow) : Circuit :=
  ⟨r.nInputs.toNat, (effectiveWidth r).toNat, effectivePoint r,
    effectiveMode r, o, r.latency.toNat, effectiveExp r, effectiveFrac r⟩

/-- Pre-cache parent validation from `complex_conj_init.m` lines 58–88 and
`private/bus_float_format.m`. Rejects negative `n_inputs` (CASPER-395), custom float
nonpositive `exp_width`/`frac_width`, fixed nonpositive `n_bits` and `bin_pt > n_bits`,
negative `csp_latency`, and invalid `overflow` BEFORE `same_state` and BEFORE redraw. -/
def prepare (r : RawConfig) : Except ConfigError (Option Circuit) :=
  if r.nInputs < 0 then .error (.negativeLaneCount r.nInputs)
  else if r.nInputs = 0 then .ok none
  else if r.floatingPoint = 1 then
    if r.floatType = 2 ∧ r.expWidth ≤ 0 then .error (.nonpositiveExpWidth r.expWidth)
    else if r.floatType = 2 ∧ r.fracWidth ≤ 0 then .error (.nonpositiveFracWidth r.fracWidth)
    else if r.latency < 0 then .error (.negativeLatency r.latency)
    else match parseOverflow r.overflow with
      | none => .error (.undefinedOverflow r.overflow)
      | some o => .ok (some (activeCircuit r o))
  else
    if r.nBits ≤ 0 then .error (.nonpositiveBitWidth r.nBits)
    else if r.nBits < r.binPt then .error (.binaryPointExceedsWidth r.binPt r.nBits)
    else if r.latency < 0 then .error (.negativeLatency r.latency)
    else match parseOverflow r.overflow with
      | none => .error (.undefinedOverflow r.overflow)
      | some o => .ok (some (activeCircuit r o))

/-- Reached child-drawing limits from `munge_init.m` (`divisions_mod ≤ 1024` and
`checked_bus_width ≤ flintmax`), checked during `munge_in` redraw after `begin_bus_redraw`. -/
def finish : Option Circuit → Except ConfigError (Option Circuit)
  | none => .ok none
  | some c =>
      if maxComplexLanes < c.count then .error (.mungeSliceLimit (2 * c.count))
      else if flintmax < c.totalWidth then .error (.busWidthLimit c.totalWidth)
      else if c.Valid then .ok (some c)
      else .error .invalidResolvedShape

/-- Full scalar resolution combining parent pre-cache validation (`prepare`) and
child `munge_in` capacity limits (`finish`). -/
def resolve (r : RawConfig) : Except ConfigError (Option Circuit) :=
  (prepare r).bind finish

theorem finish_valid (opt : Option Circuit) (c : Circuit)
    (h : finish opt = .ok (some c)) : c.Valid := by
  cases opt with
  | none => cases h
  | some c' =>
    simp only [finish] at h
    split at h
    · cases h
    · split at h
      · cases h
      · by_cases hv : c'.Valid
        · rw [ite_eq_left hv] at h
          cases h
          exact hv
        · rw [ite_eq_right hv] at h
          cases h

theorem resolve_valid (r : RawConfig) (c : Circuit)
    (h : resolve r = .ok (some c)) : c.Valid := by
  cases hp : prepare r with
  | error e => simp [resolve, hp, Except.bind] at h
  | ok opt =>
    simp [resolve, hp, Except.bind] at h
    exact finish_valid opt c h

/-- Exhaustive partition, including rejected signed inputs, child limits, and
successful empty draws. -/
theorem resolution_partition (r : RawConfig) :
    (∃ e, resolve r = .error e) ∨ resolve r = .ok none ∨
      ∃ c, resolve r = .ok (some c) ∧ c.Valid := by
  cases h : resolve r with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok result =>
    cases result with
    | none => exact Or.inr (Or.inl rfl)
    | some c => exact Or.inr (Or.inr ⟨c, rfl, resolve_valid r c h⟩)

theorem active_success (r : RawConfig) (o : Overflow)
    (hn : 0 < r.nInputs) (hmax : r.nInputs ≤ maxComplexLanes)
    (he : 0 < effectiveExp r) (hf : 0 < effectiveFrac r)
    (hw : 0 < effectiveWidth r) (hb : effectivePoint r ≤ effectiveWidth r)
    (hL : 0 ≤ r.latency) (ho : parseOverflow r.overflow = some o)
    (hfit : 2 * r.nInputs.toNat * (effectiveWidth r).toNat ≤ flintmax) :
    resolve r = .ok (some (activeCircuit r o)) := by
  have hnotneg : ¬r.nInputs < 0 := by omega
  have hnotzero : ¬r.nInputs = 0 := by omega
  have hnotL : ¬r.latency < 0 := by omega
  have hcount : (activeCircuit r o).count ≤ maxComplexLanes := by
    simp only [activeCircuit]; omega
  have htotal : (activeCircuit r o).totalWidth ≤ flintmax := by
    simpa [Circuit.totalWidth, activeCircuit] using hfit
  have hfpEq : (activeCircuit r o).mode = .floating →
      ((activeCircuit r o).width : Int) = (activeCircuit r o).expWidth + (activeCircuit r o).fracWidth ∧
      (activeCircuit r o).point = 0 := by
    intro hm
    by_cases hfp : r.floatingPoint = 1
    · have hsum : 0 ≤ effectiveExp r + effectiveFrac r := by omega
      dsimp only [activeCircuit]
      unfold effectiveWidth effectivePoint
      simp [hfp, Int.toNat_of_nonneg hsum]
    · dsimp only [activeCircuit] at hm
      unfold effectiveMode at hm
      simp [hfp] at hm
  have hv : (activeCircuit r o).Valid := by
    refine ⟨Int.pos_iff_toNat_pos.mp hn, Int.pos_iff_toNat_pos.mp hw, ?_,
      hcount, htotal, he, hf, hfpEq⟩
    simpa [activeCircuit, Int.toNat_of_nonneg (le_of_lt hw)] using hb
  by_cases hfp : r.floatingPoint = 1
  · by_cases hft : r.floatType = 2
    · have hne : ¬r.expWidth ≤ 0 := by
        unfold effectiveExp at he; simp [hfp, hft] at he; omega
      have hnf : ¬r.fracWidth ≤ 0 := by
        unfold effectiveFrac at hf; simp [hfp, hft] at hf; omega
      simp [resolve, prepare, finish, Except.bind, hnotneg, hnotzero, hfp, hft, hne, hnf,
        hnotL, ho, not_lt_of_ge hcount, not_lt_of_ge htotal, hv]
    · simp [resolve, prepare, finish, Except.bind, hnotneg, hnotzero, hfp, hft,
        hnotL, ho, not_lt_of_ge hcount, not_lt_of_ge htotal, hv]
  · have hnb : ¬r.nBits ≤ 0 := by
      unfold effectiveWidth at hw; simp [hfp] at hw; omega
    have hbp : ¬r.nBits < r.binPt := by
      unfold effectiveWidth effectivePoint at hb; simp [hfp] at hb; omega
    simp [resolve, prepare, finish, Except.bind, hnotneg, hnotzero, hfp, hnb, hbp,
      hnotL, ho, not_lt_of_ge hcount, not_lt_of_ge htotal, hv]

theorem zero_priority (r : RawConfig) (h : r.nInputs = 0) : resolve r = .ok none := by
  simp [resolve, prepare, finish, Except.bind, h]

theorem library_empty : resolve libraryDefaults = .ok none := by decide

theorem initializer_active :
    resolve initializerDefaults = .ok (some ⟨1, 18, 17, .fixed, .wrap, 1, 8, 24⟩) := by decide

theorem empty_invalid_children :
    resolve { libraryDefaults with
      nBits := -7, binPt := 99, latency := -9, overflow := "unknown",
      floatType := 2, expWidth := -8, fracWidth := -24 } = .ok none := by decide

theorem negative_lane_witness :
    resolve { initializerDefaults with nInputs := -1 } = .error (.negativeLaneCount (-1)) := by decide

theorem width_priority_witness :
    resolve { initializerDefaults with nBits := 0, latency := -1, overflow := "unknown" } =
      .error (.nonpositiveBitWidth 0) := by decide

theorem bin_pt_before_latency_witness :
    resolve { initializerDefaults with nBits := 8, binPt := 9, latency := -1, overflow := "unknown" } =
      .error (.binaryPointExceedsWidth 9 8) := by decide

theorem negative_point_witness :
    resolve { initializerDefaults with nBits := 1, binPt := -3, latency := 0 } =
      .ok (some ⟨1, 1, -3, .fixed, .wrap, 0, 8, 24⟩) := by decide

theorem fixed_ignores_custom_float_witness :
    resolve { initializerDefaults with floatType := 2, expWidth := -5, fracWidth := 0 } =
      .ok (some ⟨1, 18, 17, .fixed, .wrap, 1, 8, 24⟩) := by decide

theorem floating_overrides_fixed :
    resolve { libraryDefaults with nInputs := 2, nBits := -1, binPt := 99 } =
      .ok (some ⟨2, 32, 0, .floating, .wrap, 1, 8, 24⟩) := by decide

theorem custom_float_witness :
    resolve { libraryDefaults with nInputs := 1, floatType := 2, expWidth := 5, fracWidth := 11 } =
      .ok (some ⟨1, 16, 0, .floating, .wrap, 1, 5, 11⟩) := by decide

theorem custom_float_nonpositive_witness :
    resolve { libraryDefaults with nInputs := 1, floatType := 2, expWidth := 0, fracWidth := 16 } =
      .error (.nonpositiveExpWidth 0) ∧
    resolve { libraryDefaults with nInputs := 1, floatType := 2, expWidth := 8, fracWidth := 0 } =
      .error (.nonpositiveFracWidth 0) := by decide

theorem unknown_overflow_witness :
    resolve { initializerDefaults with overflow := "other" } =
      .error (.undefinedOverflow "other") := by decide

theorem binary_point_rejection :
    resolve { initializerDefaults with binPt := 19 } = .error (.binaryPointExceedsWidth 19 18) := by decide

theorem munge_slice_limit_witness :
    resolve { initializerDefaults with nInputs := 513 } = .error (.mungeSliceLimit 1026) := by decide

theorem bus_width_limit_witness :
    resolve { initializerDefaults with nInputs := 1, nBits := flintmax, binPt := 0 } =
      .error (.busWidthLimit (2 * flintmax)) := by decide

/-! ## 2. Level-0 `bus_negate` child composition -/

/-- Exact parent parameters supplied to the accepted `BusNegateFull` child model. -/
def childCircuit (c : Circuit) : Casper.BusNegateFull.Circuit :=
  { lanes := List.replicate c.count c.lane, mode := c.mode,
    fracWidth := c.fracWidth, latency := c.latency, misc := false }

/-- Exact `BusNegateFull.RawConfig` corresponding to `reuse_block(blk, 'imag_negate', ...)`
at `complex_conj_init.m` lines 127–135 (including `'n_vectors', num2str(n_inputs)`). -/
def childRawConfig (c : Circuit) : Casper.BusNegateFull.RawConfig :=
  { widths := ⟨List.replicate c.count (c.width : Int), false⟩
    points := ⟨[c.point], false⟩
    overflow := ⟨[overflowCode c.overflow], false⟩
    complex := false
    misc := false
    floating := if c.mode == .floating then 1 else 0
    floatType := if c.mode == .floating then 2 else 1
    expWidth := c.expWidth
    fracWidth := c.fracWidth
    nVectors := (c.count : Int)
    latency := (c.latency : Int)
    canonicalLibrary := false }

theorem child_valid (c : Circuit) (hc : c.Valid) : (childCircuit c).Valid := by
  constructor
  · intro h
    have hh := congrArg List.length h
    simp [childCircuit] at hh
    exact (Nat.ne_of_gt hc.1) hh
  · intro l hl
    have he : l = c.lane := by simpa [childCircuit] using (List.mem_replicate.mp hl).2
    subst l
    exact ⟨hc.2.1, hc.2.2.1⟩

theorem child_shape (c : Circuit) :
    (childCircuit c).lanes.length = c.count ∧
    (childCircuit c).misc = false ∧ (childCircuit c).latency = c.latency ∧
    (childCircuit c).mode = c.mode ∧ (childCircuit c).fracWidth = c.fracWidth := by
  simp [childCircuit]

/-- True Level-1 → Level-0 config composition: for every valid `complex_conj` circuit
(fixed, single-float, or custom-float), the exact `imag_negate` child configuration
resolves via resealed Level-0 `Casper.BusNegateFull.resolve` to `childCircuit c`. -/
theorem child_resolves (c : Circuit) (hc : c.Valid) :
    Casper.BusNegateFull.resolve (childRawConfig c) = .ok (some (childCircuit c)) := by
  rcases hc with ⟨hcPos, hwPos, hbp, _, htot, hexpPos, hfracPos, hfp⟩
  have hfit : 0 + c.count * c.width ≤ flintmax := by
    have hle : c.count * c.width ≤ 2 * c.count * c.width :=
      Nat.mul_le_mul_right c.width (by omega : c.count ≤ 2 * c.count)
    simp only [Circuit.totalWidth] at htot
    omega
  have hwIntPos : (0 : Int) < (c.width : Int) := by omega
  have hneList : List.replicate c.count (c.width : Int) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  cases hm : c.mode with
  | fixed =>
    have hzero : Casper.BusNegateFull.allZeroWidths (childRawConfig c).widths = false := by
      cases hn : c.count with
      | zero => omega
      | succ k =>
        simp [childRawConfig, Casper.BusNegateFull.allZeroWidths, hn, List.replicate_succ,
          Nat.ne_of_gt hwPos]
    have hzero' : Casper.BusNegateFull.allZeroWidths ⟨List.replicate c.count (c.width : Int), false⟩ = false := by
      simpa [childRawConfig] using hzero
    have hp : Casper.BusNegateFull.prepare (childRawConfig c) =
        (Casper.BusNegateFull.normalize (childRawConfig c)).map some := by
      simp [Casper.BusNegateFull.prepare, childRawConfig, hm, hzero']
    have hnorm := Casper.BusNegateFull.normalization_success (childRawConfig c)
      c.count (c.width : Int) c.point c.overflow hcPos rfl
      (by simp [Casper.BusNegateFull.effectivePoints, childRawConfig, hm]) rfl
    have hcmplx : (childRawConfig c).complex = false := rfl
    simp only [hcmplx, Bool.false_eq_true, ↓reduceIte, one_mul] at hnorm
    have hfmt := Casper.BusNegateFull.firstFormatError_replicate
      (c.width : Int) c.point c.count 0 0 hwIntPos hbp
      (by simpa using hfit)
    have hexp := Casper.BusNegateFull.expanded_success (childRawConfig c)
      (List.replicate c.count (c.width : Int))
      (List.replicate c.count c.point)
      (List.replicate c.count (overflowCode c.overflow))
      (List.replicate c.count c.overflow)
      hneList hfmt (Casper.BusNegateFull.resolveOverflow_replicate c.overflow c.count)
      (by simp) (by simp [childRawConfig])
    rw [Casper.BusNegateFull.resolve, hp, hnorm]
    simp only [Except.map, Except.bind]
    change (Casper.BusNegateFull.resolveExpanded (childRawConfig c) _ _ _).map some = _
    rw [hexp, Casper.BusNegateFull.attachModes_replicate]
    simp [childCircuit, Circuit.lane, childRawConfig, hm, Except.map]
  | floating =>
    obtain ⟨hwSum, hptZero⟩ := hfp hm
    have hcNe : c.count ≠ 0 := Nat.ne_of_gt hcPos
    have heNotLe : ¬c.expWidth ≤ 0 := by omega
    have hfNotLe : ¬c.fracWidth ≤ 0 := by omega
    have hp : Casper.BusNegateFull.prepare (childRawConfig c) =
        (Casper.BusNegateFull.normalize (Casper.BusNegateFull.floatConfig (childRawConfig c))).map some := by
      simp [Casper.BusNegateFull.prepare, childRawConfig, hm, hcNe, heNotLe, hfNotLe]
    have hfcW : (Casper.BusNegateFull.floatConfig (childRawConfig c)).widths =
        ⟨List.replicate c.count (c.width : Int), false⟩ := by
      simp [Casper.BusNegateFull.floatConfig, childRawConfig, hm, ← hwSum]
    have hfcP : Casper.BusNegateFull.effectivePoints
        (Casper.BusNegateFull.floatConfig (childRawConfig c)) = ⟨[0], false⟩ := by
      simp [Casper.BusNegateFull.effectivePoints, Casper.BusNegateFull.floatConfig, childRawConfig, hm]
    have hfcO : (Casper.BusNegateFull.floatConfig (childRawConfig c)).overflow =
        ⟨[overflowCode c.overflow], false⟩ := by
      simp [Casper.BusNegateFull.floatConfig, childRawConfig, hm]
    have hnorm := Casper.BusNegateFull.normalization_success
      (Casper.BusNegateFull.floatConfig (childRawConfig c))
      c.count (c.width : Int) 0 c.overflow hcPos hfcW hfcP hfcO
    have hcmplx : (Casper.BusNegateFull.floatConfig (childRawConfig c)).complex = false := rfl
    simp only [hcmplx, Bool.false_eq_true, ↓reduceIte, one_mul] at hnorm
    have hfmt := Casper.BusNegateFull.firstFormatError_replicate
      (c.width : Int) 0 c.count 0 0 hwIntPos (by omega)
      (by simpa using hfit)
    have hexp := Casper.BusNegateFull.expanded_success
      (Casper.BusNegateFull.floatConfig (childRawConfig c))
      (List.replicate c.count (c.width : Int))
      (List.replicate c.count (0 : Int))
      (List.replicate c.count (overflowCode c.overflow))
      (List.replicate c.count c.overflow)
      hneList hfmt (Casper.BusNegateFull.resolveOverflow_replicate c.overflow c.count)
      (by simp) (by simp [Casper.BusNegateFull.floatConfig, childRawConfig])
    rw [Casper.BusNegateFull.resolve, hp, hnorm]
    simp only [Except.map, Except.bind]
    change (Casper.BusNegateFull.resolveExpanded (Casper.BusNegateFull.floatConfig (childRawConfig c)) _ _ _).map some = _
    rw [hexp, Casper.BusNegateFull.attachModes_replicate]
    simp [Casper.BusNegateFull.floatConfig, childCircuit, Circuit.lane, childRawConfig, hptZero, hm, Except.map]

/-! ## 3. Evaluated MATLAB values, standalone vs cell-element `strcmp`, and `get_var` -/

abbrev Args := List (String × Value)

def shapeElementCount (dims : List Nat) : Nat := dims.foldl (· * ·) 1

def encodeArgs (args : Args) : List Value :=
  args.flatMap fun p => [text p.1, p.2]

def serializeArgs (args : Args) : Value :=
  .cell [1, 2 * args.length] (encodeArgs args)

def isEmptyValue : Value → Bool
  | .array _ dims _ | .cell dims _ => dims.contains 0

/-- Exact MATLAB char-vector equality (cell-element `strcmp(pattern, cell_elem)` in
`get_var.m`, `switch overflow`, and the element predicate of standalone `strcmp`):
nonempty patterns require row shape `[1, utf16.length]` and exact UTF-16 code units;
empty patterns require an empty char array (`shapeElementCount dims = 0`).
NEVER unwraps cell arrays (rejecting `{'x'}` and `{{'x'}}`) and rejects column char `['o';'n']`. -/
def matlabCharEq (pattern : String) (v : Value) : Bool :=
  let target := utf16 pattern
  match v with
  | .array .char dims data =>
      if target.isEmpty then data.isEmpty && shapeElementCount dims == 0
      else dims == [1, target.length] && data == target.map (fun n => realNumber n)
  | _ => false

/-- Standalone `strcmp(v, pattern)` in an `if strcmp(...)` condition:
matches row char arrays (`matlabCharEq`) OR nonempty cell arrays whose elements all
satisfy `matlabCharEq`; rejects column char `['o';'n']`, nested cells `{{'on'}}`,
and empty cells `{}`. -/
def matlabStrcmp (v : Value) (pattern : String) : Bool :=
  match v with
  | .array .char dims data => matlabCharEq pattern (.array .char dims data)
  | .cell dims elems =>
      !elems.isEmpty && shapeElementCount dims == elems.length &&
      elems.all (matlabCharEq pattern)
  | _ => false

/-- Standalone `strcmp(v, pattern)` inside MATLAB short-circuit `||`/`&&`
(`strcmp(floating_point, 'on') || isequal(floating_point, 1)` and
`isequal(float_type, 2) || strcmp(float_type, 'custom')`):
returns `none` (MATLAB non-scalar logical error) on non-1×1 cell arrays,
`some (matlabCharEq pattern e)` on 1×1 scalar cell `{e}` (rejecting nested `{{'on'}}`),
and `some (matlabCharEq pattern v)` on non-cell values (rejecting column char `['o';'n']`). -/
def matlabStrcmpScalar (v : Value) (pattern : String) : Option Bool :=
  match v with
  | .cell dims elems =>
      if dims == [1, 1] then
        match elems with
        | [e] => some (matlabCharEq pattern e)
        | _ => none
      else none
  | _ => some (matlabCharEq pattern v)

/-- Odd-indexed key lookup from `get_var.m` (`names = varargin(1:2:end);
i = find(strcmp(varname, names), 1)`): examines ONLY odd positions (0, 2, 4, ...),
compares cell elements using `matlabCharEq` (char-only, NEVER unwrapping nested
`{'key'}` or `{{'key'}}`), and returns the value for the first matching key. -/
def lookupOddKey (key : String) : List Value → Option Value
  | k :: v :: rest => if matlabCharEq key k then some v else lookupOddKey key rest
  | _ => none

def getVarFuel : Nat → String → List Value → Option Value
  | 0, _, _ => none
  | fuel + 1, key, xs =>
      match lookupOddKey key xs with
      | some v => some v
      | none =>
          match lookupOddKey "defaults" xs with
          | some (.cell _ defs) => getVarFuel fuel key defs
          | _ => none

def getVarList (key : String) (xs : List Value) : Value :=
  (getVarFuel (xs.length + 8) key xs).getD (.array .double [1, 1] [(.nan, .finite 0)])

/-- Exact `complex_conj_init.m` `defaults` cell array (lines 31–44, 12 pairs in order). -/
def initializerDefaultsArgs : Args :=
  [("drawing_revision", num 3),
   ("n_inputs", num 1),
   ("n_bits", num 18),
   ("bin_pt", num 17),
   ("floating_point", text "off"),
   ("float_type", text "single"),
   ("exp_width", num 8),
   ("frac_width", num 24),
   ("csp_latency", num 1),
   ("overflow", text "Wrap"),
   ("reg_retiming", text "on"),
   ("draw_version", num 2)]

/-- Exact `('defaults', defaults, varargin{:})` argument list passed to `get_var`,
`same_state`, and `save_state` in `complex_conj_init.m`. -/
def stateKeyList (defaults : Args) (varargin : List Value) : List Value :=
  text "defaults" :: serializeArgs defaults :: varargin

def keyedArgs (defaults args : Args) : Args :=
  ("defaults", serializeArgs defaults) :: args

theorem matlab_11_classes_and_values :
    -- All 11 numeric+logical classes are non-char and convert exact integers
    ([Class.double, .single, .int8, .uint8, .int16, .uint16,
      .int32, .uint32, .int64, .uint64, .logical].all fun c => c != .char) = true ∧
    -- UTF-16 surrogate pairs (U+1D11E MUSICAL SYMBOL G CLEF)
    utf16 "𝄞" = [0xD834, 0xDD1E] ∧
    isequal (text "𝄞") (row [0xD834, 0xDD1E]) = true ∧
    sameValues (text "𝄞") (row [0xD834, 0xDD1E]) = false ∧
    -- ±Inf and imaginary-NaN distinctions
    isequal (.array .double [1, 1] [(.posInf, .finite 0)]) (.array .double [1, 1] [(.negInf, .finite 0)]) = false ∧
    isequal (.array .double [1, 1] [(.finite 1, .nan)]) (.array .double [1, 1] [(.finite 1, .nan)]) = false ∧
    isequaln (.array .double [1, 1] [(.finite 1, .nan)]) (.array .double [1, 1] [(.finite 1, .nan)]) = true ∧
    -- Empty array shapes distinguished by dims
    isequaln (.array .double [0, 0] []) (.array .double [0, 2] []) = false ∧
    isequaln (.array .double [0, 2] []) (.array .double [2, 0] []) = false ∧
    -- Nested cell class distinction in sameValues
    sameValues (.cell [1, 1] [.array .double [1, 1] [realNumber 1]])
               (.cell [1, 1] [.array .int32 [1, 1] [realNumber 1]]) = false := by
  decide

theorem strcmp_positive_and_negative :
    -- Positive standalone strcmp: row char and 1×1 scalar cell of row char
    matlabCharEq "on" (text "on") = true ∧
    matlabCharEq "" (.array .char [0, 0] []) = true ∧
    matlabCharEq "" (.array .char [1, 0] []) = true ∧
    matlabStrcmp (text "on") "on" = true ∧
    matlabStrcmp (.cell [1, 1] [text "on"]) "on" = true ∧
    matlabStrcmpScalar (text "on") "on" = some true ∧
    matlabStrcmpScalar (.cell [1, 1] [text "on"]) "on" = some true ∧
    -- Negative standalone strcmp: column char ['o';'n'], nested {{'on'}}, empty {}, non-1×1 cell, numeric
    matlabCharEq "on" (.array .char [2, 1] [realNumber 111, realNumber 110]) = false ∧
    matlabStrcmp (.array .char [2, 1] [realNumber 111, realNumber 110]) "on" = false ∧
    matlabStrcmpScalar (.array .char [2, 1] [realNumber 111, realNumber 110]) "on" = some false ∧
    matlabStrcmp (.cell [1, 1] [.cell [1, 1] [text "on"]]) "on" = false ∧
    matlabStrcmpScalar (.cell [1, 1] [.cell [1, 1] [text "on"]]) "on" = some false ∧
    matlabStrcmp (.cell [0, 0] []) "on" = false ∧
    matlabStrcmpScalar (.cell [0, 0] []) "on" = none ∧
    matlabStrcmpScalar (.cell [1, 2] [text "on", text "on"]) "on" = none ∧
    matlabStrcmp (num 1) "on" = false ∧
    -- Cell-element strcmp in get_var: NEVER unwraps scalar cell {'n_inputs'}!
    matlabCharEq "n_inputs" (.cell [1, 1] [text "n_inputs"]) = false := by
  decide

theorem get_var_positive_and_negative :
    -- Positive: override beats defaults, first duplicate key wins, value position ignored, defaults fallback
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs [text "n_inputs", num 4]) = num 4 ∧
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs [text "n_inputs", num 4, text "n_inputs", num 9]) = num 4 ∧
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs [text "other", text "n_inputs", text "n_inputs", num 5]) = num 5 ∧
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs []) = num 1 ∧
    -- Leading ('defaults', defaults, varargin{:}) shadows trailing 'defaults' in varargin
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs [text "defaults", serializeArgs [("n_inputs", num 99)]]) = num 1 ∧
    -- Negative: cell-element strcmp NEVER unwraps nested {'n_inputs'} or column char key, falling back to defaults
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs [.cell [1, 1] [text "n_inputs"], num 4]) = num 1 ∧
    getVarList "n_inputs" (stateKeyList initializerDefaultsArgs [.array .char [8, 1] (utf16 "n_inputs" |>.map fun n => realNumber n), num 4]) = num 1 ∧
    -- Missing everywhere returns double NaN
    getVarList "nonexistent" (stateKeyList initializerDefaultsArgs []) = .array .double [1, 1] [(.nan, .finite 0)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Evaluated mask, `bus_float_format`, validation, and UI callbacks -/

structure MaskValues where
  nInputs : Value
  nBits : Value
  binPt : Value
  floatingPoint : Value
  floatType : Value
  expWidth : Value
  fracWidth : Value
  latency : Value
  overflow : Value

/-- Exact SID 415 mask `<Initialization>` parameter order (`complex_conj-library-mask.xml` lines 11–20). -/
def maskCallback (m : MaskValues) : Args :=
  [("n_inputs", m.nInputs),
   ("n_bits", m.nBits),
   ("bin_pt", m.binPt),
   ("floating_point", m.floatingPoint),
   ("float_type", m.floatType),
   ("exp_width", m.expWidth),
   ("frac_width", m.fracWidth),
   ("csp_latency", m.latency),
   ("overflow", m.overflow)]

/-- Exact evaluated SID 415 library mask defaults (`n_inputs=0`, `floating_point='on'`→`1`, `float_type='single'`→`1`). -/
def libraryMaskValues : MaskValues :=
  ⟨num 0, num 18, num 17, num 1, num 1, num 8, num 24, num 1, text "Wrap"⟩

/-- Exact `get_var(..., 'defaults', defaults, varargin{:})` reads from `complex_conj_init.m` lines 47–55. -/
def readMaskList (varargin : List Value) : MaskValues :=
  let key := stateKeyList initializerDefaultsArgs varargin
  let get := fun name => getVarList name key
  ⟨get "n_inputs", get "n_bits", get "bin_pt", get "floating_point", get "float_type",
   get "exp_width", get "frac_width", get "csp_latency", get "overflow"⟩

def asScalarRealFiniteInt : Value → Option Int
  | .array c [1, 1] [x] => if c = .char then none else asInteger x
  | _ => none

theorem scalar_int_all_11_classes (c : Class) (z : Int) (hc : c ≠ .char) :
    asScalarRealFiniteInt (.array c [1, 1] [realNumber z]) = some z := by
  simp [asScalarRealFiniteInt, hc, asInteger, realNumber]

theorem scalar_int_rejects_nonfinite_complex_char_cell :
    asScalarRealFiniteInt (.array .double [1, 1] [(.posInf, .finite 0)]) = none ∧
    asScalarRealFiniteInt (.array .double [1, 1] [(.negInf, .finite 0)]) = none ∧
    asScalarRealFiniteInt (.array .double [1, 1] [(.nan, .finite 0)]) = none ∧
    asScalarRealFiniteInt (.array .double [1, 1] [(.finite 1, .nan)]) = none ∧
    asScalarRealFiniteInt (.array .double [1, 1] [(.finite 1, .finite 1)]) = none ∧
    asScalarRealFiniteInt (.array .double [1, 1] [(.finite (mkRat 3 2), .finite 0)]) = none ∧
    asScalarRealFiniteInt (.array .double [0, 0] []) = none ∧
    asScalarRealFiniteInt (.array .double [1, 2] [realNumber 1, realNumber 2]) = none ∧
    asScalarRealFiniteInt (text "1") = none ∧
    asScalarRealFiniteInt (.cell [1, 1] [num 1]) = none := by
  decide

/-- Exact `private/bus_float_format.m`:
`if isequal(float_type, 2) || strcmp(float_type, 'custom')` selects custom mode and
validates positive scalar real finite integer `exp_width` and `frac_width`;
otherwise selects single precision `(8, 24)` and `width = exp_width + frac_width`. -/
def busFloatFormat (floatType expWidth fracWidth : Value) :
    Except ConfigError (Int × Int × Int × String) := do
  let isCustom ←
    if isequal floatType (num 2) then .ok true
    else match matlabStrcmpScalar floatType "custom" with
      | some b => .ok b
      | none => .error (.badParameter "float_type")
  if isCustom then
    let some ew := asScalarRealFiniteInt expWidth | throw (.badParameter "exp_width")
    if ew ≤ 0 then throw (.nonpositiveExpWidth ew)
    let some fw := asScalarRealFiniteInt fracWidth | throw (.badParameter "frac_width")
    if fw ≤ 0 then throw (.nonpositiveFracWidth fw)
    return (ew + fw, ew, fw, "custom")
  else
    return (32, 8, 24, "single")

/-- Exact MATLAB `switch overflow` (char-vector equality only; rejects cells, column char, and numerics). -/
def parseOverflowValue (v : Value) : Option Overflow :=
  if matlabCharEq "Wrap" v then some .wrap
  else if matlabCharEq "Saturate" v then some .saturate
  else if matlabCharEq "Flag as error" v then some .flagError
  else none

/-- Exact pre-cache validation from `complex_conj_init.m` lines 58–88 on evaluated
MATLAB `Value`s. Runs BEFORE `same_state`, `check_mask_type`, and `begin_bus_redraw`. -/
def validateMask (m : MaskValues) : Except ConfigError (Option Circuit) := do
  let some nIn := asScalarRealFiniteInt m.nInputs | throw (.badParameter "n_inputs")
  if nIn < 0 then throw (.negativeLaneCount nIn)
  if nIn = 0 then return none
  let some fpStrcmp := matlabStrcmpScalar m.floatingPoint "on"
    | throw (.badParameter "floating_point")
  let isFloat := fpStrcmp || isequal m.floatingPoint (num 1)
  let (compWidth, ew, fw, bp, mode) ←
    if isFloat then do
      let (w, ew, fw, _) ← busFloatFormat m.floatType m.expWidth m.fracWidth
      .ok (w, ew, fw, (0 : Int), Mode.floating)
    else do
      let some nb := asScalarRealFiniteInt m.nBits | throw (.badParameter "n_bits")
      if nb ≤ 0 then throw (.nonpositiveBitWidth nb)
      let some bp := asScalarRealFiniteInt m.binPt | throw (.badParameter "bin_pt")
      if nb < bp then throw (.binaryPointExceedsWidth bp nb)
      .ok (nb, (8 : Int), (24 : Int), bp, Mode.fixed)
  let some lat := asScalarRealFiniteInt m.latency | throw (.badParameter "csp_latency")
  if lat < 0 then throw (.negativeLatency lat)
  let some ov := parseOverflowValue m.overflow | throw (.badParameter "overflow")
  return some ⟨nIn.toNat, compWidth.toNat, bp, mode, ov, lat.toNat, ew, fw⟩

def validateArgsList (varargin : List Value) : Except ConfigError (Option Circuit) :=
  validateMask (readMaskList varargin)

def resolveArgsList (varargin : List Value) : Except ConfigError (Option Circuit) :=
  (validateArgsList varargin).bind finish

def resolveArgs (args : Args) : Except ConfigError (Option Circuit) :=
  resolveArgsList (encodeArgs args)

/-- Exact SID 415 mask UI callbacks (`complex_conj-library-mask.xml` lines 49–87),
returning `(param, enabled)` updates in exact `set_param_state` call order. -/
def uiCallbacks (param : String) (floating floatType : String) : List (String × Bool) :=
  let fp := floating == "on"
  let custom := floatType == "custom"
  if param == "floating_point" then
    [("float_type", fp),
     ("exp_width", fp && custom),
     ("frac_width", fp && custom),
     ("n_bits", !fp),
     ("bin_pt", !fp)]
  else if param == "float_type" then
    [("exp_width", custom),
     ("frac_width", custom)]
  else []

theorem ui_callbacks_exact (f ft : String) :
    uiCallbacks "floating_point" f ft =
      [("float_type", f == "on"),
       ("exp_width", f == "on" && ft == "custom"),
       ("frac_width", f == "on" && ft == "custom"),
       ("n_bits", !(f == "on")),
       ("bin_pt", !(f == "on"))] ∧
    uiCallbacks "float_type" f ft =
      [("exp_width", ft == "custom"),
       ("frac_width", ft == "custom")] := ⟨rfl, rfl⟩

theorem evaluated_defaults_and_float_witnesses :
    -- Empty args use initializerDefaultsArgs -> active 1-lane fixed 18_17 Wrap lat 1
    resolveArgs [] = .ok (some ⟨1, 18, 17, .fixed, .wrap, 1, 8, 24⟩) ∧
    -- Saved SID 415 library mask -> empty portless block
    resolveArgs (maskCallback libraryMaskValues) = .ok none ∧
    -- Scalar cell {'on'} enables floating; nested {{'on'}} stays fixed; non-1×1 cell errors
    resolveArgs [("n_inputs", num 1), ("floating_point", .cell [1, 1] [text "on"])] =
      .ok (some ⟨1, 32, 0, .floating, .wrap, 1, 8, 24⟩) ∧
    resolveArgs [("n_inputs", num 1), ("floating_point", .cell [1, 1] [.cell [1, 1] [text "on"]])] =
      .ok (some ⟨1, 18, 17, .fixed, .wrap, 1, 8, 24⟩) ∧
    resolveArgs [("n_inputs", num 1), ("floating_point", .cell [1, 2] [text "on", text "on"])] =
      .error (.badParameter "floating_point") ∧
    -- Logical bin_pt is accepted in fixed mode (R2025a logical->double cast)
    resolveArgs [("n_inputs", num 1), ("n_bits", num 4), ("bin_pt", .array .logical [1, 1] [realNumber 1])] =
      .ok (some ⟨1, 4, 1, .fixed, .wrap, 1, 8, 24⟩) ∧
    -- switch overflow rejects scalar cell {'Wrap'}
    resolveArgs [("n_inputs", num 1), ("overflow", .cell [1, 1] [text "Wrap"])] =
      .error (.badParameter "overflow") ∧
    -- Custom float via string 'custom' or scalar cell {'custom'} or numeric 2
    resolveArgs [("n_inputs", num 2), ("floating_point", text "on"), ("float_type", text "custom"),
                 ("exp_width", num 5), ("frac_width", num 11)] =
      .ok (some ⟨2, 16, 0, .floating, .wrap, 1, 5, 11⟩) ∧
    resolveArgs [("n_inputs", num 2), ("floating_point", num 1), ("float_type", .cell [1, 1] [text "custom"]),
                 ("exp_width", num 5), ("frac_width", num 11)] =
      .ok (some ⟨2, 16, 0, .floating, .wrap, 1, 5, 11⟩) := by
  decide

/-! ## 5. Cache lifecycle: `same_state` v3, `same_state_exact`, `save_state`, `invalidate_state`, `begin_bus_redraw` -/

abbrev HashFn := Value → Nat

structure CacheState where
  version : Option Value := none
  stateHash : Option Nat := none
  snapshot : Option Value := none
  parameters : Option Args := none
  persistent : Bool := false

def keyCell (args : List Value) : Value :=
  .cell [1, args.length] args

/-- `same_state.m` v3: requires `state_snapshot_version == 3` (`isequal`), non-empty
`state == hashcell(varargin)`, and typed recursive `same_values(state_snapshot, varargin)`. -/
def sameState (hash : HashFn) (c : CacheState) (args : List Value) : Bool :=
  let kv := keyCell args
  c.version.any (fun v => isequal v (num 3)) &&
  decide (c.stateHash = some (hash kv)) &&
  c.snapshot.any (fun v => sameValues v kv)

def parameterMatch (ps a : Args) : Bool :=
  decide ((ps.map Prod.fst).eraseDups.length = a.length) &&
    a.all fun p => (ps.reverse.lookup p.1).any fun v =>
      decide (outerClass v = outerClass p.2) && isequaln v p.2

/-- `same_state_exact.m` (used by child `bus_expand_init.m`): requires `sameState` PLUS
exact parameter field count, outer class, and `isequaln` match on `UserData.parameters`. -/
def sameStateExact (hash : HashFn) (c : CacheState) (a : Args) : Bool :=
  sameState hash c (encodeArgs a) && c.parameters.any (fun ps => parameterMatch ps a)

/-- `save_state.m` record construction: library blocks omit `state`/`version`/`snapshot`
while still persisting `parameters` and `UserDataPersistent = 'on'`. -/
def saveStateRecord (hash : HashFn) (isLibrary : Bool) (stateArgs : List Value)
    (paramArgs : Args) : CacheState :=
  if isLibrary then ⟨none, none, none, some paramArgs, true⟩
  else
    let kv := keyCell stateArgs
    ⟨some (num 3), some (hash kv), some kv, some paramArgs, true⟩

def saveState (hash : HashFn) (isLibrary : Bool) (args : Args) : CacheState :=
  saveStateRecord hash isLibrary (encodeArgs args) args

/-- Full `save_state.m` write semantics including the separate-key no-op write guard
(lines 66–77): returns `(didWrite, nextCache)`. -/
def saveStateApply (hash : HashFn) (isLibrary separateKey : Bool)
    (previous : CacheState) (stateArgs : List Value) (paramArgs : Args) : Bool × CacheState :=
  let next := saveStateRecord hash isLibrary stateArgs paramArgs
  if separateKey && previous.persistent then
    let sameVer := match previous.version, next.version with
      | none, none => true
      | some a, some b => isequaln a b
      | _, _ => false
    let sameHash := previous.stateHash == next.stateHash
    let sameSnap := match previous.snapshot, next.snapshot with
      | none, none => true
      | some a, some b => isequaln a b
      | _, _ => false
    let sameKey := sameState hash previous stateArgs
    let sameParams := match previous.parameters with
      | some ps => parameterMatch ps paramArgs
      | none => false
    if sameVer && sameHash && sameSnap && sameKey && sameParams then (false, previous)
    else (true, next)
  else (true, next)

/-- `begin_bus_redraw.m` lines 3–7: clears `user_data.state = []` while leaving
`version`, `snapshot`, `parameters`, and `persistent` intact. -/
def beginBusRedrawCache (c : CacheState) : CacheState :=
  { c with stateHash := none }

/-- `invalidate_state.m` lines 3–8: clears `ud.state = []` when `parameters` is present
and `state` is non-empty, leaving `version`, `snapshot`, `parameters`, and `persistent` intact. -/
def invalidateState (c : CacheState) : CacheState :=
  if c.parameters.isSome && c.stateHash.isSome then { c with stateHash := none } else c

private theorem option_any_iff {α : Type} (p : α → Bool) (v : Option α) :
    v.any p = true ↔ ∃ x, v = some x ∧ p x = true := by cases v <;> simp

theorem sameState_iff (hash : HashFn) (c : CacheState) (args : List Value) :
    sameState hash c args = true ↔
      (∃ v, c.version = some v ∧ isequal v (num 3) = true) ∧
      c.stateHash = some (hash (keyCell args)) ∧
      ∃ v, c.snapshot = some v ∧ view true v = view true (keyCell args) := by
  simp [sameState, option_any_iff, sameValues, and_assoc]

theorem saved_state_hit (hash : HashFn) (a b : Args) :
    sameState hash (saveState hash false a) (encodeArgs b) = true ↔
      hash (keyCell (encodeArgs a)) = hash (keyCell (encodeArgs b)) ∧
      view true (keyCell (encodeArgs a)) = view true (keyCell (encodeArgs b)) := by
  have hv : isequal (num 3) (num 3) = true := by decide
  simp [sameState, saveState, saveStateRecord, hv, sameValues]

theorem collision_misses_v3 (hash : HashFn) (c : CacheState) (args : List Value)
    (h : ∀ v, c.snapshot = some v → view true v ≠ view true (keyCell args)) :
    sameState hash c args = false := by
  rw [← Bool.not_eq_true, sameState_iff]
  rintro ⟨_, _, v, hv, hv'⟩
  exact h v hv hv'

theorem class_only_change_misses_v3 (hash : HashFn) (k : String) (c1 c2 : Class)
    (d1 d2 : List Nat) (xs1 xs2 : List Number) (hdiff : c1 ≠ c2 ∨ d1 ≠ d2 ∨ xs1 ≠ xs2) :
    sameState hash
      (saveState hash false (keyedArgs initializerDefaultsArgs [(k, .array c1 d1 xs1)]))
      (encodeArgs (keyedArgs initializerDefaultsArgs [(k, .array c2 d2 xs2)])) = false := by
  rw [← Bool.not_eq_true, saved_state_hit]
  intro hit
  have he := hit.2
  simp only [keyedArgs, encodeArgs, keyCell, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, view, views, List.cons.injEq, List.append_cancel_left_eq,
    Token.leaf.injEq, ↓reduceIte, Option.some.injEq, and_true] at he
  rcases hdiff with hc | hd | hxs
  · exact hc he.2.1
  · exact hd he.2.2.1
  · exact hxs he.2.2.2

/-- Non-vacuous `begin_bus_redraw` cache clearing for ANY general `old : CacheState`:
clears `stateHash`, preserves `version`/`snapshot`/`parameters`/`persistent`, and forces
`sameState` and `sameStateExact` to `false` for EVERY hash function and EVERY key. -/
theorem beginBusRedraw_clears_cache (old : CacheState) :
    (beginBusRedrawCache old).stateHash = none ∧
    (beginBusRedrawCache old).snapshot = old.snapshot ∧
    (beginBusRedrawCache old).parameters = old.parameters ∧
    (∀ h key, sameState h (beginBusRedrawCache old) key = false) ∧
    (∀ h a, sameStateExact h (beginBusRedrawCache old) a = false) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro h key; simp [beginBusRedrawCache, sameState]
  · intro h a; simp [beginBusRedrawCache, sameStateExact, sameState]

/-- Non-vacuous `invalidate_state` proof on ANY general `old : CacheState` (and any
populated `saveState`): clears `stateHash` when `parameters` is present while keeping
`snapshot` and `parameters` intact, and misses `sameState` / `sameStateExact` for all
hash functions and keys. -/
theorem invalidateState_preserves_snapshot (old : CacheState) :
    (invalidateState old).snapshot = old.snapshot ∧
    (invalidateState old).parameters = old.parameters := by
  unfold invalidateState
  split <;> exact ⟨rfl, rfl⟩

theorem invalidateState_clears_populated (old : CacheState)
    (hp : old.parameters.isSome = true) :
    (invalidateState old).stateHash = none ∧
    (invalidateState old).snapshot = old.snapshot ∧
    (∀ h key, sameState h (invalidateState old) key = false) ∧
    (∀ h a, sameStateExact h (invalidateState old) a = false) := by
  cases hs : old.stateHash with
  | none =>
    simp [invalidateState, hs, sameState, sameStateExact]
  | some _ =>
    simp [invalidateState, hp, hs, sameState, sameStateExact]

theorem invalidateState_clears_saved (h0 : HashFn) (prevArgs : Args) :
    let saved := saveState h0 false prevArgs
    (invalidateState saved).stateHash = none ∧
    (invalidateState saved).snapshot = some (keyCell (encodeArgs prevArgs)) ∧
    (invalidateState saved).parameters = some prevArgs ∧
    (∀ h key, sameState h (invalidateState saved) key = false) ∧
    (∀ h a, sameStateExact h (invalidateState saved) a = false) := by
  dsimp only
  simp [invalidateState, saveState, saveStateRecord, sameState, sameStateExact]

theorem library_save_never_hits (h0 h : HashFn) (a : Args) (key : List Value) :
    sameState h (saveState h0 true a) key = false := by
  simp [saveState, saveStateRecord, sameState]

theorem separate_key_noop_guard (h : HashFn) (stateArgs : List Value) (paramArgs : Args) :
    let prev := saveStateRecord h false stateArgs paramArgs
    let res := saveStateApply h false true prev stateArgs paramArgs
    prev.persistent = true ∧
    (sameState h prev stateArgs = true ∧ parameterMatch paramArgs paramArgs = true →
      res = (false, prev)) := by
  dsimp only
  refine ⟨rfl, ?_⟩
  intro ⟨hkey, hpm⟩
  have hv : isequaln (num 3) (num 3) = true := by decide
  have hs : isequaln (keyCell stateArgs) (keyCell stateArgs) = true := by
    simp [isequaln]
  simp only [saveStateApply, saveStateRecord, Bool.false_eq_true, ↓reduceIte] at hkey ⊢
  simp [hv, hs, hkey, hpm]

end CasperLean.ComplexConjFull
