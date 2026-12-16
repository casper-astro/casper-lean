import Std

/-!
Resolved, freshly generated Hilbert family at the pinned CASPER revision.
This is a represented component circuit, not `Netlist.run` and not a claim of
MATLAB/System Generator execution. The source checker binds the drawing below
to the actual initializer, mask, and reachable child source snapshots.
-/
namespace Casper.Blocks.HilbertFamily

def catalogEntry : String := "casper_library_ffts_internal/hilbert"
def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"

inductive Mode where
  | fixed | single | custom
  deriving DecidableEq, Repr

/-- Scalar mask values after expression evaluation. Int preserves negative cases.
`cached` and `maskMatches` are explicit outcomes of the source frontend helpers. -/
structure Parameters where
  nInputs : Int := 0
  bitWidth : Int := 18
  binaryPoint : Int := 17
  floatingPoint : Int := 0
  floatType : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  addLatency : Int := 1
  convLatency : Int := 1
  misc : String := "off"
  cached : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq, Repr

def maskDefaults : Parameters := {}
/-- Numeric view of the initializer defaults at the standard binary point. -/
def numericFallbackRepresentative : Parameters := { nInputs := 1 }

structure Config where
  lanes : Nat
  width : Nat
  binaryPoint : Int
  mode : Mode
  expWidth : Nat
  precision : Nat
  addLatency : Nat
  convLatency : Nat
  misc : Bool
  deriving DecidableEq, Repr

/-- Domain of the normalized scalar circuit. Raw selectors are decoded first. -/
inductive Boundary where
  | negativeLanes | nonBooleanFloating | nonpositiveWidth | binaryPointAboveWidth
  | negativeAddLatency | negativeConversionLatency | nonpositiveFloatFormat
  deriving DecidableEq, Repr

inductive Resolution where
  | unchanged | maskError | empty | outside (why : Boundary) | circuit (cfg : Config)
  deriving DecidableEq, Repr

def selectedMode (p : Parameters) : Mode :=
  if p.floatingPoint = 0 then .fixed else if p.floatType = 2 then .custom else .single

def resolvedWidth (p : Parameters) : Int :=
  if p.floatingPoint = 1 then (if p.floatType = 2 then p.expWidth + p.fracWidth else 32)
  else p.bitWidth

def resolve (p : Parameters) : Resolution :=
  if p.cached then .unchanged
  else if !p.maskMatches then .maskError
  else if p.nInputs = 0 then .empty
  else if p.nInputs < 0 then .outside .negativeLanes
  else if p.floatingPoint ≠ 0 ∧ p.floatingPoint ≠ 1 then .outside .nonBooleanFloating
  else if resolvedWidth p ≤ 0 then .outside .nonpositiveWidth
  else if p.floatingPoint = 0 ∧ p.bitWidth < p.binaryPoint then
    .outside .binaryPointAboveWidth
  else if p.addLatency < 0 then .outside .negativeAddLatency
  else if p.floatingPoint = 0 ∧ p.convLatency < 0 then
    .outside .negativeConversionLatency
  else if p.floatingPoint = 1 ∧ p.floatType = 2 ∧ (p.expWidth < 2 ∨ p.fracWidth < 2) then
    .outside .nonpositiveFloatFormat
  else .circuit {
    lanes := p.nInputs.toNat, width := (resolvedWidth p).toNat,
    binaryPoint := if p.floatingPoint = 1 then 0 else p.binaryPoint,
    mode := selectedMode p,
    expWidth := if p.floatType = 2 then p.expWidth.toNat else 8,
    precision := if p.floatType = 2 then p.fracWidth.toNat else 24,
    addLatency := p.addLatency.toNat,
    convLatency := if p.floatingPoint = 0 then p.convLatency.toNat else 0,
    misc := p.misc == "on" }

theorem configurations_exhaustive (p : Parameters) :
    resolve p = .unchanged ∨ resolve p = .maskError ∨ resolve p = .empty ∨
    (∃ b, resolve p = .outside b) ∨ (∃ c, resolve p = .circuit c) := by
  cases h : resolve p with
  | unchanged => exact Or.inl rfl
  | maskError => exact Or.inr (Or.inl rfl)
  | empty => exact Or.inr (Or.inr (Or.inl rfl))
  | outside b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))
  | circuit c => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)))

theorem cached_priority (p : Parameters) (h : p.cached = true) :
    resolve p = .unchanged := by simp [resolve, h]

theorem mask_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = false) : resolve p = .maskError := by
  simp [resolve, hc, hm]

theorem empty_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (hn : p.nInputs = 0) : resolve p = .empty := by
  simp [resolve, hc, hm, hn]

theorem mask_default_empty : resolve maskDefaults = .empty := by decide
theorem single_width_reset :
    resolve { nInputs := 1, floatingPoint := 1, expWidth := 5, fracWidth := 11 } =
      .circuit ⟨1, 32, 0, .single, 8, 24, 1, 0, false⟩ := by decide
theorem negative_lanes_witness :
    resolve { nInputs := -1 } = .outside .negativeLanes := by decide
theorem negative_binary_point_supported :
    resolve {
      nInputs := 1, bitWidth := 1, binaryPoint := -7, addLatency := 0,
      convLatency := 0, misc := "on" } =
      .circuit ⟨1, 1, -7, .fixed, 8, 24, 0, 0, true⟩ := by decide
theorem fixed_resolver_witness (n w a d : Nat) (b : Int)
    (hb : b ≤ (w : Int) + 1) (misc : Bool) :
    resolve {
      nInputs := (n+1 : Nat), bitWidth := (w+1 : Nat), binaryPoint := b,
      addLatency := a, convLatency := d, misc := if misc then "on" else "off" } =
    .circuit ⟨n+1, w+1, b, .fixed, 8, 24, a, d, misc⟩ := by
  have hn : (n : Int)+1 ≠ 0 := by omega
  have hnneg : ¬ (n : Int)+1 < 0 := by omega
  have hw : ¬ (w : Int)+1 ≤ 0 := by omega
  have ha : ¬ (a : Int) < 0 := by omega
  have hd : ¬ (d : Int) < 0 := by omega
  cases misc <;> simp [resolve, resolvedWidth, selectedMode, hn, hnneg, hw, ha, hd,
    show ¬ (w : Int)+1 < b by omega]

theorem single_resolver_witness (n a : Nat) (d : Int) (misc : Bool) :
    resolve {
      nInputs := (n+1 : Nat), floatingPoint := 1, addLatency := a,
      convLatency := d, misc := if misc then "on" else "off" } =
    .circuit ⟨n+1, 32, 0, .single, 8, 24, a, 0, misc⟩ := by
  have hn : (n : Int)+1 ≠ 0 := by omega
  have hnneg : ¬ (n : Int)+1 < 0 := by omega
  have ha : ¬ (a : Int) < 0 := by omega
  cases misc <;> simp [resolve, resolvedWidth, selectedMode, hn, hnneg, ha]

theorem custom_resolver_witness (n e p a : Nat) (d : Int) (misc : Bool) :
    resolve {
      nInputs := (n+1 : Nat), floatingPoint := 1, floatType := 2,
      expWidth := (e+2 : Nat), fracWidth := (p+2 : Nat), addLatency := a,
      convLatency := d, misc := if misc then "on" else "off" } =
    .circuit ⟨n+1, (e+2)+(p+2), 0, .custom, e+2, p+2, a, 0, misc⟩ := by
  have hn : (n : Int)+1 ≠ 0 := by omega
  have hnneg : ¬ (n : Int)+1 < 0 := by omega
  have ha : ¬ (a : Int) < 0 := by omega
  have he : ¬ (e : Int)+2 < 2 := by omega
  have hp : ¬ (p : Int)+2 < 2 := by omega
  have hw : ¬ (e : Int)+2+((p : Int)+2) ≤ 0 := by omega
  have hen : ((e : Int)+2).toNat = e+2 := by omega
  have hwn : ((e : Int)+2+((p : Int)+2)).toNat = (e+2)+(p+2) := by omega
  cases misc <;> simp [resolve, resolvedWidth, selectedMode, hn, hnneg, ha, he, hp, hw, hen, hwn] <;> omega

def latency (c : Config) : Nat :=
  c.addLatency + if c.mode = .fixed then c.convLatency else 0

def inputPorts (c : Config) : List (String × Nat) :=
  if c.lanes = 0 then [] else [("a", 1), ("b", 2)] ++
    if c.misc then [("misci", 3)] else []

def outputPorts (c : Config) : List (String × Nat) :=
  if c.lanes = 0 then [] else [("even", 1), ("odd", 2)] ++
    if c.misc then [("misco", 3)] else []

def arithmeticName (c : Config) (name : String) : String :=
  if c.mode = .fixed then name else "fp_" ++ name

def commonNodes (c : Config) : List String :=
  ["a", "b", "munge_a", "munge_b", "bus_expand_a", "bus_expand_b",
   arithmeticName c "add_even_real", arithmeticName c "sub_odd_imag", arithmeticName c "sub_even_imag", arithmeticName c "add_odd_real", "Concat",
   "bus_expand", "ri_to_c", "ri_to_c1", "munge_even", "munge_odd", "even", "odd"]

def commonWires (c : Config) : List (String × String) :=
  [("a/1", "munge_a/1"), ("b/1", "munge_b/1"),
   ("munge_a/1", "bus_expand_a/1"), ("munge_b/1", "bus_expand_b/1"),
   ("bus_expand_a/1", arithmeticName c "add_even_real/1"), ("bus_expand_b/1", arithmeticName c "add_even_real/2"),
   ("bus_expand_a/1", arithmeticName c "sub_odd_imag/2"), ("bus_expand_b/1", arithmeticName c "sub_odd_imag/1"),
   ("bus_expand_a/2", arithmeticName c "sub_even_imag/1"), ("bus_expand_b/2", arithmeticName c "sub_even_imag/2"),
   ("bus_expand_a/2", arithmeticName c "add_odd_real/1"), ("bus_expand_b/2", arithmeticName c "add_odd_real/2"),
   (arithmeticName c "add_even_real/1", "Concat/1"), (arithmeticName c "sub_odd_imag/1", "Concat/2"),
   (arithmeticName c "sub_even_imag/1", "Concat/3"), (arithmeticName c "add_odd_real/1", "Concat/4"),
   ("bus_expand/3", "ri_to_c/2"), ("bus_expand/1", "ri_to_c/1"),
   ("bus_expand/2", "ri_to_c1/2"), ("bus_expand/4", "ri_to_c1/1"),
   ("ri_to_c/1", "munge_even/1"), ("ri_to_c1/1", "munge_odd/1"),
   ("munge_even/1", "even/1"), ("munge_odd/1", "odd/1")]

def nodes (c : Config) : List String :=
  if c.lanes = 0 then [] else commonNodes c ++
    (if c.mode = .fixed then ["bus_scale", "bus_convert"] else []) ++
    (if c.misc then ["misci", "dmisc", "misco"] else [])

def wires (c : Config) : List (String × String) :=
  if c.lanes = 0 then [] else commonWires c ++
    (if c.mode = .fixed then
      [("Concat/1", "bus_scale/1"), ("bus_scale/1", "bus_convert/1"),
       ("bus_convert/1", "bus_expand/1")]
     else [("Concat/1", "bus_expand/1")]) ++
    (if c.misc then [("misci/1", "dmisc/1"), ("dmisc/1", "misco/1")] else [])

theorem generated_structure (c : Config) (hn : c.lanes ≠ 0) :
    (nodes c).length = 18 + (if c.mode = .fixed then 2 else 0) +
      (if c.misc then 3 else 0) ∧
    (wires c).length = 24 + (if c.mode = .fixed then 3 else 1) +
      (if c.misc then 2 else 0) := by
  cases hm : c.mode <;> cases hb : c.misc <;>
    simp [nodes, wires, commonNodes, commonWires, hn, hm, hb]

theorem empty_structure (c : Config) (hn : c.lanes = 0) :
    nodes c = [] ∧ wires c = [] ∧ inputPorts c = [] ∧ outputPorts c = [] := by
  simp [nodes, wires, inputPorts, outputPorts, hn]

theorem public_ports (c : Config) (hn : c.lanes ≠ 0) :
    inputPorts c = [("a", 1), ("b", 2)] ++ (if c.misc then [("misci", 3)] else []) ∧
    outputPorts c = [("even", 1), ("odd", 2)] ++ (if c.misc then [("misco", 3)] else []) := by
  simp [inputPorts, outputPorts, hn]

theorem no_control_ports (c : Config) :
    ("reset", 4) ∉ inputPorts c ∧ ("en", 4) ∉ inputPorts c ∧
    ("valid", 4) ∉ outputPorts c ∧ ("ready", 4) ∉ outputPorts c := by
  by_cases hn : c.lanes = 0 <;> cases hm : c.misc <;>
    simp [inputPorts, outputPorts, hn, hm]

structure Complex (α : Type) where
  re : α
  im : α
  deriving DecidableEq, Repr

structure Frame (α : Type) (n : Nat) where
  a : Fin n → Complex α
  b : Fin n → Complex α

structure Outputs (α : Type) (n : Nat) where
  even : Fin n → Complex α
  odd : Fin n → Complex α

structure SplitBus (α : Type) (n : Nat) where
  real : Fin n → α
  imag : Fin n → α

def regroup (xs : Fin n → Complex α) : SplitBus α n :=
  ⟨fun i => (xs i).re, fun i => (xs i).im⟩

def interleave (xs : SplitBus α n) : Fin n → Complex α := fun i => ⟨xs.real i, xs.imag i⟩

theorem packing_inverse (xs : Fin n → Complex α) : interleave (regroup xs) = xs := by
  funext i
  cases h : xs i
  simp [interleave, regroup, h]

theorem splitting_inverse (xs : SplitBus α n) : regroup (interleave xs) = xs := by
  cases xs
  rfl

/-- Both the original interleaved and the grouped bus indices are explicit.
The component-index type avoids a division-by-zero or a hidden nonempty premise. -/
def inputIndex (n : Nat) (imag : Bool) (i : Fin n) : Nat := 2 * i.val + if imag then 1 else 0
def groupedIndex (n : Nat) (imag : Bool) (i : Fin n) : Nat := i.val + if imag then n else 0

theorem input_index_bound (i : Fin n) (imag : Bool) : inputIndex n imag i < 2 * n := by
  have := i.isLt
  cases imag <;> simp [inputIndex] <;> omega

theorem grouped_index_bound (i : Fin n) (imag : Bool) : groupedIndex n imag i < 2 * n := by
  have := i.isLt
  cases imag <;> simp [groupedIndex] <;> omega

theorem component_identity (i j : Fin n) (ri rj : Bool)
    (h : inputIndex n ri i = inputIndex n rj j) : i = j ∧ ri = rj := by
  cases ri <;> cases rj <;> simp [inputIndex] at h ⊢ <;> try omega
  all_goals apply Fin.ext; omega

theorem grouped_component_identity (i j : Fin n) (ri rj : Bool)
    (h : groupedIndex n ri i = groupedIndex n rj j) : i = j ∧ ri = rj := by
  have hi := i.isLt
  have hj := j.isLt
  cases ri <;> cases rj <;> simp [groupedIndex] at h ⊢ <;> try omega
  all_goals apply Fin.ext; omega

theorem component_exhaustive (k n : Nat) (hk : k < 2*n) :
    ∃ (i : Fin n) (imag : Bool), inputIndex n imag i = k := by
  refine ⟨⟨k/2, by omega⟩, k%2 == 1, ?_⟩
  by_cases h : k%2 = 1 <;> simp [inputIndex, h] <;> omega

theorem grouped_components_exhaustive (k n : Nat) (hk : k < 2*n) :
    ∃ (i : Fin n) (imag : Bool), groupedIndex n imag i = k := by
  by_cases h : k < n
  · exact ⟨⟨k, h⟩, false, by simp [groupedIndex]⟩
  · exact ⟨⟨k-n, by omega⟩, true, by simp [groupedIndex]; omega⟩

/-- Concatenated arithmetic buses in their actual source order. -/
structure Slots (α : Type) (n : Nat) where
  evenReal : Fin n → α
  oddImag : Fin n → α
  evenImag : Fin n → α
  oddReal : Fin n → α

def mapSlots (f : α → β) (xs : Slots α n) : Slots β n :=
  ⟨fun i => f (xs.evenReal i), fun i => f (xs.oddImag i),
   fun i => f (xs.evenImag i), fun i => f (xs.oddReal i)⟩

def outputPermutation : List Nat := [0, 2, 3, 1]

def reassemble (xs : Slots α n) : Outputs α n :=
  ⟨interleave ⟨xs.evenReal, xs.evenImag⟩, interleave ⟨xs.oddReal, xs.oddImag⟩⟩

theorem output_routing (xs : Slots α n) (i : Fin n) :
    (reassemble xs).even i = ⟨xs.evenReal i, xs.evenImag i⟩ ∧
    (reassemble xs).odd i = ⟨xs.oddReal i, xs.oddImag i⟩ := by
  exact ⟨rfl, rfl⟩

def halfRange (widthPred : Nat) : Int := 2 ^ widthPred
def SignedRange (h x : Int) : Prop := -h ≤ x ∧ x < h
def UnsignedRange (h x : Int) : Prop := 0 ≤ x ∧ x < 2 * h

theorem halfRange_positive (w : Nat) : 0 < halfRange w := by
  induction w with
  | zero => decide
  | succ w ih => simp [halfRange, Int.pow_succ] at *; omega

def encodeSigned (h x : Int) : Int := if x < 0 then x + 2 * h else x
def decodeSigned (h x : Int) : Int := if h ≤ x then x - 2 * h else x

theorem signed_encoding (h x : Int) (hh : 0 < h) (hx : SignedRange h x) :
    UnsignedRange h (encodeSigned h x) ∧ decodeSigned h (encodeSigned h x) = x := by
  unfold SignedRange at hx
  unfold UnsignedRange encodeSigned decodeSigned
  split <;> split <;> omega

theorem signed_decoding (h x : Int) (_hh : 0 < h) (hx : UnsignedRange h x) :
    SignedRange h (decodeSigned h x) ∧ encodeSigned h (decodeSigned h x) = x := by
  unfold UnsignedRange at hx
  unfold SignedRange encodeSigned decodeSigned
  split <;> split <;> omega

/-- Exact wrap for the represented W+1-to-W conversion domain. -/
def wrap (h x : Int) : Int :=
  if h ≤ x then x - 2 * h else if x < -h then x + 2 * h else x

/-- Independent modular specification; the quotient witness is not a premise. -/
def WrapSpec (h x y : Int) : Prop := SignedRange h y ∧ ∃ k : Int, x = y + (2 * h) * k

theorem wrap_in_range (h x : Int) (hx : SignedRange h x) : wrap h x = x := by
  unfold SignedRange at hx
  simp [wrap, show ¬ h ≤ x by omega, show ¬ x < -h by omega]

theorem wrap_contract (h x : Int) (_hh : 0 < h) (lo : -2 * h ≤ x) (hi : x < 2 * h) :
    WrapSpec h x (wrap h x) := by
  unfold WrapSpec SignedRange wrap
  split
  · constructor
    · omega
    · exact ⟨1, by omega⟩
  · split
    · constructor
      · omega
      · exact ⟨-1, by omega⟩
    · constructor
      · omega
      · exact ⟨0, by omega⟩

/-- Round integer numerator / 2 to nearest, with even ties, including negatives. -/
def roundHalf (z : Int) : Int := if z % 4 = 3 then z / 2 + 1 else z / 2

def HalfEven (z y : Int) : Prop :=
  -1 ≤ 2 * y - z ∧ 2 * y - z ≤ 1 ∧ (z % 2 = 1 → y % 2 = 0)

theorem round_half_contract (z : Int) : HalfEven z (roundHalf z) := by
  unfold HalfEven roundHalf
  split <;> omega

theorem round_half_unique (z x y : Int) (hx : HalfEven z x) (hy : HalfEven z y) : x = y := by
  unfold HalfEven at *
  omega

theorem round_half_even (k : Int) : roundHalf (2 * k) = k := by
  unfold roundHalf
  split <;> omega

theorem round_half_bounds (h z : Int) (_hh : 0 < h) (lo : -2 * h ≤ z) (hi : z < 2 * h) :
    -h ≤ roundHalf z ∧ roundHalf z ≤ h := by
  have hr := round_half_contract z
  unfold HalfEven at hr
  omega

def saturate (h x : Int) : Int := max (-h) (min (h-1) x)

def SaturationSpec (h x y : Int) : Prop :=
  SignedRange h y ∧ (x < -h → y = -h) ∧ (h ≤ x → y = h-1) ∧ (SignedRange h x → y = x)

theorem saturation_contract (h x : Int) (hh : 0 < h) :
    SaturationSpec h x (saturate h x) := by
  unfold SaturationSpec SignedRange saturate
  omega

def convertFixed (h z : Int) : Int := saturate h (roundHalf z)

def ConvertSpec (h z y : Int) : Prop :=
  ∃ rounded : Int, HalfEven z rounded ∧ SaturationSpec h rounded y

theorem fixed_conversion_contract (h z : Int) (hh : 0 < h)
    (lo : -2 * h ≤ z) (hi : z < 2 * h) : ConvertSpec h z (convertFixed h z) := by
  have := round_half_bounds h z hh lo hi
  exact ⟨roundHalf z, round_half_contract z, saturation_contract _ _ hh⟩

theorem full_range_error (h z : Int) (hh : 0 < h) (lo : -2*h ≤ z) (hi : z < 2*h) :
    SignedRange h (convertFixed h z) ∧ -1 ≤ 2*convertFixed h z-z ∧ 2*convertFixed h z-z ≤ 1 := by
  have hr := round_half_contract z
  unfold HalfEven at hr
  unfold SignedRange convertFixed saturate
  omega

theorem no_wrap_error_bound (h z : Int) (hr : SignedRange h (roundHalf z)) :
    -1 ≤ 2 * convertFixed h z - z ∧ 2 * convertFixed h z - z ≤ 1 := by
  have hc := round_half_contract z
  unfold SignedRange at hr
  unfold HalfEven at hc
  unfold convertFixed saturate
  omega

def FrameLegal (h : Int) (x : Frame Int n) : Prop := ∀ i,
  SignedRange h (x.a i).re ∧ SignedRange h (x.a i).im ∧
  SignedRange h (x.b i).re ∧ SignedRange h (x.b i).im

/-- Exact source-wired W+1 signed arithmetic after the input regrouping children. -/
def arithmetic (h : Int) (x : Frame Int n) : Slots Int n :=
  let a := regroup x.a
  let b := regroup x.b
  ⟨fun i => wrap (2*h) (a.real i + b.real i),
   fun i => wrap (2*h) (b.real i - a.real i),
   fun i => wrap (2*h) (a.imag i - b.imag i),
   fun i => wrap (2*h) (a.imag i + b.imag i)⟩

theorem arithmetic_exact (h : Int) (x : Frame Int n) (hx : FrameLegal h x) (i : Fin n) :
    (arithmetic h x).evenReal i = (x.a i).re + (x.b i).re ∧
    (arithmetic h x).oddImag i = (x.b i).re - (x.a i).re ∧
    (arithmetic h x).evenImag i = (x.a i).im - (x.b i).im ∧
    (arithmetic h x).oddReal i = (x.a i).im + (x.b i).im := by
  have hi := hx i
  unfold SignedRange at hi
  simp only [arithmetic, regroup]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply wrap_in_range; constructor <;> omega

def executeFixed (h : Int) (x : Frame Int n) : Outputs Int n :=
  reassemble (mapSlots (convertFixed h) (arithmetic h x))

/-- Independent public formula, directly on input lanes; no graph/interpreter call. -/
def fixedFormula (h : Int) (x : Frame Int n) : Outputs Int n :=
  ⟨fun i => ⟨saturate h (roundHalf ((x.a i).re + (x.b i).re)),
             saturate h (roundHalf ((x.a i).im - (x.b i).im))⟩,
   fun i => ⟨saturate h (roundHalf ((x.a i).im + (x.b i).im)),
             saturate h (roundHalf ((x.b i).re - (x.a i).re))⟩⟩

theorem fixed_sample_contract (h : Int) (x : Frame Int n) (hx : FrameLegal h x) :
    executeFixed h x = fixedFormula h x := by
  have he : (executeFixed h x).even = (fixedFormula h x).even := by
    funext i
    have hi := arithmetic_exact h x hx i
    simp [executeFixed, reassemble, interleave, mapSlots, fixedFormula, convertFixed, hi.1, hi.2.2.1]
  have ho : (executeFixed h x).odd = (fixedFormula h x).odd := by
    funext i
    have hi := arithmetic_exact h x hx i
    simp [executeFixed, reassemble, interleave, mapSlots, fixedFormula, convertFixed, hi.2.1, hi.2.2.2]
  cases heq : executeFixed h x
  cases hfq : fixedFormula h x
  simp_all

def FixedContract (h : Int) (x : Frame Int n) (y : Outputs Int n) : Prop := ∀ i,
  ConvertSpec h ((x.a i).re + (x.b i).re) (y.even i).re ∧
  ConvertSpec h ((x.a i).im - (x.b i).im) (y.even i).im ∧
  ConvertSpec h ((x.a i).im + (x.b i).im) (y.odd i).re ∧
  ConvertSpec h ((x.b i).re - (x.a i).re) (y.odd i).im

theorem fixed_numerical_contract (h : Int) (hh : 0 < h) (x : Frame Int n)
    (hx : FrameLegal h x) : FixedContract h x (executeFixed h x) := by
  rw [fixed_sample_contract h x hx]
  intro i
  have hi := hx i
  unfold SignedRange at hi
  dsimp [fixedFormula]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply fixed_conversion_contract h _ hh <;> omega

def zeroFrame (n : Nat) : Frame Int n := ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩

theorem zero_frame_legal (h : Int) (hh : 0 < h) (n : Nat) : FrameLegal h (zeroFrame n) := by
  intro i
  simp [zeroFrame, SignedRange]
  omega

theorem productive_fixed_class (w n : Nat) :
    ∃ x : Frame Int n, FrameLegal (halfRange w) x ∧
      FixedContract (halfRange w) x (executeFixed (halfRange w) x) := by
  have hh := halfRange_positive w
  exact ⟨zeroFrame n, zero_frame_legal _ hh n,
    fixed_numerical_contract _ hh _ (zero_frame_legal _ hh n)⟩

theorem saturation_ties :
    convertFixed 8 15 = 7 ∧ convertFixed 8 (-15) = -8 ∧
    roundHalf 1 = 0 ∧ roundHalf 3 = 2 ∧ roundHalf (-1) = 0 ∧ roundHalf (-3) = -2 := by decide

theorem one_bit_boundary : convertFixed 1 1 = 0 ∧ convertFixed 1 (-1) = 0 := by decide

theorem positive_difference_saturates (h : Int) (hh : 0 < h) :
    convertFixed h (2*h-1) = h-1 := by
  have hr := round_half_contract (2*h-1)
  unfold HalfEven at hr
  unfold convertFixed saturate
  omega

theorem sign_order_witness :
    (executeFixed 8 (⟨fun _ : Fin 1 => ⟨3, 0⟩, fun _ => ⟨1, 0⟩⟩)).even 0 = ⟨2, 0⟩ ∧
    (executeFixed 8 (⟨fun _ : Fin 1 => ⟨3, 0⟩, fun _ => ⟨1, 0⟩⟩)).odd 0 = ⟨0, -1⟩ := by decide

/- Exact source equations for the represented operations and all ordered parameters. -/
theorem catalogEntry_equation :
    catalogEntry  = ("casper_library_ffts_internal/hilbert") := rfl

theorem sourceRevision_equation :
    sourceRevision  = ("6989d899ee09873333fdad1b6c182869bcfa027f") := rfl

theorem maskDefaults_equation :
    maskDefaults = ⟨0,18,17,0,1,8,24,1,1,"off",false,true⟩ := rfl

theorem numericFallbackRepresentative_equation :
    numericFallbackRepresentative  = ({ nInputs := 1 }) := rfl

theorem selectedMode_equation (p : Parameters) :
    selectedMode p = (if p.floatingPoint = 0 then .fixed else if p.floatType = 2 then .custom else .single) := rfl

theorem resolvedWidth_equation (p : Parameters) :
    resolvedWidth p = (
      if p.floatingPoint = 1 then (if p.floatType = 2 then p.expWidth + p.fracWidth else 32)
      else p.bitWidth) := rfl

theorem latency_equation (c : Config) :
    latency c = (c.addLatency + if c.mode = .fixed then c.convLatency else 0) := rfl

theorem inputPorts_equation (c : Config) :
    inputPorts c = (
      if c.lanes = 0 then [] else [("a", 1), ("b", 2)] ++
        if c.misc then [("misci", 3)] else []) := rfl

theorem outputPorts_equation (c : Config) :
    outputPorts c = (
      if c.lanes = 0 then [] else [("even", 1), ("odd", 2)] ++
        if c.misc then [("misco", 3)] else []) := rfl

theorem arithmeticName_equation (c : Config) (name : String) :
    arithmeticName c name = (if c.mode = .fixed then name else "fp_" ++ name) := rfl

theorem commonNodes_equation (c : Config) :
    commonNodes c = (
      ["a", "b", "munge_a", "munge_b", "bus_expand_a", "bus_expand_b",
       arithmeticName c "add_even_real", arithmeticName c "sub_odd_imag", arithmeticName c "sub_even_imag", arithmeticName c "add_odd_real", "Concat",
       "bus_expand", "ri_to_c", "ri_to_c1", "munge_even", "munge_odd", "even", "odd"]) := rfl

theorem commonWires_equation (c : Config) :
    commonWires c = (
      [("a/1", "munge_a/1"), ("b/1", "munge_b/1"),
       ("munge_a/1", "bus_expand_a/1"), ("munge_b/1", "bus_expand_b/1"),
       ("bus_expand_a/1", arithmeticName c "add_even_real/1"), ("bus_expand_b/1", arithmeticName c "add_even_real/2"),
       ("bus_expand_a/1", arithmeticName c "sub_odd_imag/2"), ("bus_expand_b/1", arithmeticName c "sub_odd_imag/1"),
       ("bus_expand_a/2", arithmeticName c "sub_even_imag/1"), ("bus_expand_b/2", arithmeticName c "sub_even_imag/2"),
       ("bus_expand_a/2", arithmeticName c "add_odd_real/1"), ("bus_expand_b/2", arithmeticName c "add_odd_real/2"),
       (arithmeticName c "add_even_real/1", "Concat/1"), (arithmeticName c "sub_odd_imag/1", "Concat/2"),
       (arithmeticName c "sub_even_imag/1", "Concat/3"), (arithmeticName c "add_odd_real/1", "Concat/4"),
       ("bus_expand/3", "ri_to_c/2"), ("bus_expand/1", "ri_to_c/1"),
       ("bus_expand/2", "ri_to_c1/2"), ("bus_expand/4", "ri_to_c1/1"),
       ("ri_to_c/1", "munge_even/1"), ("ri_to_c1/1", "munge_odd/1"),
       ("munge_even/1", "even/1"), ("munge_odd/1", "odd/1")]) := rfl

theorem nodes_equation (c : Config) :
    nodes c = (
      if c.lanes = 0 then [] else commonNodes c ++
        (if c.mode = .fixed then ["bus_scale", "bus_convert"] else []) ++
        (if c.misc then ["misci", "dmisc", "misco"] else [])) := rfl

theorem wires_equation (c : Config) :
    wires c = (
      if c.lanes = 0 then [] else commonWires c ++
        (if c.mode = .fixed then
          [("Concat/1", "bus_scale/1"), ("bus_scale/1", "bus_convert/1"),
           ("bus_convert/1", "bus_expand/1")]
         else [("Concat/1", "bus_expand/1")]) ++
        (if c.misc then [("misci/1", "dmisc/1"), ("dmisc/1", "misco/1")] else [])) := rfl

theorem inputIndex_equation (n : Nat) (imag : Bool) (i : Fin n) :
    inputIndex n imag i = (2 * i.val + if imag then 1 else 0) := rfl

theorem groupedIndex_equation (n : Nat) (imag : Bool) (i : Fin n) :
    groupedIndex n imag i = (i.val + if imag then n else 0) := rfl

theorem outputPermutation_equation :
    outputPermutation  = ([0, 2, 3, 1]) := rfl

theorem roundHalf_equation (z : Int) :
    roundHalf z = (if z % 4 = 3 then z / 2 + 1 else z / 2) := rfl

theorem saturate_equation (h x : Int) :
    saturate h x = (max (-h) (min (h-1) x)) := rfl

theorem convertFixed_equation (h z : Int) :
    convertFixed h z = (saturate h (roundHalf z)) := rfl

end Casper.Blocks.HilbertFamily
