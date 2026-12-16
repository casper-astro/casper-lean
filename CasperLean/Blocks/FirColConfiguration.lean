import Std

/-! Column parameters, resolved coefficient codes and parent netlist at
ae0a1f9e9c6024a59410d6ca41f0443e9f646898. The evaluated mask front end
and its state transitions are defined in FirColModel. -/

namespace Casper.FirCol

structure Config where
  coeffCodes : List Int
  coeffWidth : Nat
  coeffBP : Int
  multLatency : Nat
  addLatency : Nat
  firstStageHdl : Bool
  adderImp : String
  deriving DecidableEq, Repr

def Config.nInputs (c : Config) : Nat := c.coeffCodes.length

def Config.coefficient (c : Config) (i : Nat) : Int := c.coeffCodes[i]?.getD 0

/-- Coherent resolved MATLAB 2D storage in column-major linear order. -/
structure CoefficientArray where
  data : List Int
  rows : Nat
  cols : Nat
  coherent : data.length = rows * cols

def CoefficientArray.row (xs : List Int) : CoefficientArray :=
  ⟨xs, 1, xs.length, by simp⟩

def CoefficientArray.column (xs : List Int) : CoefficientArray :=
  ⟨xs, xs.length, 1, by simp⟩

structure RawParams where
  nInputs : Int
  coeff : CoefficientArray
  coeffWidth : Int
  coeffBP : Int
  multLatency : Int
  addLatency : Int
  firstStageHdl : String
  adderImp : String

/-- The numeric coefficient is supplied as an externally resolved code, so this
does not identify binary floating 0.1 with an exact fixed-point code. -/
def maskDefaults (resolvedTenthCode : Int) : RawParams :=
  ⟨0, CoefficientArray.row [resolvedTenthCode], 25, 24, 3, 2, "off", "Fabric"⟩

def fallbackDefaults (resolvedTenthCode : Int) : RawParams :=
  { maskDefaults resolvedTenthCode with nInputs := 1 }

theorem mask_fallback_count_distinction (k : Int) :
    (maskDefaults k).nInputs = 0 ∧ (fallbackDefaults k).nInputs = 1 ∧
    (maskDefaults k).coeffWidth = 25 ∧ (maskDefaults k).coeffBP = 24 ∧
    (maskDefaults k).multLatency = 3 ∧ (maskDefaults k).addLatency = 2 ∧
    (maskDefaults k).firstStageHdl = "off" ∧
    (maskDefaults k).adderImp = "Fabric" := by
  simp [maskDefaults, fallbackDefaults]

theorem resolved_defaults (k : Int) :
    maskDefaults k = ⟨0, CoefficientArray.row [k], 25, 24, 3, 2, "off", "Fabric"⟩ ∧
    fallbackDefaults k = ⟨1, CoefficientArray.row [k], 25, 24, 3, 2, "off", "Fabric"⟩ :=
  ⟨rfl, rfl⟩

inductive ResolveError where
  | maskMismatch | count | width | coefficientCount | wordWidth | wordPoint
  | emptyEdit | unresolved | settings | negativeMultiplierLatency | negativeAdderLatency
  | treeLimit | munge | deleteLines | child | wiring | cleanup | save
  deriving DecidableEq, Repr

/-- At this layer the selected vector already contains the resolved per-tap codes. -/
def sourceConfig (p : RawParams) : Config :=
  ⟨p.coeff.data, p.coeffWidth.toNat, p.coeffBP, p.multLatency.toNat,
   p.addLatency.toNat, p.firstStageHdl == "on", p.adderImp⟩

/-- Active child diagnostics follow the parent checks. Only a tree validates flintmax. -/
def resolve (p : RawParams) : Except ResolveError (Option Config) :=
  if p.nInputs < 0 then .error .count
  else if p.nInputs = 0 then .ok none
  else if p.coeffWidth ≤ 0 then .error .width
  else if (p.coeff.rows ≠ 1 ∧ p.coeff.cols ≠ 1) ∨ (p.coeff.data.length : Int) ≠ p.nInputs
    then .error .coefficientCount
  else if p.multLatency < 0 then .error .negativeMultiplierLatency
  else if 1 < p.nInputs ∧ p.addLatency < 0 then .error .negativeAdderLatency
  else if 1 < p.nInputs ∧ (2^53 < p.nInputs ∨ 2^53 < p.addLatency) then .error .treeLimit
  else .ok (some (sourceConfig p))

def Admissible (p : RawParams) : Prop :=
  0 < p.nInputs ∧ 0 < p.coeffWidth ∧ (p.coeff.rows = 1 ∨ p.coeff.cols = 1) ∧
    (p.coeff.data.length : Int) = p.nInputs ∧ 0 ≤ p.multLatency ∧
    (1 < p.nInputs → 0 ≤ p.addLatency ∧ p.nInputs ≤ 2^53 ∧ p.addLatency ≤ 2^53)

theorem resolve_zero (p : RawParams) (h : p.nInputs = 0) :
    resolve p = .ok none := by simp [resolve, h]

theorem resolve_negative_count (p : RawParams) (h : p.nInputs < 0) :
    resolve p = .error .count := by rw [resolve, ite_eq_left h]

theorem resolve_width_error (p : RawParams) (hn : 0 < p.nInputs) (hw : p.coeffWidth ≤ 0) :
    resolve p = .error .width := by
  rw [resolve, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]

theorem resolve_count_error (p : RawParams) (hn : 0 < p.nInputs) (hw : 0 < p.coeffWidth)
    (hc : (p.coeff.rows ≠ 1 ∧ p.coeff.cols ≠ 1) ∨ (p.coeff.data.length : Int) ≠ p.nInputs) :
    resolve p = .error .coefficientCount := by
  rw [resolve, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc]

theorem configuration_coverage (p : RawParams) :
    resolve p =
      if p.nInputs < 0 then .error .count
      else if p.nInputs = 0 then .ok none
      else if p.coeffWidth < 1 then .error .width
      else if ¬ ((p.coeff.rows = 1 ∨ p.coeff.cols = 1) ∧ p.nInputs = p.coeff.data.length)
        then .error .coefficientCount
      else if p.multLatency < 0 then .error .negativeMultiplierLatency
      else if 2 ≤ p.nInputs ∧ p.addLatency < 0 then .error .negativeAdderLatency
      else if 2 ≤ p.nInputs ∧ max p.nInputs p.addLatency > 9007199254740992
        then .error .treeLimit
      else .ok (some ⟨p.coeff.data, p.coeffWidth.toNat, p.coeffBP,
        p.multLatency.toNat, p.addLatency.toNat, decide (p.firstStageHdl = "on"), p.adderImp⟩) := by
  have hw : p.coeffWidth ≤ 0 ↔ p.coeffWidth < 1 := by omega
  have hn : 1 < p.nInputs ↔ 2 ≤ p.nInputs := by omega
  have hc : ((p.coeff.rows ≠ 1 ∧ p.coeff.cols ≠ 1) ∨ (p.coeff.data.length : Int) ≠ p.nInputs) ↔
      ¬ ((p.coeff.rows = 1 ∨ p.coeff.cols = 1) ∧ p.nInputs = p.coeff.data.length) := by omega
  have ht : 2^53 < p.nInputs ∨ 2^53 < p.addLatency ↔
      max p.nInputs p.addLatency > 9007199254740992 := by omega
  simp only [resolve, hw, hn, hc, ht, sourceConfig, Bool.beq_eq_decide_eq]

theorem resolve_active (p : RawParams) (h : Admissible p) :
    resolve p = .ok (some (sourceConfig p)) := by
  unfold Admissible at h
  rw [resolve, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sourceConfig_count (p : RawParams) (hc : (p.coeff.data.length : Int) = p.nInputs) :
    (sourceConfig p).nInputs = p.nInputs.toNat := by simp [Config.nInputs, sourceConfig, ← hc]

theorem resolved_active_domain (p : RawParams) (c : Config)
    (h : resolve p = .ok (some c)) : Admissible p ∧ c = sourceConfig p := by
  unfold resolve at h
  repeat (split at h <;> try (solve | contradiction | simp at h))
  simp only [Except.ok.injEq, Option.some.injEq] at h
  exact ⟨by unfold Admissible; omega, h.symm⟩

theorem resolved_active_positive (p : RawParams) (c : Config)
    (h : resolve p = .ok (some c)) : 0 < c.nInputs ∧ 0 < c.coeffWidth := by
  obtain ⟨ha, rfl⟩ := resolved_active_domain p c h
  unfold Admissible at ha
  change 0 < p.coeff.data.length ∧ 0 < p.coeffWidth.toNat
  omega

theorem selected_coefficient (p : RawParams) (i : Nat) :
    (sourceConfig p).coefficient i = p.coeff.data[i]?.getD 0 := rfl

def positiveRequest (coeffs : List Int) (width mult add : Nat) (bp : Int)
    (first : String) (implementation : String) : RawParams :=
  ⟨coeffs.length, CoefficientArray.row coeffs, width, bp, mult, add, first, implementation⟩

theorem positive_request_admissible (coeffs : List Int) (width mult add : Nat)
    (bp : Int) (first implementation : String)
    (hn : 0 < coeffs.length) (hw : 0 < width)
    (ht : 1 < coeffs.length → coeffs.length ≤ 2^53 ∧ add ≤ 2^53) :
    Admissible (positiveRequest coeffs width mult add bp first implementation) := by
  simp [Admissible, positiveRequest, CoefficientArray.row, hn, hw]
  omega

theorem positive_request_resolves (coeffs : List Int) (width mult add : Nat)
    (bp : Int) (first implementation : String)
    (hn : 0 < coeffs.length) (hw : 0 < width)
    (ht : 1 < coeffs.length → coeffs.length ≤ 2^53 ∧ add ≤ 2^53) :
    resolve (positiveRequest coeffs width mult add bp first implementation) =
      .ok (some ⟨coeffs, width, bp, mult, add, first == "on", implementation⟩) := by
  exact resolve_active _
    (positive_request_admissible coeffs width mult add bp first implementation hn hw ht)

theorem singleton_ignores_negative_add_latency (k bp add : Int) (width mult : Nat)
    (hw : 0 < width) :
    resolve ⟨1, CoefficientArray.row [k], width, bp, mult, add, "off", "Fabric"⟩ =
      .ok (some ⟨[k], width, bp, mult, add.toNat, false, "Fabric"⟩) := by
  apply resolve_active
  simp [Admissible, CoefficientArray.row, hw]

theorem zero_priority_witness (k : Int) :
    resolve ⟨0, CoefficientArray.row [k], -5, -9, -7, -3, "invalid", "invalid"⟩ =
      .ok none := rfl

theorem matrix_rejected :
    resolve ⟨6, ⟨[1, 2, 3, 4, 5, 6], 2, 3, rfl⟩,
      25, 24, 3, 2, "off", "Fabric"⟩ = .error .coefficientCount := rfl

inductive Side where | real | imag deriving DecidableEq, Repr

def Side.port : Side → Nat | .real => 1 | .imag => 2

def laneOutputPort (i : Nat) (side : Side) : Nat := 2 * i + side.port

def sumOutputPort (c : Config) (side : Side) : Nat := 2 * c.nInputs + side.port

theorem lane_output_port_identity (i j : Nat) (a b : Side) :
    laneOutputPort i a = laneOutputPort j b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [laneOutputPort, Side.port] <;> omega

theorem lane_output_before_sums (c : Config) (i : Nat) (a b : Side)
    (hi : i < c.nInputs) : laneOutputPort i a < sumOutputPort c b := by
  cases a <;> cases b <;> simp only [laneOutputPort, sumOutputPort, Side.port] <;> omega

theorem sums_distinct (c : Config) :
    sumOutputPort c .real ≠ sumOutputPort c .imag := by
  simp [sumOutputPort, Side.port]

inductive Node where
  | input (i : Nat) (side : Side)
  | tap (i : Nat)
  | forward (i : Nat) (side : Side)
  | sum (side : Side)
  | tree (side : Side)
  | syncConstant (side : Side)
  | terminator (side : Side)
  deriving DecidableEq, Repr

def Node.name : Node → String
  | .input i .real => "real" ++ toString (i + 1)
  | .input i .imag => "imag" ++ toString (i + 1)
  | .tap i => "fir_tap" ++ toString (i + 1)
  | .forward i .real => "real_out" ++ toString (i + 1)
  | .forward i .imag => "imag_out" ++ toString (i + 1)
  | .sum .real => "real_sum"
  | .sum .imag => "imag_sum"
  | .tree .real => "adder_tree1"
  | .tree .imag => "adder_tree2"
  | .syncConstant .real => "c1"
  | .syncConstant .imag => "c2"
  | .terminator .real => "term1"
  | .terminator .imag => "term2"

structure TapSettings where
  coefficient : Int
  width : Nat
  bp : Int
  latency : Nat
  deriving DecidableEq, Repr

def tapSettings (c : Config) (i : Nat) : TapSettings :=
  ⟨c.coefficient i, c.coeffWidth, c.coeffBP, c.multLatency⟩

/-- Column-major linear indexing preserves the original lane order in either
vector orientation. The child gets the element at the very same index. -/
theorem vector_lane_order (p : RawParams) (xs : List Int) (i : Nat) :
    (CoefficientArray.column xs).data = xs ∧
    (CoefficientArray.column xs).rows = xs.length ∧ (CoefficientArray.column xs).cols = 1 ∧
    (CoefficientArray.row xs).data = xs ∧
    (CoefficientArray.row xs).rows = 1 ∧ (CoefficientArray.row xs).cols = xs.length ∧
    (tapSettings (sourceConfig {p with coeff := CoefficientArray.column xs}) i).coefficient =
      xs[i]?.getD 0 ∧
    (tapSettings (sourceConfig {p with coeff := CoefficientArray.row xs}) i).coefficient =
      xs[i]?.getD 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure TreeSettings where
  nInputs : Nat
  latency : Nat
  firstStageHdl : Bool
  adderImp : String
  deriving DecidableEq, Repr

def treeSettings (c : Config) : TreeSettings :=
  ⟨c.nInputs, c.addLatency, c.firstStageHdl, c.adderImp⟩

/-- This is the complete set of settings the parent passes to a child tree.
Floating-point/dvalid and unset primitive defaults remain inherited resolution
boundaries. The canonical model resolves the child to fixed-point, dvalid off. -/
def effectiveTreeSettings (c : Config) : Option TreeSettings :=
  if 1 < c.nInputs then some (treeSettings c) else none

theorem singleton_no_tree_settings (c : Config) (h : c.nInputs = 1) :
    effectiveTreeSettings c = none := by simp [effectiveTreeSettings, h]

inductive Component where
  /-- No explicit Port argument is present in the source's inport calls. -/
  | inport
  | outport (port : Nat)
  | tap (settings : TapSettings)
  | tree (settings : TreeSettings)
  | syncConstant (display arith : String) (value width bp : Nat) (explicitPeriod : Bool)
  | terminator
  deriving DecidableEq, Repr

structure Wire where
  src : Node
  srcPort : Nat
  dst : Node
  dstPort : Nat
  deriving DecidableEq, Repr

structure Drawing where
  blocks : List (Node × Component)
  wires : List Wire
  deriving DecidableEq, Repr

def emptyDrawing : Drawing := ⟨[], []⟩

def laneBlocks (c : Config) (i : Nat) : List (Node × Component) :=
  [(.input i .real, .inport), (.input i .imag, .inport),
   (.tap i, .tap (tapSettings c i)),
   (.forward i .real, .outport (laneOutputPort i .real)),
   (.forward i .imag, .outport (laneOutputPort i .imag))]

def sumBlocks (c : Config) : List (Node × Component) :=
  [(.sum .real, .outport (sumOutputPort c .real)),
   (.sum .imag, .outport (sumOutputPort c .imag))]

def treeBlocks (c : Config) : List (Node × Component) :=
  [(.tree .real, .tree (treeSettings c)), (.tree .imag, .tree (treeSettings c)),
   (.syncConstant .real, .syncConstant "Fixed-point" "Unsigned" 1 1 0 true),
   (.syncConstant .imag, .syncConstant "Fixed-point" "Unsigned" 1 1 0 true),
   (.terminator .real, .terminator), (.terminator .imag, .terminator)]

def treeWires : List Wire :=
  [⟨.tree .real, 1, .terminator .real, 1⟩,
   ⟨.tree .imag, 1, .terminator .imag, 1⟩,
   ⟨.syncConstant .real, 1, .tree .real, 1⟩,
   ⟨.syncConstant .imag, 1, .tree .imag, 1⟩,
   ⟨.tree .real, 2, .sum .real, 1⟩,
   ⟨.tree .imag, 2, .sum .imag, 1⟩]

def productWire (c : Config) (i : Nat) (side : Side) : Wire :=
  if 1 < c.nInputs then ⟨.tap i, side.port + 2, .tree side, i + 2⟩
  else ⟨.tap i, side.port + 2, .sum side, 1⟩

def laneWires (c : Config) (i : Nat) : List Wire :=
  [⟨.input i .real, 1, .tap i, 1⟩,
   ⟨.input i .imag, 1, .tap i, 2⟩,
   ⟨.tap i, 1, .forward i .real, 1⟩,
   ⟨.tap i, 2, .forward i .imag, 1⟩,
   productWire c i .real, productWire c i .imag]

def drawing (c : Config) : Drawing :=
  if c.nInputs = 0 then emptyDrawing
  else
    ⟨(List.range c.nInputs).flatMap (laneBlocks c) ++ sumBlocks c ++
      (if 1 < c.nInputs then treeBlocks c else []),
     (if 1 < c.nInputs then treeWires else []) ++
      (List.range c.nInputs).flatMap (laneWires c)⟩

theorem empty_drawing (c : Config) (h : c.nInputs = 0) :
    drawing c = emptyDrawing := by simp [drawing, h]

theorem singleton_bypass (c : Config) (h : c.nInputs = 1) (side : Side) :
    productWire c 0 side = ⟨.tap 0, side.port + 2, .sum side, 1⟩ := by
  simp [productWire, h]

theorem singleton_adder_parameters_inert (c : Config) (h : c.nInputs = 1)
    (add : Nat) (first : Bool) (implementation : String) :
    drawing { c with
      addLatency := add
      firstStageHdl := first
      adderImp := implementation } = drawing c := by
  simp [drawing, Config.nInputs] at h ⊢
  simp [h, laneBlocks, sumBlocks, laneWires, productWire, tapSettings,
    Config.coefficient, laneOutputPort, sumOutputPort, Config.nInputs]

theorem multiple_lane_product_wiring (c : Config) (h : 1 < c.nInputs)
    (i : Nat) (side : Side) :
    productWire c i side = ⟨.tap i, side.port + 2, .tree side, i + 2⟩ := by
  simp [productWire, h]

theorem forwarding_wires (c : Config) (i : Nat) :
    (laneWires c i).take 4 =
      [⟨.input i .real, 1, .tap i, 1⟩, ⟨.input i .imag, 1, .tap i, 2⟩,
       ⟨.tap i, 1, .forward i .real, 1⟩, ⟨.tap i, 2, .forward i .imag, 1⟩] := rfl

theorem product_input_identity (c : Config) (h : 1 < c.nInputs)
    (i j : Nat) (side : Side) :
    (productWire c i side).dstPort = (productWire c j side).dstPort ↔ i = j := by
  simp [productWire, h]

theorem product_input_order (c : Config) (h : 1 < c.nInputs)
    (i j : Nat) (side : Side) :
    (productWire c i side).dstPort < (productWire c j side).dstPort ↔ i < j := by
  simp [productWire, h]

private theorem flatMap_fixed_length {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (h : ∀ a, (f a).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, h, ih, Nat.add_mul, Nat.add_comm]

theorem drawing_sizes (c : Config) (h : 0 < c.nInputs) :
    (drawing c).blocks.length = 5 * c.nInputs + 2 +
      (if 1 < c.nInputs then 6 else 0) ∧
    (drawing c).wires.length = 6 * c.nInputs +
      (if 1 < c.nInputs then 6 else 0) := by
  have hb : ((List.range c.nInputs).flatMap (laneBlocks c)).length = c.nInputs * 5 := by
    simpa using flatMap_fixed_length (List.range c.nInputs) (laneBlocks c) 5
      (fun _ => rfl)
  have hw : ((List.range c.nInputs).flatMap (laneWires c)).length = c.nInputs * 6 := by
    simpa using flatMap_fixed_length (List.range c.nInputs) (laneWires c) 6
      (fun _ => rfl)
  simp only [drawing, show c.nInputs ≠ 0 by omega, ite_false,
    List.length_append, hb, hw]
  by_cases ht : 1 < c.nInputs <;>
    simp [ht, sumBlocks, treeBlocks, treeWires, Nat.mul_comm, Nat.add_comm]

end Casper.FirCol

namespace Casper.FirCol

theorem parent_names (i : Nat) :
    [Node.input i .real, .input i .imag, .tap i, .forward i .real, .forward i .imag,
     .sum .real, .sum .imag, .tree .real, .tree .imag, .syncConstant .real, .syncConstant .imag,
     .terminator .real, .terminator .imag].map Node.name =
    ["real" ++ toString (i+1), "imag" ++ toString (i+1), "fir_tap" ++ toString (i+1),
     "real_out" ++ toString (i+1), "imag_out" ++ toString (i+1), "real_sum", "imag_sum",
     "adder_tree1", "adder_tree2", "c1", "c2", "term1", "term2"] := rfl

theorem parent_components (c : Config) (i : Nat) :
    laneBlocks c i =
      [(.input i .real, .inport), (.input i .imag, .inport),
       (.tap i, .tap ⟨c.coeffCodes[i]?.getD 0, c.coeffWidth, c.coeffBP, c.multLatency⟩),
       (.forward i .real, .outport (2*i+1)), (.forward i .imag, .outport (2*i+2))] ∧
    sumBlocks c = [(.sum .real, .outport (2*c.nInputs+1)), (.sum .imag, .outport (2*c.nInputs+2))] ∧
    treeBlocks c =
      [(.tree .real, .tree ⟨c.nInputs, c.addLatency, c.firstStageHdl, c.adderImp⟩),
       (.tree .imag, .tree ⟨c.nInputs, c.addLatency, c.firstStageHdl, c.adderImp⟩),
       (.syncConstant .real, .syncConstant "Fixed-point" "Unsigned" 1 1 0 true),
       (.syncConstant .imag, .syncConstant "Fixed-point" "Unsigned" 1 1 0 true),
       (.terminator .real, .terminator), (.terminator .imag, .terminator)] := ⟨rfl,rfl,rfl⟩

theorem parent_wiring (c : Config) (i : Nat) :
    laneWires c i =
      [⟨.input i .real, 1, .tap i, 1⟩, ⟨.input i .imag, 1, .tap i, 2⟩,
       ⟨.tap i, 1, .forward i .real, 1⟩, ⟨.tap i, 2, .forward i .imag, 1⟩,
       if 1 < c.nInputs then ⟨.tap i, 3, .tree .real, i+2⟩ else ⟨.tap i, 3, .sum .real, 1⟩,
       if 1 < c.nInputs then ⟨.tap i, 4, .tree .imag, i+2⟩ else ⟨.tap i, 4, .sum .imag, 1⟩] ∧
    treeWires =
      [⟨.tree .real, 1, .terminator .real, 1⟩, ⟨.tree .imag, 1, .terminator .imag, 1⟩,
       ⟨.syncConstant .real, 1, .tree .real, 1⟩, ⟨.syncConstant .imag, 1, .tree .imag, 1⟩,
       ⟨.tree .real, 2, .sum .real, 1⟩, ⟨.tree .imag, 2, .sum .imag, 1⟩] := ⟨rfl,rfl⟩

theorem drawing_order (c : Config) (hn : 0 < c.nInputs) :
    drawing c =
      ⟨(List.range c.nInputs).flatMap (laneBlocks c) ++ sumBlocks c ++
          (if 2 ≤ c.nInputs then treeBlocks c else []),
       (if 2 ≤ c.nInputs then treeWires else []) ++ (List.range c.nInputs).flatMap (laneWires c)⟩ ∧
    effectiveTreeSettings c =
      if 2 ≤ c.nInputs then some ⟨c.nInputs, c.addLatency, c.firstStageHdl, c.adderImp⟩ else none := by
  rw [drawing, ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

end Casper.FirCol
