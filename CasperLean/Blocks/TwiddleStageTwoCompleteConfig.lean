import Std

/-! Resolved m2025a drawing of the exact twiddle_stage_2 catalog entry.
The raw integer fields are not silently coerced to natural numbers.  `Resolved`
is the represented primitive domain, not a claim about MATLAB error ordering.
Vendor defaults absent from the saved empty subsystem are stated separately. -/
namespace Casper.TwiddleStage2

structure Raw where
  nInputs : Int := 0
  fftSize : Int := 5
  inputBitWidth : Int := 18
  binPts : List Int := [17]
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 2
  async : Bool := false
  floating : Bool := false
  floatType : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  deriving DecidableEq, Repr

def catalogEntry : String := "casper_library_ffts_twiddle/twiddle_stage_2"
def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def maskDefaults : Raw := {}
def initializerDefaults : Raw := { nInputs := 1 }
def postRaw (p : Raw) : Int := p.multLatency + p.convLatency + p.addLatency
def negateRaw (p : Raw) : Int := 1 + p.convLatency
def tailRaw (p : Raw) : Int := p.bramLatency + p.multLatency + p.addLatency - 2
def totalRaw (p : Raw) : Int := p.bramLatency + postRaw p
def effectiveExp (p : Raw) : Int := if p.floatType = 2 then p.expWidth else 8
def effectiveFrac (p : Raw) : Int := if p.floatType = 2 then p.fracWidth else 24

def componentWidth (p : Raw) : Int :=
  if p.floating then effectiveExp p + effectiveFrac p else p.inputBitWidth

/-- The two munge instances check the live/selected fields and exact
integer width when drawing. These are separate from stream resolution. -/
def packingFits (p : Raw) : Prop :=
  2 * p.nInputs ≤ 1024 ∧ 2 * p.nInputs * componentWidth p ≤ 9007199254740992

instance (p : Raw) : Decidable (packingFits p) := by
  unfold packingFits
  infer_instance

def validFormat (p : Raw) : Prop :=
  p.floating = false ∨ (0 < effectiveExp p ∧ 0 < effectiveFrac p)

/-- Scalar broadcast and matching per-lane vectors are both represented.
Floating reinterpretation replaces the supplied binary point by zero. -/
def BinaryPointsResolved (p : Raw) : Prop :=
  p.floating = true ∨
    ((p.binPts.length = 1 ∨ (p.binPts.length : Int) = p.nInputs) ∧
      ∀ b ∈ p.binPts, b ≤ p.inputBitWidth)

def Resolved (p : Raw) : Prop :=
  0 < p.nInputs ∧ 0 < componentWidth p ∧ 2 ≤ p.fftSize ∧
  0 ≤ p.bramLatency ∧ 1 ≤ postRaw p ∧ 0 ≤ negateRaw p ∧
  0 ≤ tailRaw p ∧ BinaryPointsResolved p ∧ validFormat p

instance (p : Raw) : Decidable (BinaryPointsResolved p) := by
  unfold BinaryPointsResolved
  infer_instance
instance (p : Raw) : Decidable (Resolved p) := by
  unfold Resolved validFormat
  infer_instance

@[simp] theorem fixed_component_width (p : Raw) (h : p.floating = false) :
    componentWidth p = p.inputBitWidth := by simp [componentWidth, h]

@[simp] theorem fixed_valid_format (p : Raw) (h : p.floating = false) : validFormat p :=
  Or.inl h

structure Config where
  raw : Raw
  legal : Resolved raw

namespace Config
def lanes (c : Config) : Nat := c.raw.nInputs.toNat
def widthTail (c : Config) : Nat := (componentWidth c.raw).toNat - 1
def counterWidth (c : Config) : Nat := c.raw.fftSize.toNat - 1
def bram (c : Config) : Nat := c.raw.bramLatency.toNat
def post (c : Config) : Nat := (postRaw c.raw).toNat
def neg (c : Config) : Nat := (negateRaw c.raw).toNat
def tail (c : Config) : Nat := (tailRaw c.raw).toNat
def total (c : Config) : Nat := c.bram + c.post
def bp (c : Config) (i : Fin c.lanes) : Int :=
  if c.raw.floating then 0 else
  if c.raw.binPts.length = 1 then c.raw.binPts[0]! else c.raw.binPts[i.val]!

theorem lanes_pos (c : Config) : 0 < c.lanes := by
  have h := c.legal.1
  unfold lanes
  omega
theorem width_exact (c : Config) : (c.widthTail + 1 : Int) = componentWidth c.raw := by
  have h := c.legal.2.1
  unfold widthTail
  omega
theorem counterWidth_pos (c : Config) : 0 < c.counterWidth := by
  have h := c.legal.2.2.1
  unfold counterWidth
  omega
theorem post_pos (c : Config) : 0 < c.post := by
  have h := c.legal.2.2.2.2.1
  unfold post
  omega
theorem latency_balance (c : Config) : c.neg + c.tail + 1 = c.total := by
  rcases c.legal with ⟨_, _, _, hb, hp, hn, hq, _⟩
  unfold neg tail total bram post
  unfold negateRaw tailRaw postRaw at *
  omega
theorem total_exact (c : Config) : (c.total : Int) = totalRaw c.raw := by
  rcases c.legal with ⟨_, _, _, hb, hp, _, _, _⟩
  unfold total bram post totalRaw
  omega
theorem post_split (c : Config) : c.post - 1 + 1 = c.post := by
  have h := c.post_pos
  omega
theorem floating_bp (c : Config) (h : c.raw.floating = true) (i : Fin c.lanes) :
    c.bp i = 0 := by simp [bp, h]
end Config

inductive Resolution where
  | cleared
  | ready (config : Config)
  | unresolved

def resolve (p : Raw) : Resolution :=
  if p.nInputs = 0 then .cleared
  else if h : Resolved p then .ready ⟨p, h⟩ else .unresolved

theorem configuration_partition (p : Raw) :
    p.nInputs = 0 ∨ Resolved p ∨ (p.nInputs ≠ 0 ∧ ¬Resolved p) := by
  by_cases hz : p.nInputs = 0
  · exact Or.inl hz
  · by_cases hp : Resolved p
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨hz, hp⟩)

theorem zero_priority (p : Raw) (h : p.nInputs = 0) : resolve p = .cleared := by
  simp [resolve, h]

theorem resolved_nonempty (p : Raw) (h : Resolved p) :
    ∃ c, resolve p = .ready c ∧ c.raw = p := by
  have hn : p.nInputs ≠ 0 := by have := h.1; omega
  exact ⟨⟨p, h⟩, by simp [resolve, hn, h], rfl⟩

theorem unresolved_result (p : Raw) (hn : p.nInputs ≠ 0) (hp : ¬Resolved p) :
    resolve p = .unresolved := by simp [resolve, hn, hp]

/-- Parent inventory in source order after branch selection. -/
def commonNodes : List (String × String) :=
  [("ai", "built-in/Inport"), ("bi", "built-in/Inport"),
   ("sync_in", "built-in/Inport"), ("munge_in", "casper_library_flow_control/munge"),
   ("bus_expand", "casper_library_flow_control/bus_expand"),
   ("delay5", "xbsIndex_r4/Delay"), ("delay0", "xbsIndex_r4/Delay"),
   ("delay6", "xbsIndex_r4/Delay"), ("counter", "xbsIndex_r4/Counter"),
   ("slice", "xbsIndex_r4/Slice"), ("delay7", "xbsIndex_r4/Delay"),
   ("negate", "casper_library_bus/bus_negate"), ("mux0", "xbsIndex_r4/Mux"),
   ("delay2", "xbsIndex_r4/Delay"), ("delay3", "xbsIndex_r4/Delay"),
   ("delay4", "xbsIndex_r4/Delay"), ("delay8", "xbsIndex_r4/Delay"),
   ("mux1", "xbsIndex_r4/Mux"), ("bus_create", "casper_library_flow_control/bus_create"),
   ("munge_out", "casper_library_flow_control/munge"), ("ao", "built-in/Outport"),
   ("bwo", "built-in/Outport"), ("sync_out", "built-in/Outport")]
def asyncNodes : List (String × String) :=
  [("dvi", "built-in/Inport"), ("delay1", "xbsIndex_r4/Delay"),
   ("delay9", "xbsIndex_r4/Delay"), ("dvo", "built-in/Outport")]
def commonWires : List (String × String) :=
  [("sync_in/1", "delay7/1"), ("bi/1", "munge_in/1"), ("ai/1", "delay0/1"),
   ("munge_in/1", "bus_expand/1"), ("bus_expand/2", "delay6/1"),
   ("bus_expand/1", "delay5/1"), ("bus_expand/1", "negate/1"),
   ("delay5/1", "mux0/2"), ("delay0/1", "ao/1"), ("delay6/1", "mux0/3"),
   ("delay6/1", "delay3/1"), ("counter/1", "slice/1"), ("slice/1", "delay2/1"),
   ("slice/1", "mux0/1"), ("delay7/1", "counter/1"), ("delay7/1", "delay8/1"),
   ("negate/1", "delay4/1"), ("mux0/1", "bus_create/1"), ("delay2/1", "mux1/1"),
   ("delay3/1", "mux1/2"), ("delay4/1", "mux1/3"), ("delay8/1", "sync_out/1"),
   ("mux1/1", "bus_create/2"), ("bus_create/1", "munge_out/1"), ("munge_out/1", "bwo/1")]
def asyncWires : List (String × String) :=
  [("dvi/1", "delay1/1"), ("delay1/1", "counter/2"),
   ("delay1/1", "delay9/1"), ("delay9/1", "dvo/1")]

structure Drawing where
  nodes : List (String × String)
  wires : List (String × String)
  deriving DecidableEq, Repr

def drawing (p : Raw) : Drawing :=
  if p.nInputs = 0 then ⟨[], []⟩ else
    ⟨commonNodes ++ if p.async then asyncNodes else [],
     commonWires ++ if p.async then asyncWires else []⟩

theorem drawing_empty (p : Raw) (h : p.nInputs = 0) :
    drawing p = ⟨[], []⟩ := by simp [drawing, h]

theorem drawing_complete (p : Raw) (h : p.nInputs ≠ 0) :
    (drawing p).nodes = commonNodes ++ (if p.async then asyncNodes else []) ∧
    (drawing p).wires = commonWires ++ (if p.async then asyncWires else []) := by
  simp [drawing, h]

def ports (p : Raw) : List (String × Nat) × List (String × Nat) :=
  if p.nInputs = 0 then ([], []) else
    ([("ai", 1), ("bi", 2), ("sync_in", 3)] ++ (if p.async then [("dvi", 4)] else []),
     [("ao", 1), ("bwo", 2), ("sync_out", 3)] ++ (if p.async then [("dvo", 4)] else []))

def latencyParameters (p : Raw) : List (String × Int) :=
  [("delay0", totalRaw p), ("delay5", p.bramLatency), ("delay6", p.bramLatency),
   ("delay7", p.bramLatency), ("negate", negateRaw p), ("mux0", postRaw p),
   ("delay2", postRaw p - 1), ("delay3", postRaw p - 1), ("delay4", tailRaw p),
   ("delay8", postRaw p), ("mux1", 1)] ++
   (if p.async then [("delay1", p.bramLatency), ("delay9", postRaw p)] else [])

/-- Every emitted length, including both async stages and the rotated path. -/
theorem conversion_padding (p : Raw) :
    latencyParameters p =
      [("delay0", p.bramLatency + (p.multLatency + p.convLatency + p.addLatency)),
       ("delay5", p.bramLatency), ("delay6", p.bramLatency), ("delay7", p.bramLatency),
       ("negate", 1 + p.convLatency), ("mux0", p.multLatency + p.convLatency + p.addLatency),
       ("delay2", p.multLatency + p.convLatency + p.addLatency - 1),
       ("delay3", p.multLatency + p.convLatency + p.addLatency - 1),
       ("delay4", p.bramLatency + p.multLatency + p.addLatency - 2),
       ("delay8", p.multLatency + p.convLatency + p.addLatency), ("mux1", 1)] ++
        (if p.async then [("delay1", p.bramLatency),
          ("delay9", p.multLatency + p.addLatency + p.convLatency)] else []) := by
  have h : p.multLatency + p.addLatency + p.convLatency =
      p.multLatency + p.convLatency + p.addLatency := by omega
  rw [h]
  rfl

theorem conversion_increases_delivery (p : Raw) (d : Int) :
    let q := { p with convLatency := p.convLatency + d }
    totalRaw q = totalRaw p + d ∧ postRaw q = postRaw p + d ∧
    negateRaw q = negateRaw p + d ∧ tailRaw q = tailRaw p := by
  dsimp [totalRaw, postRaw, negateRaw, tailRaw]
  exact ⟨by omega, by omega, by omega, rfl⟩

theorem floating_component_width (p : Raw) (hf : p.floating = true) :
    componentWidth p = if p.floatType = 2 then p.expWidth + p.fracWidth else 32 := by
  by_cases h : p.floatType = 2 <;> simp [componentWidth, effectiveExp, effectiveFrac, hf, h]

theorem packing_limits (c : Config) (fits : packingFits c.raw) :
    2 * (c.lanes : Int) ≤ 1024 ∧ 2 * (c.lanes : Int) * (c.widthTail + 1 : Int) ≤ 9007199254740992 := by
  have hn : (c.lanes : Int) = c.raw.nInputs := Int.toNat_of_nonneg (Int.le_of_lt c.legal.1)
  rw [hn, c.width_exact]
  exact fits

theorem format_positive (c : Config) (hf : c.raw.floating = true) :
    0 < effectiveExp c.raw ∧ 0 < effectiveFrac c.raw := by
  have h := c.legal.2.2.2.2.2.2.2.2
  simpa [validFormat, hf] using h

theorem defaults_exact :
    maskDefaults = ⟨0, 5, 18, [17], 1, 2, 2, 2, false, false, 1, 8, 24⟩ ∧
    initializerDefaults = ⟨1, 5, 18, [17], 1, 2, 2, 2, false, false, 1, 8, 24⟩ := by decide

theorem defaults_distinct : maskDefaults.nInputs = 0 ∧ initializerDefaults.nInputs = 1 := by decide

def witnessRaw (n w f : Nat) (async floating : Bool) : Raw :=
  { nInputs := (n + 1 : Nat), inputBitWidth := (w + 1 : Nat),
    fftSize := (f + 2 : Nat), binPts := [0], async := async, floating := floating }

theorem productive_configuration (n w f : Nat) (async floating : Bool)
    (fits : packingFits (witnessRaw n w f async floating)) :
    Resolved (witnessRaw n w f async floating) ∧ packingFits (witnessRaw n w f async floating) := by
  refine ⟨?_, fits⟩
  simp only [Resolved]
  cases floating <;>
    simp [ validFormat, componentWidth, effectiveExp, effectiveFrac,
          witnessRaw, postRaw, negateRaw, tailRaw, BinaryPointsResolved] <;> omega

theorem negative_latency_parameter_supported :
    Resolved { initializerDefaults with inputBitWidth := 1, binPts := [(-3)], bramLatency := 0, multLatency := 2, addLatency := 0, convLatency := (-1) } := by decide

theorem zero_bypasses_bad_parameters :
    resolve {maskDefaults with fftSize := -5, inputBitWidth := -4, bramLatency := -7} =
      .cleared := by rfl

/- Resolved functional parameters. Positions, annotation text and autorouting
are checked at source level only. Each nested scope has local port names. -/
inductive Setting where
  | text (value : String)
  | scalar (value : Int)
  | vector (values : List Int)
  deriving DecidableEq

abbrev Parameters := List (String × Setting)
abbrev Bindings := List (String × Parameters)
abbrev Links := List (String × String)

inductive Network where
  | scope (body : Drawing) (bindings : Bindings) (children : List (String × Network))

def indices (n : Nat) : List Nat := (List.range n).map (fun i => i + 1)
def label (stem : String) (i : Nat) : String := stem ++ toString i
def endpoint (stem : String) (i : Nat) : String := label stem i ++ "/1"

def reinterpretParams (kind : String) (point : Int) : Parameters :=
  [("force_arith_type", .text "on"), ("arith_type", .text kind),
   ("force_bin_pt", .text "on"), ("bin_pt", .scalar point)]

def createNodes (n : Nat) : Links :=
  [("bus_out", "built-in/outport")] ++
  (if n > 1 then [("concatenate", "xbsIndex_r4/Concat")] else []) ++
  (indices n).flatMap (fun i =>
    [(label "in" i, "built-in/inport"), (label "reinterpret" i, "xbsIndex_r4/Reinterpret")])

def createWires (n : Nat) : Links :=
  (if n > 1 then [("concatenate/1", "bus_out/1")] else []) ++
  (indices n).flatMap (fun i =>
    [(endpoint "in" i, endpoint "reinterpret" i),
     (endpoint "reinterpret" i, if n > 1 then label "concatenate/" i else "bus_out/1")])

def createParams (n : Nat) : Bindings :=
  (if n > 1 then [("concatenate", [("num_inputs", .scalar n)])] else []) ++
  (indices n).map (fun i => (label "reinterpret" i, reinterpretParams "Unsigned" 0))

def createNet (n : Nat) : Network :=
  .scope ⟨createNodes n, createWires n⟩ (createParams n) []

def outputName (n j : Nat) : String :=
  (if j = n then "msb_" else "") ++ (if j = 1 then "lsb_" else "") ++ label "out" j

/-- All expand calls in this family use equal physical widths. The negate
split is signed with lane-specific points. The other splits are unsigned. -/
def expandNodes (n : Nat) : Links :=
  [("bus_in", "built-in/inport")] ++ (indices n).flatMap (fun i =>
    let j := n + 1 - i
    [(label "slice" j, "xbsIndex_r4/Slice"), (label "reinterpret" j, "xbsIndex_r4/Reinterpret"),
     (outputName n j, "built-in/outport")])

def expandWires (n : Nat) : Links :=
  (indices n).flatMap (fun i =>
    let j := n + 1 - i
    [("bus_in/1", endpoint "slice" j), (endpoint "slice" j, endpoint "reinterpret" j),
     (endpoint "reinterpret" j, outputName n j ++ "/1")])

def expandParams (n : Nat) (w : Int) (points : List Int) (signed : Bool) : Bindings :=
  (indices n).flatMap (fun i =>
    let j := n + 1 - i
    [(label "slice" j, [("boolean_output", .text "off"), ("nbits", .scalar w),
                         ("bit1", .scalar (-((i - 1 : Nat) : Int) * w))]),
     (label "reinterpret" j, reinterpretParams (if signed then "Signed  (2's comp)" else "Unsigned")
       (points[i-1]?.getD 0)),
     (outputName n j, [("Port", .scalar i)])])

def expandNet (n : Nat) (w : Int) (points : List Int) (signed : Bool) : Network :=
  .scope ⟨expandNodes n, expandWires n⟩ (expandParams n w points signed) []

def fieldOrder (n : Nat) (outgoing : Bool) : List Nat :=
  if outgoing then (List.range n).flatMap (fun i => [i, n+i])
  else (List.range n).map (fun i => 2*i) ++ (List.range n).map (fun i => 2*i+1)

def mungeArgs (n : Nat) (w : Int) (outgoing : Bool) : Parameters :=
  [("divisions", .scalar (2*n)), ("div_size", .vector (List.replicate (2*n) w)),
   ("order", .vector ((fieldOrder n outgoing).map Int.ofNat))]

def mungeNodes : Links :=
  [("din", "built-in/inport"), ("reinterpret_out", "xbsIndex_r4/Reinterpret"),
   ("dout", "built-in/outport"), ("reinterpret", "xbsIndex_r4/Reinterpret"),
   ("split", "casper_library_flow_control/bus_expand"), ("join", "casper_library_flow_control/bus_create")]

def mungeWires (n : Nat) (outgoing : Bool) : Links :=
  [("reinterpret_out/1", "dout/1"), ("din/1", "reinterpret/1"),
   ("reinterpret/1", "split/1"), ("join/1", "reinterpret_out/1")] ++
  ((fieldOrder n outgoing).zip (indices (2*n))).map
    (fun ij => (label "split/" (ij.1+1), label "join/" ij.2))

def mungeParams (m : Nat) (w : Int) : Bindings :=
  [("din", [("Port", .scalar 1)]), ("reinterpret_out", reinterpretParams "Unsigned" 0),
   ("dout", [("Port", .scalar 1)]), ("reinterpret", reinterpretParams "Unsigned" 0),
   ("split", [("mode", .text "divisions of arbitrary size"), ("outputNum", .scalar m),
     ("outputWidth", .vector (List.replicate m w)), ("outputBinaryPt", .vector (List.replicate m 0)),
     ("outputArithmeticType", .vector (List.replicate m 0)), ("outputToWorkspace", .text "off")]),
   ("join", [("inputNum", .scalar m)])]

def mungeNet (n : Nat) (w : Int) (outgoing : Bool) : Network :=
  .scope ⟨mungeNodes, mungeWires n outgoing⟩ (mungeParams (2*n) w)
    [("split", expandNet (2*n) w (List.replicate (2*n) 0) false), ("join", createNet (2*n))]

def lanePoints (p : Raw) : List Int :=
  if p.floating then List.replicate p.nInputs.toNat 0
  else if p.binPts.length = 1 then List.replicate p.nInputs.toNat p.binPts[0]!
  else p.binPts

def negateArgs (p : Raw) : Parameters :=
  [("n_bits_in", .vector (List.replicate p.nInputs.toNat (componentWidth p))),
   ("n_vectors", .scalar p.nInputs), ("bin_pt_in", .vector p.binPts),
   ("floating_point", .text (if p.floating then "on" else "off")),
   ("float_type", .text (if p.floating && p.floatType == 2 then "custom" else "single")),
   ("exp_width", .scalar (if p.floating then effectiveExp p else 8)),
   ("frac_width", .scalar (if p.floating then effectiveFrac p else 24)),
   ("cmplx", .text "off"), ("misc", .text "off"), ("overflow", .scalar 1),
   ("csp_latency", .scalar (negateRaw p))]

def negateNodes (n : Nat) (floating : Bool) : Links :=
  [("din", "built-in/inport"), ("debus", "casper_library_flow_control/bus_expand")] ++
  (indices n).flatMap (fun i =>
    (if floating then [(label "reintp_in" i, "xbsIndex_r4/Reinterpret")] else []) ++
    [(label "neg" i, "xbsIndex_r4/Negate")]) ++
  [("bussify", "casper_library_flow_control/bus_create")] ++
  (if floating then (indices n).map (fun i => (label "reintp_out" i, "xbsIndex_r4/Reinterpret")) else []) ++
  [("dout", "built-in/outport")]

def negateWires (n : Nat) (floating : Bool) : Links :=
  [("din/1", "debus/1")] ++
  (indices n).flatMap (fun i =>
    if floating then [(label "debus/" i, endpoint "reintp_in" i), (endpoint "reintp_in" i, endpoint "neg" i)]
    else [(label "debus/" i, endpoint "neg" i)]) ++
  (indices n).flatMap (fun i =>
    if floating then [(endpoint "neg" i, endpoint "reintp_out" i), (endpoint "reintp_out" i, label "bussify/" i)]
    else [(endpoint "neg" i, label "bussify/" i)]) ++
  [("bussify/1", "dout/1")]

def negateParams (p : Raw) : Bindings :=
  let n := p.nInputs.toNat
  [("din", [("Port", .scalar 1)]),
   ("debus", [("mode", .text "divisions of arbitrary size"),
     ("outputWidth", .vector (List.replicate n (componentWidth p))),
     ("outputBinaryPt", .vector (lanePoints p)), ("outputArithmeticType", .vector (List.replicate n 1)),
     ("show_format", .text "on"), ("outputToWorkspace", .text "off"), ("variablePrefix", .text ""),
     ("outputToModelAsWell", .text "on")])] ++
  (indices n).flatMap (fun i =>
    (if p.floating then [(label "reintp_in" i, reinterpretParams "Floating-point" (effectiveFrac p))] else []) ++
    [(label "neg" i, [("precision", .text (if p.floating then "Full" else "User Defined")),
      ("n_bits", .scalar (componentWidth p)), ("bin_pt", .scalar ((lanePoints p)[i-1]?.getD 0)),
      ("arith_type", .text "Signed"), ("overflow", .text "Saturate"),
      ("quantization", .text "Truncate"), ("latency", .scalar (negateRaw p))])]) ++
  [("bussify", [("inputNum", .scalar p.nInputs)])] ++
  (if p.floating then (indices n).map (fun i => (label "reintp_out" i, reinterpretParams "Unsigned" 0)) else []) ++
  [("dout", [("Port", .scalar 1)])]

def negateNet (p : Raw) : Network :=
  let n := p.nInputs.toNat
  .scope ⟨negateNodes n p.floating, negateWires n p.floating⟩ (negateParams p)
    [("debus", expandNet n (componentWidth p) (lanePoints p) true), ("bussify", createNet n)]

def delayParams (length : Int) : Parameters :=
  [("latency", .scalar length), ("reg_retiming", .text "on")]

def parentParams (p : Raw) : Bindings :=
  let n := p.nInputs.toNat
  let w := componentWidth p
  [("ai", [("Port", .scalar 1)]), ("bi", [("Port", .scalar 2)]), ("sync_in", [("Port", .scalar 3)]),
   ("munge_in", mungeArgs n w false),
   ("bus_expand", [("mode", .text "divisions of equal size"), ("outputNum", .scalar 2),
      ("outputWidth", .scalar (w*p.nInputs)), ("outputBinaryPt", .scalar 0), ("outputArithmeticType", .scalar 0)]),
   ("delay5", delayParams p.bramLatency), ("delay0", delayParams (totalRaw p)),
   ("delay6", delayParams p.bramLatency),
   ("counter", [("n_bits", .scalar (p.fftSize - 1)), ("rst", .text "on"),
      ("en", .text (if p.async then "on" else "off")), ("use_behavioral_HDL", .text "on")]),
   ("slice", []), ("delay7", delayParams p.bramLatency), ("negate", negateArgs p),
   ("mux0", [("latency", .scalar (postRaw p))]), ("delay2", delayParams (postRaw p - 1)),
   ("delay3", delayParams (postRaw p - 1)), ("delay4", delayParams (tailRaw p)),
   ("delay8", delayParams (postRaw p)), ("mux1", [("latency", .scalar 1)]),
   ("bus_create", [("inputNum", .scalar 2)]), ("munge_out", mungeArgs n w true),
   ("ao", [("Port", .scalar 1)]), ("bwo", [("Port", .scalar 2)]), ("sync_out", [("Port", .scalar 3)])] ++
   (if p.async then [("dvi", [("Port", .scalar 4)]), ("delay1", delayParams p.bramLatency),
      ("delay9", delayParams (postRaw p)), ("dvo", [("Port", .scalar 4)])] else [])

def generatedChildren (p : Raw) : List (String × Network) :=
  let n := p.nInputs.toNat
  let w := componentWidth p
  [("munge_in", mungeNet n w false), ("bus_expand", expandNet 2 (w*p.nInputs) [0,0] false),
   ("negate", negateNet p), ("bus_create", createNet 2), ("munge_out", mungeNet n w true)]

def generatedNetwork (p : Raw) : Network :=
  if p.nInputs = 0 then .scope ⟨[], []⟩ [] []
  else .scope (drawing p) (parentParams p) (generatedChildren p)

/- Literal topology and parameter equations for every scope and every index. -/

theorem effectiveExp_exact (p : Raw) :
    effectiveExp p = (if p.floatType = 2 then p.expWidth else 8 : Int) := by rfl

theorem effectiveFrac_exact (p : Raw) :
    effectiveFrac p = (if p.floatType = 2 then p.fracWidth else 24 : Int) := by rfl

theorem componentWidth_exact (p : Raw) :
    componentWidth p = (
  if p.floating then effectiveExp p + effectiveFrac p else p.inputBitWidth : Int) := by rfl

theorem packingFits_exact (p : Raw) :
    packingFits p = (
  2 * p.nInputs ≤ 1024 ∧ 2 * p.nInputs * componentWidth p ≤ 9007199254740992 : Prop) := by rfl

theorem validFormat_exact (p : Raw) :
    validFormat p = (
  p.floating = false ∨ (0 < effectiveExp p ∧ 0 < effectiveFrac p) : Prop) := by rfl

theorem BinaryPointsResolved_exact (p : Raw) :
    BinaryPointsResolved p = (
  p.floating = true ∨
    ((p.binPts.length = 1 ∨ (p.binPts.length : Int) = p.nInputs) ∧
      ∀ b ∈ p.binPts, b ≤ p.inputBitWidth) : Prop) := by rfl

theorem Resolved_exact (p : Raw) :
    Resolved p = (
  0 < p.nInputs ∧ 0 < componentWidth p ∧ 2 ≤ p.fftSize ∧
  0 ≤ p.bramLatency ∧ 1 ≤ postRaw p ∧ 0 ≤ negateRaw p ∧
  0 ≤ tailRaw p ∧ BinaryPointsResolved p ∧ validFormat p : Prop) := by rfl

theorem Config.lanes_formula (c : Config) :
    Config.lanes c = (c.raw.nInputs.toNat : Nat) := by rfl

theorem Config.widthTail_formula (c : Config) :
    Config.widthTail c = ((componentWidth c.raw).toNat - 1 : Nat) := by rfl

theorem Config.counterWidth_formula (c : Config) :
    Config.counterWidth c = (c.raw.fftSize.toNat - 1 : Nat) := by rfl

theorem Config.bram_formula (c : Config) :
    Config.bram c = (c.raw.bramLatency.toNat : Nat) := by rfl

theorem Config.post_formula (c : Config) :
    Config.post c = ((postRaw c.raw).toNat : Nat) := by rfl

theorem Config.neg_formula (c : Config) :
    Config.neg c = ((negateRaw c.raw).toNat : Nat) := by rfl

theorem Config.tail_formula (c : Config) :
    Config.tail c = ((tailRaw c.raw).toNat : Nat) := by rfl

theorem Config.total_formula (c : Config) :
    Config.total c = (c.bram + c.post : Nat) := by rfl

theorem Config.bp_formula (c : Config) (i : Fin c.lanes) :
    Config.bp c i = (
  if c.raw.floating then 0 else
  if c.raw.binPts.length = 1 then c.raw.binPts[0]! else c.raw.binPts[i.val]! : Int) := by rfl

theorem resolve_exact (p : Raw) :
    resolve p = (
  if p.nInputs = 0 then .cleared
  else if h : Resolved p then .ready ⟨p, h⟩ else .unresolved : Resolution) := by rfl

theorem commonNodes_exact :
    commonNodes = (
  [("ai", "built-in/Inport"), ("bi", "built-in/Inport"),
   ("sync_in", "built-in/Inport"), ("munge_in", "casper_library_flow_control/munge"),
   ("bus_expand", "casper_library_flow_control/bus_expand"),
   ("delay5", "xbsIndex_r4/Delay"), ("delay0", "xbsIndex_r4/Delay"),
   ("delay6", "xbsIndex_r4/Delay"), ("counter", "xbsIndex_r4/Counter"),
   ("slice", "xbsIndex_r4/Slice"), ("delay7", "xbsIndex_r4/Delay"),
   ("negate", "casper_library_bus/bus_negate"), ("mux0", "xbsIndex_r4/Mux"),
   ("delay2", "xbsIndex_r4/Delay"), ("delay3", "xbsIndex_r4/Delay"),
   ("delay4", "xbsIndex_r4/Delay"), ("delay8", "xbsIndex_r4/Delay"),
   ("mux1", "xbsIndex_r4/Mux"), ("bus_create", "casper_library_flow_control/bus_create"),
   ("munge_out", "casper_library_flow_control/munge"), ("ao", "built-in/Outport"),
   ("bwo", "built-in/Outport"), ("sync_out", "built-in/Outport")] : List (String × String)) := by rfl

theorem asyncNodes_exact :
    asyncNodes = (
  [("dvi", "built-in/Inport"), ("delay1", "xbsIndex_r4/Delay"),
   ("delay9", "xbsIndex_r4/Delay"), ("dvo", "built-in/Outport")] : List (String × String)) := by rfl

theorem commonWires_exact :
    commonWires = (
  [("sync_in/1", "delay7/1"), ("bi/1", "munge_in/1"), ("ai/1", "delay0/1"),
   ("munge_in/1", "bus_expand/1"), ("bus_expand/2", "delay6/1"),
   ("bus_expand/1", "delay5/1"), ("bus_expand/1", "negate/1"),
   ("delay5/1", "mux0/2"), ("delay0/1", "ao/1"), ("delay6/1", "mux0/3"),
   ("delay6/1", "delay3/1"), ("counter/1", "slice/1"), ("slice/1", "delay2/1"),
   ("slice/1", "mux0/1"), ("delay7/1", "counter/1"), ("delay7/1", "delay8/1"),
   ("negate/1", "delay4/1"), ("mux0/1", "bus_create/1"), ("delay2/1", "mux1/1"),
   ("delay3/1", "mux1/2"), ("delay4/1", "mux1/3"), ("delay8/1", "sync_out/1"),
   ("mux1/1", "bus_create/2"), ("bus_create/1", "munge_out/1"), ("munge_out/1", "bwo/1")] : List (String × String)) := by rfl

theorem asyncWires_exact :
    asyncWires = (
  [("dvi/1", "delay1/1"), ("delay1/1", "counter/2"),
   ("delay1/1", "delay9/1"), ("delay9/1", "dvo/1")] : List (String × String)) := by rfl

theorem ports_exact (p : Raw) :
    ports p = (
  if p.nInputs = 0 then ([], []) else
    ([("ai", 1), ("bi", 2), ("sync_in", 3)] ++ (if p.async then [("dvi", 4)] else []),
     [("ao", 1), ("bwo", 2), ("sync_out", 3)] ++ (if p.async then [("dvo", 4)] else [])) : List (String × Nat) × List (String × Nat)) := by rfl

theorem indices_exact (n : Nat) :
    indices n = ((List.range n).map (fun i => i + 1) : List Nat) := by rfl

theorem label_exact (stem : String) (i : Nat) :
    label stem i = (stem ++ toString i : String) := by rfl

theorem endpoint_exact (stem : String) (i : Nat) :
    endpoint stem i = (label stem i ++ "/1" : String) := by rfl

theorem reinterpretParams_exact (kind : String) (point : Int) :
    reinterpretParams kind point = (
  [("force_arith_type", .text "on"), ("arith_type", .text kind),
   ("force_bin_pt", .text "on"), ("bin_pt", .scalar point)] : Parameters) := by rfl

theorem createNodes_exact (n : Nat) :
    createNodes n = (
  [("bus_out", "built-in/outport")] ++
  (if n > 1 then [("concatenate", "xbsIndex_r4/Concat")] else []) ++
  (indices n).flatMap (fun i =>
    [(label "in" i, "built-in/inport"), (label "reinterpret" i, "xbsIndex_r4/Reinterpret")]) : Links) := by rfl

theorem createWires_exact (n : Nat) :
    createWires n = (
  (if n > 1 then [("concatenate/1", "bus_out/1")] else []) ++
  (indices n).flatMap (fun i =>
    [(endpoint "in" i, endpoint "reinterpret" i),
     (endpoint "reinterpret" i, if n > 1 then label "concatenate/" i else "bus_out/1")]) : Links) := by rfl

theorem createParams_exact (n : Nat) :
    createParams n = (
  (if n > 1 then [("concatenate", [("num_inputs", .scalar n)])] else []) ++
  (indices n).map (fun i => (label "reinterpret" i, reinterpretParams "Unsigned" 0)) : Bindings) := by rfl

theorem createNet_exact (n : Nat) :
    createNet n = (
  .scope ⟨createNodes n, createWires n⟩ (createParams n) [] : Network) := by rfl

theorem outputName_exact (n j : Nat) :
    outputName n j = (
  (if j = n then "msb_" else "") ++ (if j = 1 then "lsb_" else "") ++ label "out" j : String) := by rfl

theorem expandNodes_exact (n : Nat) :
    expandNodes n = (
  [("bus_in", "built-in/inport")] ++ (indices n).flatMap (fun i =>
    let j := n + 1 - i
    [(label "slice" j, "xbsIndex_r4/Slice"), (label "reinterpret" j, "xbsIndex_r4/Reinterpret"),
     (outputName n j, "built-in/outport")]) : Links) := by rfl

theorem expandWires_exact (n : Nat) :
    expandWires n = (
  (indices n).flatMap (fun i =>
    let j := n + 1 - i
    [("bus_in/1", endpoint "slice" j), (endpoint "slice" j, endpoint "reinterpret" j),
     (endpoint "reinterpret" j, outputName n j ++ "/1")]) : Links) := by rfl

theorem expandParams_exact (n : Nat) (w : Int) (points : List Int) (signed : Bool) :
    expandParams n w points signed = (
  (indices n).flatMap (fun i =>
    let j := n + 1 - i
    [(label "slice" j, [("boolean_output", .text "off"), ("nbits", .scalar w),
                         ("bit1", .scalar (-((i - 1 : Nat) : Int) * w))]),
     (label "reinterpret" j, reinterpretParams (if signed then "Signed  (2's comp)" else "Unsigned")
       (points[i-1]?.getD 0)),
     (outputName n j, [("Port", .scalar i)])]) : Bindings) := by rfl

theorem expandNet_exact (n : Nat) (w : Int) (points : List Int) (signed : Bool) :
    expandNet n w points signed = (
  .scope ⟨expandNodes n, expandWires n⟩ (expandParams n w points signed) [] : Network) := by rfl

theorem fieldOrder_exact (n : Nat) (outgoing : Bool) :
    fieldOrder n outgoing = (
  if outgoing then (List.range n).flatMap (fun i => [i, n+i])
  else (List.range n).map (fun i => 2*i) ++ (List.range n).map (fun i => 2*i+1) : List Nat) := by rfl

theorem mungeArgs_exact (n : Nat) (w : Int) (outgoing : Bool) :
    mungeArgs n w outgoing = (
  [("divisions", .scalar (2*n)), ("div_size", .vector (List.replicate (2*n) w)),
   ("order", .vector ((fieldOrder n outgoing).map Int.ofNat))] : Parameters) := by rfl

theorem mungeNodes_exact :
    mungeNodes = (
  [("din", "built-in/inport"), ("reinterpret_out", "xbsIndex_r4/Reinterpret"),
   ("dout", "built-in/outport"), ("reinterpret", "xbsIndex_r4/Reinterpret"),
   ("split", "casper_library_flow_control/bus_expand"), ("join", "casper_library_flow_control/bus_create")] : Links) := by rfl

theorem mungeWires_exact (n : Nat) (outgoing : Bool) :
    mungeWires n outgoing = (
  [("reinterpret_out/1", "dout/1"), ("din/1", "reinterpret/1"),
   ("reinterpret/1", "split/1"), ("join/1", "reinterpret_out/1")] ++
  ((fieldOrder n outgoing).zip (indices (2*n))).map
    (fun ij => (label "split/" (ij.1+1), label "join/" ij.2)) : Links) := by rfl

theorem mungeParams_exact (m : Nat) (w : Int) :
    mungeParams m w = (
  [("din", [("Port", .scalar 1)]), ("reinterpret_out", reinterpretParams "Unsigned" 0),
   ("dout", [("Port", .scalar 1)]), ("reinterpret", reinterpretParams "Unsigned" 0),
   ("split", [("mode", .text "divisions of arbitrary size"), ("outputNum", .scalar m),
     ("outputWidth", .vector (List.replicate m w)), ("outputBinaryPt", .vector (List.replicate m 0)),
     ("outputArithmeticType", .vector (List.replicate m 0)), ("outputToWorkspace", .text "off")]),
   ("join", [("inputNum", .scalar m)])] : Bindings) := by rfl

theorem mungeNet_exact (n : Nat) (w : Int) (outgoing : Bool) :
    mungeNet n w outgoing = (
  .scope ⟨mungeNodes, mungeWires n outgoing⟩ (mungeParams (2*n) w)
    [("split", expandNet (2*n) w (List.replicate (2*n) 0) false), ("join", createNet (2*n))] : Network) := by rfl

theorem lanePoints_exact (p : Raw) :
    lanePoints p = (
  if p.floating then List.replicate p.nInputs.toNat 0
  else if p.binPts.length = 1 then List.replicate p.nInputs.toNat p.binPts[0]!
  else p.binPts : List Int) := by rfl

theorem negateArgs_exact (p : Raw) :
    negateArgs p = (
  [("n_bits_in", .vector (List.replicate p.nInputs.toNat (componentWidth p))),
   ("n_vectors", .scalar p.nInputs), ("bin_pt_in", .vector p.binPts),
   ("floating_point", .text (if p.floating then "on" else "off")),
   ("float_type", .text (if p.floating && p.floatType == 2 then "custom" else "single")),
   ("exp_width", .scalar (if p.floating then effectiveExp p else 8)),
   ("frac_width", .scalar (if p.floating then effectiveFrac p else 24)),
   ("cmplx", .text "off"), ("misc", .text "off"), ("overflow", .scalar 1),
   ("csp_latency", .scalar (negateRaw p))] : Parameters) := by rfl

theorem negateNodes_exact (n : Nat) (floating : Bool) :
    negateNodes n floating = (
  [("din", "built-in/inport"), ("debus", "casper_library_flow_control/bus_expand")] ++
  (indices n).flatMap (fun i =>
    (if floating then [(label "reintp_in" i, "xbsIndex_r4/Reinterpret")] else []) ++
    [(label "neg" i, "xbsIndex_r4/Negate")]) ++
  [("bussify", "casper_library_flow_control/bus_create")] ++
  (if floating then (indices n).map (fun i => (label "reintp_out" i, "xbsIndex_r4/Reinterpret")) else []) ++
  [("dout", "built-in/outport")] : Links) := by rfl

theorem negateWires_exact (n : Nat) (floating : Bool) :
    negateWires n floating = (
  [("din/1", "debus/1")] ++
  (indices n).flatMap (fun i =>
    if floating then [(label "debus/" i, endpoint "reintp_in" i), (endpoint "reintp_in" i, endpoint "neg" i)]
    else [(label "debus/" i, endpoint "neg" i)]) ++
  (indices n).flatMap (fun i =>
    if floating then [(endpoint "neg" i, endpoint "reintp_out" i), (endpoint "reintp_out" i, label "bussify/" i)]
    else [(endpoint "neg" i, label "bussify/" i)]) ++
  [("bussify/1", "dout/1")] : Links) := by rfl

theorem negateParams_exact (p : Raw) :
    negateParams p = (
  let n := p.nInputs.toNat
  [("din", [("Port", .scalar 1)]),
   ("debus", [("mode", .text "divisions of arbitrary size"),
     ("outputWidth", .vector (List.replicate n (componentWidth p))),
     ("outputBinaryPt", .vector (lanePoints p)), ("outputArithmeticType", .vector (List.replicate n 1)),
     ("show_format", .text "on"), ("outputToWorkspace", .text "off"), ("variablePrefix", .text ""),
     ("outputToModelAsWell", .text "on")])] ++
  (indices n).flatMap (fun i =>
    (if p.floating then [(label "reintp_in" i, reinterpretParams "Floating-point" (effectiveFrac p))] else []) ++
    [(label "neg" i, [("precision", .text (if p.floating then "Full" else "User Defined")),
      ("n_bits", .scalar (componentWidth p)), ("bin_pt", .scalar ((lanePoints p)[i-1]?.getD 0)),
      ("arith_type", .text "Signed"), ("overflow", .text "Saturate"),
      ("quantization", .text "Truncate"), ("latency", .scalar (negateRaw p))])]) ++
  [("bussify", [("inputNum", .scalar p.nInputs)])] ++
  (if p.floating then (indices n).map (fun i => (label "reintp_out" i, reinterpretParams "Unsigned" 0)) else []) ++
  [("dout", [("Port", .scalar 1)])] : Bindings) := by rfl

theorem negateNet_exact (p : Raw) :
    negateNet p = (
  let n := p.nInputs.toNat
  .scope ⟨negateNodes n p.floating, negateWires n p.floating⟩ (negateParams p)
    [("debus", expandNet n (componentWidth p) (lanePoints p) true), ("bussify", createNet n)] : Network) := by rfl

theorem delayParams_exact (length : Int) :
    delayParams length = (
  [("latency", .scalar length), ("reg_retiming", .text "on")] : Parameters) := by rfl

theorem parentParams_exact (p : Raw) :
    parentParams p = (
  let n := p.nInputs.toNat
  let w := componentWidth p
  [("ai", [("Port", .scalar 1)]), ("bi", [("Port", .scalar 2)]), ("sync_in", [("Port", .scalar 3)]),
   ("munge_in", mungeArgs n w false),
   ("bus_expand", [("mode", .text "divisions of equal size"), ("outputNum", .scalar 2),
      ("outputWidth", .scalar (w*p.nInputs)), ("outputBinaryPt", .scalar 0), ("outputArithmeticType", .scalar 0)]),
   ("delay5", delayParams p.bramLatency), ("delay0", delayParams (totalRaw p)),
   ("delay6", delayParams p.bramLatency),
   ("counter", [("n_bits", .scalar (p.fftSize - 1)), ("rst", .text "on"),
      ("en", .text (if p.async then "on" else "off")), ("use_behavioral_HDL", .text "on")]),
   ("slice", []), ("delay7", delayParams p.bramLatency), ("negate", negateArgs p),
   ("mux0", [("latency", .scalar (postRaw p))]), ("delay2", delayParams (postRaw p - 1)),
   ("delay3", delayParams (postRaw p - 1)), ("delay4", delayParams (tailRaw p)),
   ("delay8", delayParams (postRaw p)), ("mux1", [("latency", .scalar 1)]),
   ("bus_create", [("inputNum", .scalar 2)]), ("munge_out", mungeArgs n w true),
   ("ao", [("Port", .scalar 1)]), ("bwo", [("Port", .scalar 2)]), ("sync_out", [("Port", .scalar 3)])] ++
   (if p.async then [("dvi", [("Port", .scalar 4)]), ("delay1", delayParams p.bramLatency),
      ("delay9", delayParams (postRaw p)), ("dvo", [("Port", .scalar 4)])] else []) : Bindings) := by rfl

theorem generatedChildren_exact (p : Raw) :
    generatedChildren p = (
  let n := p.nInputs.toNat
  let w := componentWidth p
  [("munge_in", mungeNet n w false), ("bus_expand", expandNet 2 (w*p.nInputs) [0,0] false),
   ("negate", negateNet p), ("bus_create", createNet 2), ("munge_out", mungeNet n w true)] : List (String × Network)) := by rfl

theorem generatedNetwork_exact (p : Raw) :
    generatedNetwork p = (
  if p.nInputs = 0 then .scope ⟨[], []⟩ [] []
  else .scope (drawing p) (parentParams p) (generatedChildren p) : Network) := by rfl

end Casper.TwiddleStage2
