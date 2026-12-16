/- Fixed m2025a twiddle_coeff_1. Signed evaluated fields, ordered cache keys,
   generated network, and clocked fixed-point semantics. -/
import Std

namespace Casper.Blocks.TwiddleCoeffOne.Source

/-- Signed resolved integer source fields.  No negative value is clipped. -/
structure Config where
  nInputs : Int := 0
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 2
  async : String := "off"
  deriving DecidableEq, Repr

def maskDefaults : Config := {}
def initializerFallback : Config := { nInputs := 2 }
def latency (p : Config) : Int := 1 + p.multLatency + p.addLatency + p.convLatency

/-- Literal child call; latency_s denotes the parent's unevaluated expression. -/
def negateArguments : List (String × String) :=
  [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"),
   ("bin_pt_in", "bin_pt_in"), ("cmplx", "off"), ("misc", "off"),
   ("overflow", "1"), ("floating_point", "off"), ("csp_latency", "latency_s")]

/-- Generated library-mask defaults, not standalone initializer fallbacks. -/
def childMaskDefaults : List (String × String) :=
  [("n_bits_in", "0"), ("bin_pt_in", "8"), ("cmplx", "off"),
   ("misc", "off"), ("floating_point", "on"), ("float_type", "single"),
   ("exp_width", "8"), ("frac_width", "24"), ("n_vectors", "1"),
   ("overflow", "1"), ("csp_latency", "2")]

def lookup (key : String) : List (String × String) → Option String
  | [] => none
  | (k, v) :: rest => if key = k then some v else lookup key rest

def resolvedChildValue (key : String) : Option String :=
  (lookup key negateArguments).orElse (fun _ => lookup key childMaskDefaults)

/-- A strict check against declared mask keys; no vendor API is axiomatized. -/
def firstUnknown (declared : List String) : List (String × String) → Option String
  | [] => none
  | (key, _) :: rest =>
      if key ∈ declared then firstUnknown declared rest else some key

def declaredMaskResolution (p : Config) : Except String Unit :=
  if p.nInputs = 0 then .ok ()
  else match firstUnknown (childMaskDefaults.map Prod.fst) negateArguments with
    | none => .ok ()
    | some key => .error key

/-- This checks the interface only. Geometry is checked separately. -/
def ResolutionContract (_p : Config) (result : Except String Unit) : Prop :=
  result = .ok ()

theorem declared_child_bindings :
    firstUnknown (childMaskDefaults.map Prod.fst) negateArguments = none ∧
    negateArguments = [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"),
      ("bin_pt_in", "bin_pt_in"), ("cmplx", "off"), ("misc", "off"),
      ("overflow", "1"), ("floating_point", "off"), ("csp_latency", "latency_s")] ∧
    lookup "latency" negateArguments = none ∧
    resolvedChildValue "csp_latency" = some "latency_s" := by decide

theorem fixed_negation_overrides :
    lookup "floating_point" childMaskDefaults = some "on" ∧
    resolvedChildValue "floating_point" = some "off" ∧
    resolvedChildValue "overflow" = some "1" ∧
    resolvedChildValue "bin_pt_in" = some "bin_pt_in" ∧
    resolvedChildValue "cmplx" = some "off" ∧ resolvedChildValue "misc" = some "off" := by
  decide

theorem zero_guard_precedes_child (p : Config) (h : p.nInputs = 0) :
    declaredMaskResolution p = .ok () := by simp [declaredMaskResolution, h]

theorem nonzero_declared_mask_success (p : Config) (h : p.nInputs ≠ 0) :
    declaredMaskResolution p = .ok () := by
  simp [declaredMaskResolution, h, declared_child_bindings.1]

theorem declared_resolution_contract (p : Config) :
    ResolutionContract p (declaredMaskResolution p) := by
  by_cases h : p.nInputs = 0
  · exact zero_guard_precedes_child p h
  · exact nonzero_declared_mask_success p h

theorem mask_default_is_empty : declaredMaskResolution maskDefaults = .ok () :=
  zero_guard_precedes_child _ rfl

theorem latency_bram_irrelevant (p : Config) (b : Int) :
    latency { p with bramLatency := b } = latency p := rfl

theorem signed_latency_shift (p : Config) (k : Int) :
    latency { p with
      multLatency := p.multLatency + k
      addLatency := p.addLatency - k } = latency p := by
  simp only [latency]
  omega

theorem signed_latency_cancellation :
    latency { multLatency := -4, addLatency := 3, convLatency := 0 } = 0 := by decide

theorem empty_invalid_unused_fields :
    declaredMaskResolution {
      nInputs := 0
      inputBitWidth := -9
      binPtIn := 100
      multLatency := -10
      addLatency := -2
      convLatency := -5
      async := "on" } = .ok () :=
  zero_guard_precedes_child _ rfl

/-- Public ports, ordered by number in each direction. -/
def intendedPorts (p : Config) : List (String × Nat) × List (String × Nat) :=
  if p.nInputs = 0 then ([], []) else
  ([("ai", 1), ("bi", 2), ("sync_in", 3)] ++
     (if p.async = "on" then [("en", 4)] else []),
   [("ao", 1), ("bwo", 2), ("sync_out", 3)] ++
     (if p.async = "on" then [("dvalid", 4)] else []))

def baseWires : List (String × String) :=
  [("sync_in/1", "dsync/1"), ("dsync/1", "sync_out/1"),
   ("ai/1", "da/1"), ("da/1", "ao/1"), ("bi/1", "munge_in/1"),
   ("munge_in/1", "bus_expand/1"), ("bus_expand/1", "negate_real/1"),
   ("bus_expand/2", "db/1"), ("db/1", "bus_create/1"),
   ("negate_real/1", "bus_create/2"), ("bus_create/1", "munge_out/1"),
   ("munge_out/1", "bwo/1")]

def validityWires : List (String × String) :=
  [("en/1", "den/1"), ("den/1", "dvalid/1")]

def intendedWires (p : Config) : List (String × String) :=
  if p.nInputs = 0 then []
  else baseWires ++ (if p.async = "on" then validityWires else [])

theorem blueprint_empty (p : Config) (h : p.nInputs = 0) :
    intendedPorts p = ([], []) ∧ intendedWires p = [] := by
  simp [intendedPorts, intendedWires, h]

theorem blueprint_port_count (p : Config) (h : p.nInputs ≠ 0) :
    (intendedPorts p).1.length = (if p.async = "on" then 4 else 3) ∧
    (intendedPorts p).2.length = (if p.async = "on" then 4 else 3) := by
  by_cases ha : p.async = "on" <;> simp [intendedPorts, h, ha]

theorem blueprint_wire_count (p : Config) (h : p.nInputs ≠ 0) :
    (intendedWires p).length = (if p.async = "on" then 14 else 12) := by
  by_cases ha : p.async = "on" <;>
    simp [intendedWires, baseWires, validityWires, h, ha]

theorem no_validity_gate (p : Config) (h : p.nInputs ≠ 0) :
    (intendedWires p).filter (fun edge => edge.1 == "en/1") =
      (if p.async = "on" then [("en/1", "den/1")] else []) := by
  by_cases ha : p.async = "on" <;>
    simp [intendedWires, baseWires, validityWires, h, ha]

theorem source_rotation_wiring (p : Config) (h : p.nInputs ≠ 0) :
    ("bus_expand/1", "negate_real/1") ∈ intendedWires p ∧
    ("bus_expand/2", "db/1") ∈ intendedWires p ∧
    ("db/1", "bus_create/1") ∈ intendedWires p ∧
    ("negate_real/1", "bus_create/2") ∈ intendedWires p := by
  by_cases ha : p.async = "on" <;>
    simp [intendedWires, baseWires, validityWires, h, ha]

theorem async_is_exact_string :
    (intendedPorts { nInputs := 1, async := "on" }).1.length = 4 ∧
    (intendedPorts { nInputs := 1, async := "ON" }).1.length = 3 ∧
    (intendedPorts { nInputs := 1, async := "off" }).1.length = 3 := by decide

/-- Symbolic bit-division permutations, with division zero at the MSB. -/
def mungeInputOrder (n : Nat) : List Nat :=
  (List.range n).map (fun k => 2 * k) ++ (List.range n).map (fun k => 2 * k + 1)

def mungeOutputOrder (n : Nat) : List Nat :=
  (List.range n).flatMap (fun k => [k, n + k])

theorem munge_input_shape (n : Nat) : (mungeInputOrder n).length = 2 * n := by
  simp [mungeInputOrder]
  omega

theorem pair_list_shape (n : Nat) (xs : List Nat) :
    (xs.flatMap (fun k => [k, n + k])).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

theorem munge_output_shape (n : Nat) : (mungeOutputOrder n).length = 2 * n := by
  simpa [mungeOutputOrder] using pair_list_shape n (List.range n)

theorem two_lane_order_witness :
    mungeInputOrder 2 = [0, 2, 1, 3] ∧
    mungeOutputOrder 2 = [0, 2, 1, 3] := by decide

/- Values are evaluated before the initializer is called. Preserve the
   numeric class for same_values even when the arithmetic view is identical. -/
inductive Value where
  | num (v : Int) (cls : String)
  | str (v : String)
  | vector (cls : String) (shape : Nat × Nat) (values : List Int)
  deriving DecidableEq

abbrev Args := List (String × Value)

def defaults : Args :=
  [("drawing_version", .num 2 "double"), ("n_inputs", .num 2 "double"),
   ("input_bit_width", .num 18 "double"), ("bin_pt_in", .num 17 "double"),
   ("add_latency", .num 1 "double"), ("mult_latency", .num 2 "double"),
   ("bram_latency", .num 2 "double"), ("conv_latency", .num 2 "double"),
   ("async", .str "off")]

def getVar (xs : Args) (k : String) : Option Value :=
  (xs.lookup k).orElse fun _ => defaults.lookup k

def number (xs : Args) (k : String) : Option Int :=
  match getVar xs k with
  | some (.num v _) => some v
  | _ => none

def parse (xs : Args) : Option Config := do
  let n ← number xs "n_inputs"
  let w ← number xs "input_bit_width"
  let b ← number xs "bin_pt_in"
  let a ← number xs "add_latency"
  let r ← number xs "bram_latency"
  let m ← number xs "mult_latency"
  let c ← number xs "conv_latency"
  let some (.str s) := getVar xs "async" | none
  return ⟨n, w, b, a, m, r, c, s⟩

theorem first_key_wins (k : String) (v : Value) (xs : Args) :
    getVar ((k,v) :: xs) k = some v := by simp [getVar]

theorem fallback_fields :
    parse [] = some ⟨2, 18, 17, 1, 2, 2, 2, "off"⟩ ∧
    parse [("n_inputs", .num 0 "double")] = some maskDefaults ∧
    getVar [("name", .str "n_inputs")] "n_inputs" = some (.num 2 "double") ∧
    getVar [] "latency" = none ∧
    parse [("async", .num 1 "logical")] = none ∧
    parse [("input_bit_width", .str "bad")] = none := by decide

theorem parsed_fields (n w b a m r c : Int) (s cls : String) (tail : Args) :
    parse ([("n_inputs", .num n cls), ("input_bit_width", .num w cls),
      ("bin_pt_in", .num b cls), ("add_latency", .num a cls),
      ("mult_latency", .num m cls), ("bram_latency", .num r cls),
      ("conv_latency", .num c cls), ("async", .str s)] ++ tail) =
      some ⟨n, w, b, a, m, r, c, s⟩ := by rfl

/-- Coefficient vector [1], after the butterfly's empty and format preflights. -/
structure Caller where
  cfg : Config
  addPipe : Int
  multPipe : Int
  hdl : String
  embedded : String
  dspAdd : String
  floating : Bool

def optimizedArgs (x : Caller) : Args :=
  let p := x.cfg
  let a := if x.dspAdd = "on" then 2 else p.addLatency
  let c := p.convLatency + max 0 x.addPipe
  let c' := if x.hdl = "off" ∧ x.embedded = "on" then c + max 0 x.multPipe else c
  let b := if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn
  [("n_inputs", .num p.nInputs "double"), ("async", .str p.async),
   ("add_latency", .num a "double"), ("mult_latency", .num p.multLatency "double"),
   ("bram_latency", .num p.bramLatency "double"), ("conv_latency", .num c' "double"),
   ("input_bit_width", .num p.inputBitWidth "double"), ("bin_pt_in", .num b "double")]

def dispatch (x : Caller) : String × Option Args :=
  if x.floating then ("twiddle_general", none)
  else ("twiddle_coeff_1", some (optimizedArgs x))

theorem singleton_dispatch (x : Caller) :
    dispatch x = if x.floating then ("twiddle_general", none) else
      ("twiddle_coeff_1", some [
        ("n_inputs", .num x.cfg.nInputs "double"), ("async", .str x.cfg.async),
        ("add_latency", .num (if x.dspAdd = "on" then 2 else x.cfg.addLatency) "double"),
        ("mult_latency", .num x.cfg.multLatency "double"),
        ("bram_latency", .num x.cfg.bramLatency "double"),
        ("conv_latency", .num (x.cfg.convLatency + max 0 x.addPipe +
          (if x.hdl = "off" ∧ x.embedded = "on" then max 0 x.multPipe else 0)) "double"),
        ("input_bit_width", .num x.cfg.inputBitWidth "double"),
        ("bin_pt_in", .num (if x.cfg.binPtIn = -1 then x.cfg.inputBitWidth - 1
          else x.cfg.binPtIn) "double")]) := by
  by_cases h : x.hdl = "off" ∧ x.embedded = "on" <;> simp [dispatch, optimizedArgs, h]

theorem declared_caller_fields (x : Caller) :
    (optimizedArgs x).map Prod.fst = ["n_inputs", "async", "add_latency", "mult_latency",
      "bram_latency", "conv_latency", "input_bit_width", "bin_pt_in"] ∧
    (optimizedArgs x).all (fun kv => ["n_inputs", "input_bit_width", "bin_pt_in",
      "add_latency", "mult_latency", "bram_latency", "conv_latency", "async"].contains kv.1)
        = true := by exact ⟨rfl, rfl⟩

/-- General fixed path, in stage order. Singleton coefficient generation costs
    zero. The input fan register is followed by cmult, pipelines and convert. -/
def generalSingleton (x : Caller) : Int :=
  let pipe := if x.multPipe > 0 ∧ x.hdl = "off" ∧ x.embedded = "on" then x.multPipe else 0
  0 + 1 + x.cfg.multLatency + pipe + (if x.dspAdd = "on" then 2 else x.cfg.addLatency)
    + (if x.addPipe > 0 then x.addPipe else 0) + x.cfg.convLatency

theorem fixed_singleton_alignment (x : Caller) (h : x.floating = false) :
    ((dispatch x).2.bind parse).map latency = some (generalSingleton x) ∧
    generalSingleton x = 1 + x.cfg.multLatency +
      (if x.dspAdd = "on" then 2 else x.cfg.addLatency) + x.cfg.convLatency +
      max 0 x.addPipe + (if x.hdl = "off" ∧ x.embedded = "on" then max 0 x.multPipe else 0) := by
  have hparse : ((dispatch x).2.bind parse).map latency =
      some (1 + x.cfg.multLatency + (if x.dspAdd = "on" then 2 else x.cfg.addLatency) +
        (if x.hdl = "off" ∧ x.embedded = "on" then
          x.cfg.convLatency + max 0 x.addPipe + max 0 x.multPipe
         else x.cfg.convLatency + max 0 x.addPipe)) := by
    rw [dispatch, ite_eq_right (by simp [h])]
    rfl
  rw [hparse]
  by_cases he : x.hdl = "off" ∧ x.embedded = "on" <;>
    simp only [generalSingleton, he, and_true, and_false, ite_true, ite_false, Option.some.injEq] <;>
    split <;> omega

/-- General floating quarter-turn flips the sign bit of the old real part.
    The bit payload includes exponent and mantissa, including NaN payloads. -/
def floatingTurn (z : (Bool × Nat) × (Bool × Nat)) :=
  (z.2, (!z.1.1, z.1.2))

def floatingDepth (x : Caller) : Int :=
  let fan := (x.cfg.nInputs.toNat - 1)
  let stages := if fan = 0 then 0 else fan.log2 + 1
  (stages : Int) + 1 + x.cfg.multLatency +
    (if x.dspAdd = "on" then 2 else x.cfg.addLatency) +
    max 0 x.multPipe + max 0 x.addPipe

theorem floating_singleton_path (x : Caller) (h : x.floating = true)
    (s : Bool) (v : Nat) (im : Bool × Nat) :
    dispatch x = ("twiddle_general", none) ∧
    floatingTurn ((s,v),im) = (im, (!s,v)) ∧
    floatingDepth x = (if x.cfg.nInputs ≤ 1 then 1 else
      ((x.cfg.nInputs.toNat - 1).log2 : Int) + 2) + x.cfg.multLatency +
      (if x.dspAdd = "on" then 2 else x.cfg.addLatency) +
      max 0 x.multPipe + max 0 x.addPipe := by
  refine ⟨by simp [dispatch, h], rfl, ?_⟩
  simp only [floatingDepth]
  split <;> split <;> omega

/- bus_negate. Model the homogeneous real-scalar lane call made here, with
   the alternative floating format exposed for comparison. -/
structure Lane where
  bits : Int
  point : Int
  precision : String
  arith : String
  overflow : String
  quantization : String
  cycles : Int
  reinterpretBits : Option Int

def laneMode (floating : Value) : Bool :=
  match floating with
  | .num n _ => n == 1
  | .str s => s == "on"
  | _ => false

def negateLane (p : Config) (floating : Value) (custom : Bool)
    (e f vectors : Int) : Except String (Int × Lane) :=
  if laneMode floating then
    if vectors ≤ 0 then .error "n_vectors"
    else if custom && (e ≤ 0 || f ≤ 0) then .error "float format"
    else .ok (vectors, ⟨if custom then e + f else 32, 0, "Full", "Signed",
      "Saturate", "Truncate", latency p, some (if custom then f else 24)⟩)
  else .ok (p.nInputs, ⟨p.inputBitWidth, p.binPtIn, "User Defined", "Signed",
    "Saturate", "Truncate", latency p, none⟩)

theorem floating_classifier (s cls : String) (n : Int) :
    (laneMode (.str s) = true ↔ s = "on") ∧
    (laneMode (.num n cls) = true ↔ n = 1) ∧
    laneMode (.vector cls (2,1) [1,1]) = false := by simp [laneMode]

theorem floating_child_contract (p : Config) (v : Value) (h : laneMode v = true)
    (custom : Bool) (e f n : Int) :
    negateLane p v custom e f n =
      if n ≤ 0 then .error "n_vectors"
      else if custom = true ∧ (e ≤ 0 ∨ f ≤ 0) then .error "float format"
      else .ok (n, ⟨if custom then e + f else 32, 0, "Full", "Signed",
        "Saturate", "Truncate", 1 + p.multLatency + p.addLatency + p.convLatency,
        some (if custom then f else 24)⟩) := by
  simp [negateLane, h, latency]

def childRequest (p : Config) : Except String (Int × Lane) :=
  negateLane p (.str ((resolvedChildValue "floating_point").getD "")) false 8 24 1

theorem fixed_child_contract (p : Config) :
    childRequest p = .ok (p.nInputs, ⟨p.inputBitWidth, p.binPtIn, "User Defined",
      "Signed", "Saturate", "Truncate",
      1 + p.multLatency + p.addLatency + p.convLatency, none⟩) := by rfl

theorem default_latency_alignment :
    latency initializerFallback = 6 ∧ resolvedChildValue "csp_latency" = some "latency_s" ∧
    childRequest initializerFallback =
      .ok (2, ⟨18, 17, "User Defined", "Signed", "Saturate", "Truncate", 6, none⟩) :=
  ⟨rfl, rfl, rfl⟩

/-- Projected block requests retain all functional properties. Geometric
    positions and autorouting hints stay in the source checker. -/
inductive Block where
  | input (port : Nat)
  | output (port : Nat)
  | delay (expression : String) (cycles : Int) (retime : Bool)
  | munge (divisions : Nat) (widths order : List Nat)
  | expand (mode : String) (count : Nat) (width point arith : Int)
  | negate (args : List (String × String)) (request : Except String (Int × Lane))
  | create (count : Nat)

abbrev Nodes := List (String × Block)
abbrev Wires := List (String × String)

def delayBlock (p : Config) : Block :=
  .delay "1+double(mult_latency)+double(add_latency)+double(conv_latency)" (latency p) true

def generatedNodes (p : Config) : Nodes :=
  if p.nInputs = 0 then [] else
  let n := p.nInputs.toNat
  let widths := List.replicate (n*2) p.inputBitWidth.toNat
  [("ai", .input 1), ("bi", .input 2), ("sync_in", .input 3),
   ("ao", .output 1), ("bwo", .output 2), ("sync_out", .output 3),
   ("dsync", delayBlock p), ("da", delayBlock p),
   ("munge_in", .munge (n*2) widths (mungeInputOrder n)),
   ("bus_expand", .expand "divisions of equal size" 2 (p.inputBitWidth*p.nInputs) 0 0),
   ("negate_real", .negate negateArguments (childRequest p)), ("db", delayBlock p),
   ("bus_create", .create 2), ("munge_out", .munge (n*2) widths (mungeOutputOrder n))] ++
   (if p.async = "on" then [("en", .input 4), ("den", delayBlock p), ("dvalid", .output 4)]
    else [])

structure Drawing where
  nodes : Nodes
  wires : Wires

/-- A fresh redraw after invalidation. Signed negative dimensions are
    outside the packed lane domain. Only the empty guard is a parent test. -/
def generate (p : Config) : Except String Drawing :=
  if p.nInputs = 0 then .ok ⟨[], []⟩
  else if p.nInputs < 0 then .error "negative count"
  else if p.inputBitWidth < 0 then .error "div_size"
  else if p.inputBitWidth = 0 then .error "no live divisions"
  else if p.nInputs * 2 > 1024 then .error "splitter capacity"
  else if 2 * p.nInputs * p.inputBitWidth > 9007199254740992 then .error "packing range"
  else if p.binPtIn > p.inputBitWidth then .error "binary point"
  else .ok ⟨generatedNodes p, intendedWires p⟩

def Drawable (p : Config) : Prop :=
  0 < p.nInputs ∧ 0 < p.inputBitWidth ∧ p.nInputs ≤ 512 ∧
  2 * p.nInputs * p.inputBitWidth ≤ 9007199254740992 ∧ p.binPtIn ≤ p.inputBitWidth

theorem signed_configuration_partition (p : Config) :
    p.nInputs = 0 ∨ p.nInputs < 0 ∨
    (0 < p.nInputs ∧ (p.inputBitWidth ≤ 0 ∨ 512 < p.nInputs ∨
      9007199254740992 < 2 * p.nInputs * p.inputBitWidth ∨
      p.inputBitWidth < p.binPtIn ∨ Drawable p)) := by
  unfold Drawable
  omega

theorem redraw_errors (p : Config) (reason : String) :
    generate p = .error reason ↔
      (p.nInputs < 0 ∧ reason = "negative count") ∨
      (0 < p.nInputs ∧ p.inputBitWidth < 0 ∧ reason = "div_size") ∨
      (0 < p.nInputs ∧ p.inputBitWidth = 0 ∧ reason = "no live divisions") ∨
      (512 < p.nInputs ∧ 0 < p.inputBitWidth ∧ reason = "splitter capacity") ∨
      (0 < p.nInputs ∧ p.nInputs ≤ 512 ∧ 0 < p.inputBitWidth ∧
        9007199254740992 < 2 * p.nInputs * p.inputBitWidth ∧ reason = "packing range") ∨
      (0 < p.nInputs ∧ p.nInputs ≤ 512 ∧ 0 < p.inputBitWidth ∧
        2 * p.nInputs * p.inputBitWidth ≤ 9007199254740992 ∧
        p.inputBitWidth < p.binPtIn ∧ reason = "binary point") := by
  unfold generate
  split <;> grind

theorem negative_count_is_not_clipped (p : Config) (h : p.nInputs < 0) :
    generate p = .error "negative count" := (redraw_errors _ _).2 (.inl ⟨h,rfl⟩)

theorem empty_redraw (p : Config) (h : p.nInputs = 0) :
    generate p = .ok ⟨[], []⟩ ∧ generatedNodes p = [] := by
  simp [generate, generatedNodes, h]

theorem redraw_success (p : Config) (h : Drawable p) :
    generate p = .ok ⟨generatedNodes p, intendedWires p⟩ := by
  unfold Drawable at h
  unfold generate
  repeat' split
  all_goals first | rfl | omega

/-- The right side lists every endpoint independently of the wiring tables. -/
theorem complete_wiring (p : Config) (h : p.nInputs ≠ 0) :
    intendedWires p =
      [("sync_in/1", "dsync/1"), ("dsync/1", "sync_out/1"),
       ("ai/1", "da/1"), ("da/1", "ao/1"), ("bi/1", "munge_in/1"),
       ("munge_in/1", "bus_expand/1"), ("bus_expand/1", "negate_real/1"),
       ("bus_expand/2", "db/1"), ("db/1", "bus_create/1"),
       ("negate_real/1", "bus_create/2"), ("bus_create/1", "munge_out/1"),
       ("munge_out/1", "bwo/1")] ++
       (if p.async = "on" then [("en/1", "den/1"), ("den/1", "dvalid/1")] else []) := by
  rw [intendedWires, ite_eq_right h]
  rfl

theorem complete_blocks (p : Config) (h : p.nInputs ≠ 0) :
    let n := p.nInputs.toNat
    let widths := List.replicate (n*2) p.inputBitWidth.toNat
    let d := 1 + p.multLatency + p.addLatency + p.convLatency
    let reg := Block.delay "1+double(mult_latency)+double(add_latency)+double(conv_latency)" d true
    generatedNodes p =
     [("ai", .input 1), ("bi", .input 2), ("sync_in", .input 3),
      ("ao", .output 1), ("bwo", .output 2), ("sync_out", .output 3),
      ("dsync", reg), ("da", reg),
      ("munge_in", .munge (n*2) widths
        (((List.range n).map (fun i => 2*i)) ++ (List.range n).map (fun i => 2*i+1))),
      ("bus_expand", .expand "divisions of equal size" 2 (p.inputBitWidth*p.nInputs) 0 0),
      ("negate_real", .negate [("n_bits_in", "repmat(input_bit_width, 1, n_inputs)"),
        ("bin_pt_in", "bin_pt_in"), ("cmplx", "off"), ("misc", "off"),
        ("overflow", "1"), ("floating_point", "off"), ("csp_latency", "latency_s")]
        (.ok (p.nInputs, ⟨p.inputBitWidth, p.binPtIn, "User Defined",
          "Signed", "Saturate", "Truncate", d, none⟩))),
      ("db", reg), ("bus_create", .create 2),
      ("munge_out", .munge (n*2) widths ((List.range n).flatMap (fun i => [i,n+i])))] ++
      (if p.async = "on" then [("en", .input 4), ("den", reg), ("dvalid", .output 4)]
       else []) := by
  rw [generatedNodes, ite_eq_right h]
  rfl

/- same_state compares the entire typed ordered cell, after legacy hash
   comparison. Hash is an input, with no injectivity assumption. -/
structure Key where
  prefixName : String
  fallback : Args
  rest : Args
  deriving DecidableEq

def parentKey (xs : Args) : Key :=
  ⟨"defaults", defaults, ("draw_version", .num 3 "double") :: xs⟩

theorem ordered_parent_key (xs : Args) :
    parentKey xs = ⟨"defaults",
      [("drawing_version", .num 2 "double"), ("n_inputs", .num 2 "double"),
       ("input_bit_width", .num 18 "double"), ("bin_pt_in", .num 17 "double"),
       ("add_latency", .num 1 "double"), ("mult_latency", .num 2 "double"),
       ("bram_latency", .num 2 "double"), ("conv_latency", .num 2 "double"),
       ("async", .str "off")], ("draw_version", .num 3 "double") :: xs⟩ := rfl

/-- The defaults cell comes from bus_negate_init. The remaining arguments
    follow the generated MaskInitialization call at line 582. -/
def childKey (p : Config) : Key :=
  ⟨"defaults",
   [("drawing_revision", .num 4 "double"), ("n_bits_in", .vector "double" (1,3) [8,8,8]),
    ("bin_pt_in", .num 8 "double"), ("cmplx", .str "off"), ("floating_point", .str "off"),
    ("float_type", .str "single"), ("exp_width", .num 8 "double"), ("frac_width", .num 24 "double"),
    ("n_vectors", .num 1 "double"), ("overflow", .num 1 "double"), ("misc", .str "off"),
    ("csp_latency", .num 2 "double")],
   [("n_bits_in", .vector "double" (1,p.nInputs.toNat)
     (List.replicate p.nInputs.toNat p.inputBitWidth)), ("bin_pt_in", .num p.binPtIn "double"),
    ("floating_point", .num 0 "logical"), ("float_type", .num 1 "double"),
    ("exp_width", .num 8 "double"), ("frac_width", .num 24 "double"),
    ("n_vectors", .num 1 "double"), ("cmplx", .str "off"), ("overflow", .num 1 "double"),
    ("csp_latency", .num (latency p) "double"), ("misc", .str "off")]⟩

theorem child_cache_fields (p : Config) :
    (childKey p).prefixName = "defaults" ∧
    (childKey p).fallback = [("drawing_revision", .num 4 "double"),
      ("n_bits_in", .vector "double" (1,3) [8,8,8]), ("bin_pt_in", .num 8 "double"),
      ("cmplx", .str "off"), ("floating_point", .str "off"), ("float_type", .str "single"),
      ("exp_width", .num 8 "double"), ("frac_width", .num 24 "double"),
      ("n_vectors", .num 1 "double"), ("overflow", .num 1 "double"), ("misc", .str "off"),
      ("csp_latency", .num 2 "double")] ∧
    (childKey p).rest = [("n_bits_in", .vector "double" (1,p.nInputs.toNat)
      (List.replicate p.nInputs.toNat p.inputBitWidth)), ("bin_pt_in", .num p.binPtIn "double"),
      ("floating_point", .num 0 "logical"), ("float_type", .num 1 "double"),
      ("exp_width", .num 8 "double"), ("frac_width", .num 24 "double"),
      ("n_vectors", .num 1 "double"), ("cmplx", .str "off"), ("overflow", .num 1 "double"),
      ("csp_latency", .num (1 + p.multLatency + p.addLatency + p.convLatency) "double"),
      ("misc", .str "off")] := by
  exact ⟨rfl, rfl, rfl⟩

structure Saved where
  version : Option Nat := none
  state : Option Nat := none
  snapshot : Option Key := none
  parameters : Option Key := none
  persistent : Bool := false

def matchState (hash : Key → Nat) (k : Key) (s : Saved) : Bool :=
  s.version == some 3 && s.state == some (hash k) && decide (s.snapshot = some k)

def save (hash : Key → Nat) (lib : Bool) (k : Key) : Saved :=
  if lib then { parameters := some k, persistent := true }
  else ⟨some 3, some (hash k), some k, some k, true⟩

def invalidate (s : Saved) : Saved :=
  if s.parameters.isSome then { s with state := none } else s

theorem typed_snapshot_iff (hash : Key → Nat) (k : Key) (s : Saved) :
    matchState hash k s = true ↔
      s.version = some 3 ∧ s.state = some (hash k) ∧ s.snapshot = some k := by
  simp [matchState, and_assoc]

theorem cache_persistence (hash : Key → Nat) (k : Key) :
    save hash false k = ⟨some 3, some (hash k), some k, some k, true⟩ ∧
    save hash true k = ⟨none, none, none, some k, true⟩ ∧
    matchState hash k (save hash false k) = true ∧
    matchState hash k (save hash true k) = false ∧
    invalidate (save hash false k) = ⟨some 3, none, some k, some k, true⟩ := by
  simp [save, invalidate, matchState]

theorem stale_collision_misses (hash : Key → Nat) (xs ys : Args) (h : xs ≠ ys) :
    matchState hash (parentKey xs) (save hash false (parentKey ys)) = false := by
  simp [matchState, parentKey, save, Ne.symm h]

/-- The compatibility preflight is distinct from reuse_block's source
    comparison. The installed link source is already resolved by link status. -/
structure Installed where
  names : List String
  status : String
  ancestor : String
  sameSource : Bool

inductive Action where
  | create | reuse | replace | upgrade | deleteCreate | forced

def prepare (old : Option Installed) (force : Bool) : Action :=
  match old with
  | none => .create
  | some child =>
    if "floating_point" ∈ child.names ∧ "csp_latency" ∈ child.names then
      if child.sameSource then .reuse else if force then .forced else .replace
    else if "latency" ∈ child.names ∧ child.status = "inactive" ∧
        child.ancestor = "casper_library_bus/bus_negate" then .upgrade
    else .deleteCreate

theorem repair_contract (c : Installed) (force : Bool) :
    prepare none force = .create ∧
    prepare (some c) force =
      if "floating_point" ∉ c.names ∨ "csp_latency" ∉ c.names then
        if "latency" ∈ c.names ∧ c.status = "inactive" ∧
          c.ancestor = "casper_library_bus/bus_negate" then .upgrade else .deleteCreate
      else if c.sameSource then .reuse else if force then .forced else .replace := by
  refine ⟨rfl, ?_⟩
  unfold prepare
  by_cases hf : "floating_point" ∈ c.names <;> by_cases hc : "csp_latency" ∈ c.names <;>
    simp [hf, hc]

def childHit (hash : Key → Nat) (p : Config) (act : Action) (s : Saved) : Bool :=
  match act with
  | .reuse | .forced => matchState hash (childKey p) s
  | _ => false

theorem independent_child_cache (hash : Key → Nat) (p : Config) (act : Action) (s : Saved) :
    childHit hash p act s = true ↔
      (act = .reuse ∨ act = .forced) ∧ s.version = some 3 ∧
      s.state = some (hash (childKey p)) ∧ s.snapshot = some (childKey p) := by
  cases act <;> simp [childHit, typed_snapshot_iff]

/-- For an instance saved with the same defaults, reuse requires exactly
    the typed callback arguments in order, even for a constant hash. -/
theorem callback_snapshot_reuse (hash : Key → Nat) (p : Config) (xs : Args) :
    childHit hash p .reuse (save hash false { childKey p with rest := xs }) = true ↔
    xs = [("n_bits_in", .vector "double" (1,p.nInputs.toNat)
      (List.replicate p.nInputs.toNat p.inputBitWidth)), ("bin_pt_in", .num p.binPtIn "double"),
      ("floating_point", .num 0 "logical"), ("float_type", .num 1 "double"),
      ("exp_width", .num 8 "double"), ("frac_width", .num 24 "double"),
      ("n_vectors", .num 1 "double"), ("cmplx", .str "off"), ("overflow", .num 1 "double"),
      ("csp_latency", .num (1 + p.multLatency + p.addLatency + p.convLatency) "double"),
      ("misc", .str "off")] := by
  rw [← (child_cache_fields p).2.2, independent_child_cache]
  constructor
  · intro h
    exact congrArg Key.rest (Option.some.inj h.2.2.2)
  · rintro rfl
    exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- The separate evaluation and mask checks can fail before deletion.
    A downstream exception can interrupt a redraw after invalidation. -/
structure Environment where
  parent : Saved
  child : Saved
  old : Option Installed
  library : Bool
  force : Bool
  badEvaluation : Bool
  mask : String
  interrupted : Bool

inductive Result where
  | failed (reason : String) (parent : Saved)
  | hit (parent child : Saved)
  | empty (parent : Saved)
  | drawn (graph : Drawing) (action : Action) (reused : Bool) (parent child : Saved)

def redraw (hash : Key → Nat) (xs : Args) (env : Environment) : Result :=
  let key := parentKey xs
  if env.badEvaluation then .failed "evaluation" env.parent
  else if matchState hash key env.parent then .hit env.parent env.child
  else if env.mask ≠ "twiddle_coeff_1" then .failed "mask" env.parent
  else
    let stale := invalidate env.parent
    if env.interrupted then .failed "redraw" stale
    else match parse xs with
      | none => .failed "unsupported fields" stale
      | some p =>
        match generate p with
        | .error why => .failed why stale
        | .ok graph =>
          let saved := save hash env.library key
          if p.nInputs = 0 then .empty saved
          else
            let act := prepare env.old env.force
            let hit := childHit hash p act env.child
            .drawn graph act hit saved (if hit then env.child else save hash env.library (childKey p))

theorem initialization_order (hash : Key → Nat) (xs : Args) (env : Environment) :
    (env.badEvaluation = true → redraw hash xs env = .failed "evaluation" env.parent) ∧
    (env.badEvaluation = false → matchState hash (parentKey xs) env.parent = true →
      redraw hash xs env = .hit env.parent env.child) ∧
    (env.badEvaluation = false → matchState hash (parentKey xs) env.parent = false →
      env.mask ≠ "twiddle_coeff_1" → redraw hash xs env = .failed "mask" env.parent) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [redraw]

def Redrawing (hash : Key → Nat) (xs : Args) (env : Environment) : Prop :=
  env.badEvaluation = false ∧ matchState hash (parentKey xs) env.parent = false ∧
    env.mask = "twiddle_coeff_1"

theorem redraw_failures (hash : Key → Nat) (xs : Args) (env : Environment)
    (h : Redrawing hash xs env) (p : Config) (why : String) :
    (env.interrupted = true → redraw hash xs env = .failed "redraw" (invalidate env.parent)) ∧
    (env.interrupted = false → parse xs = none →
      redraw hash xs env = .failed "unsupported fields" (invalidate env.parent)) ∧
    (env.interrupted = false → parse xs = some p → generate p = .error why →
      redraw hash xs env = .failed why (invalidate env.parent)) := by
  rcases h with ⟨a,b,c⟩
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [redraw]

theorem redraw_commit (hash : Key → Nat) (xs : Args) (env : Environment)
    (h : Redrawing hash xs env) (hi : env.interrupted = false) (p : Config)
    (hp : parse xs = some p) (graph : Drawing) (hg : generate p = .ok graph) :
    let k := parentKey xs
    let result := if env.library then Saved.mk none none none (some k) true
      else ⟨some 3, some (hash k), some k, some k, true⟩
    let act := prepare env.old env.force
    let reused := childHit hash p act env.child
    redraw hash xs env =
      if p.nInputs = 0 then .empty result else
      .drawn graph act reused result
        (if reused then env.child else save hash env.library (childKey p)) := by
  rcases h with ⟨a,b,c⟩
  simp [redraw, a, b, c, hi, hp, hg, save]

/- Packed lanes are indexed from the MSB. An observation is one lane at
   one clock. Absence before the delay models pipeline fill. -/
def negSat (width : Nat) (v : Int) : Int :=
  min (-v) (2 ^ (width - 1) - 1)

theorem signed_negation (w : Nat) (v : Int) (lo : -(2 ^ (w-1)) ≤ v) :
    negSat w v = if v = -(2 ^ (w-1)) then 2 ^ (w-1) - 1 else -v := by
  unfold negSat
  split <;> omega

theorem input_indices (n i : Nat) (h : i < n) :
    (mungeInputOrder n)[i]? = some (2*i) ∧
    (mungeInputOrder n)[n+i]? = some (2*i+1) := by
  unfold mungeInputOrder
  rw [List.getElem?_append_left (by simp [h]), List.getElem?_append_right (by simp)]
  simp [h]

theorem pair_indices (n i : Nat) (xs : List Nat) :
    (xs.flatMap (fun k => [k, n+k]))[2*i]? = xs[i]? ∧
    (xs.flatMap (fun k => [k, n+k]))[2*i+1]? = xs[i]?.map (n + ·) := by
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa [Nat.mul_succ, Nat.add_assoc] using ih i

theorem output_indices (n i : Nat) (h : i < n) :
    (mungeOutputOrder n)[2*i]? = some i ∧
    (mungeOutputOrder n)[2*i+1]? = some (n+i) := by
  simpa [mungeOutputOrder, h] using pair_indices n i (List.range n)

structure Sample where
  a : Nat
  b : Nat → Int
  sync : Bool
  en : Bool

structure Observation where
  ao : Nat
  re : Int
  im : Int
  sync : Bool
  valid : Option Bool

/-- Evaluate the two munges and the real-only negate on one lane.
    bus_create places the delayed imaginary half before the negated half. -/
def route (n w : Nat) (front back : List Nat) (b : Nat → Int) (i : Nat) : Int × Int :=
  let split := fun k => b (front[k]?.getD 0)
  let join := fun k => if k < n then split (n+k) else negSat w (split (k-n))
  (join (back[2*i]?.getD 0), join (back[2*i+1]?.getD 0))

theorem lane_identity (n w i : Nat) (h : i < n) (b : Nat → Int) :
    route n w (mungeInputOrder n) (mungeOutputOrder n) b i =
      (b (2*i+1), min (-(b (2*i))) (2 ^ (w-1) - 1)) := by
  obtain ⟨a,c⟩ := input_indices n i h
  obtain ⟨d,e⟩ := output_indices n i h
  simp [route, d, e, h, c, a, negSat, show ¬ n + i < n by omega]

/-- Interpreter for the verified wiring topology. Extract delay, child
    width and the two permutations from the actual emitted requests. -/
def observe (g : Drawing) (ins : Nat → Sample) (t i : Nat) : Option Observation := do
  let .delay _ d _ ← g.nodes.lookup "da" | none
  let .munge _ _ front ← g.nodes.lookup "munge_in" | none
  let .munge _ _ back ← g.nodes.lookup "munge_out" | none
  let .negate _ (.ok (n, lane)) ← g.nodes.lookup "negate_real" | none
  if d < 0 ∨ t < d.toNat ∨ n.toNat ≤ i then none else
    let x := ins (t - d.toNat)
    let z := route n.toNat lane.bits.toNat front back x.b i
    return ⟨x.a, z.1, z.2, x.sync, if (g.nodes.lookup "den").isSome then some x.en else none⟩

def executeFixed (p : Config) (ins : Nat → Sample) (t i : Nat) :
    Except String (Option Observation) :=
  match generate p with
  | .error why => .error why
  | .ok g => .ok (observe g ins t i)

theorem empty_execution (p : Config) (h : p.nInputs = 0) (ins : Nat → Sample) (t i : Nat) :
    executeFixed p ins t i = .ok none := by
  rw [executeFixed, (empty_redraw p h).1]
  rfl

theorem failure_propagates (p : Config) (why : String) (h : generate p = .error why)
    (ins : Nat → Sample) (t i : Nat) : executeFixed p ins t i = .error why := by
  rw [executeFixed, h]

theorem clocked_contract (p : Config) (h : Drawable p) (ins : Nat → Sample) (t i : Nat) :
    let d := 1 + p.multLatency + p.addLatency + p.convLatency
    let x := ins (t - d.toNat)
    executeFixed p ins t i = .ok
      (if d < 0 ∨ t < d.toNat ∨ p.nInputs.toNat ≤ i then none else
        some ⟨x.a, x.b (2*i+1), min (-(x.b (2*i))) (2 ^ (p.inputBitWidth.toNat-1) - 1),
          x.sync, if p.async = "on" then some x.en else none⟩) := by
  rw [executeFixed, redraw_success p h]
  have hn : p.nInputs ≠ 0 := Int.ne_of_gt h.1
  have eval : observe ⟨generatedNodes p, intendedWires p⟩ ins t i =
      if latency p < 0 ∨ t < (latency p).toNat ∨ p.nInputs.toNat ≤ i then none else
      let x := ins (t - (latency p).toNat)
      let z := route p.nInputs.toNat p.inputBitWidth.toNat (mungeInputOrder p.nInputs.toNat)
        (mungeOutputOrder p.nInputs.toNat) x.b i
      some ⟨x.a, z.1, z.2, x.sync, if p.async = "on" then some x.en else none⟩ := by
    rw [generatedNodes, ite_eq_right hn]
    by_cases ha : p.async = "on"
    · simp only [ha, ite_true]
      rfl
    · simp only [ha, ite_false]
      rfl
  by_cases bad : latency p < 0 ∨ t < (latency p).toNat ∨ p.nInputs.toNat ≤ i
  · unfold latency at bad
    simp only [eval, latency, bad, ite_true]
  · have hi : i < p.nInputs.toNat := by omega
    unfold latency at bad
    simp only [eval, latency, bad, ite_false, lane_identity _ _ i hi]

theorem productive_lane (p : Config) (h : Drawable p) (hd : 0 ≤ latency p)
    (ins : Nat → Sample) (t i : Nat) (hi : i < p.nInputs.toNat) :
    executeFixed p ins (t + (latency p).toNat) i =
      .ok (some ⟨(ins t).a, (ins t).b (2*i+1),
        min (-((ins t).b (2*i))) (2 ^ (p.inputBitWidth.toNat-1) - 1),
        (ins t).sync, if p.async = "on" then some (ins t).en else none⟩) := by
  rw [clocked_contract p h]
  unfold latency at *
  simp [Nat.not_le.mpr hi]
  omega


/-- Independent parser view. Scan names in order and use scalar literals
    only if the corresponding argument is missing. -/
def readInteger (xs : Args) (k : String) (fallback : Int) : Option Int :=
  match xs.lookup k with
  | none => some fallback
  | some (.num n _) => some n
  | _ => none

theorem scalar_parser (xs : Args) :
    parse xs = (do
      let n ← readInteger xs "n_inputs" 2
      let w ← readInteger xs "input_bit_width" 18
      let b ← readInteger xs "bin_pt_in" 17
      let a ← readInteger xs "add_latency" 1
      let r ← readInteger xs "bram_latency" 2
      let m ← readInteger xs "mult_latency" 2
      let c ← readInteger xs "conv_latency" 2
      let s ← (match xs.lookup "async" with
        | none => some "off"
        | some (.str s) => some s
        | _ => none)
      return ⟨n,w,b,a,m,r,c,s⟩) := by
  have field (k : String) (n : Int) (h : defaults.lookup k = some (.num n "double")) :
      number xs k = readInteger xs k n := by
    unfold number getVar readInteger
    rw [h]
    cases xs.lookup k with
    | none => rfl
    | some v => cases v <;> rfl
  rw [parse, field "n_inputs" 2 rfl, field "input_bit_width" 18 rfl, field "bin_pt_in" 17 rfl,
    field "add_latency" 1 rfl, field "bram_latency" 2 rfl, field "mult_latency" 2 rfl,
    field "conv_latency" 2 rfl]
  unfold getVar
  cases xs.lookup "async" with
  | none => rfl
  | some v => cases v <;> rfl

theorem invalidation_boundary (s : Saved) (hash : Key → Nat) (k : Key) :
    (s.parameters = none → invalidate s = s) ∧
    (s.parameters ≠ none →
      invalidate s = ⟨s.version, none, s.snapshot, s.parameters, s.persistent⟩ ∧
      matchState hash k (invalidate s) = false) := by
  cases h : s.parameters <;> simp [invalidate, h, matchState]

theorem mask_and_fallback :
    generate maskDefaults = .ok ⟨[], []⟩ ∧
    Drawable initializerFallback ∧ latency initializerFallback = 6 ∧
    generate initializerFallback =
      .ok ⟨generatedNodes initializerFallback, intendedWires initializerFallback⟩ := by
  have h : Drawable initializerFallback := by unfold Drawable initializerFallback; decide
  exact ⟨rfl, h, rfl, redraw_success _ h⟩

/-- Unconditional coverage of the actual generator including all delegated
    geometry failures. The failure classification is refined by redraw_errors. -/
theorem complete_generation (p : Config) :
    (p.nInputs = 0 ∧ generate p = .ok ⟨[], []⟩) ∨
    (Drawable p ∧ generate p = .ok ⟨generatedNodes p, intendedWires p⟩) ∨
    (p.nInputs ≠ 0 ∧ ¬ Drawable p ∧ ∃ reason, generate p = .error reason) := by
  by_cases hz : p.nInputs = 0
  · exact .inl ⟨hz, (empty_redraw p hz).1⟩
  by_cases hd : Drawable p
  · exact .inr (.inl ⟨hd, redraw_success p hd⟩)
  refine .inr (.inr ⟨hz, hd, ?_⟩)
  unfold Drawable at hd
  unfold generate
  rw [ite_eq_right hz]
  repeat' split
  all_goals first | exact ⟨_,rfl⟩ | omega

theorem fixed_lane_configuration (p : Config) (v : Value) (h : laneMode v = false)
    (custom : Bool) (e f n : Int) :
    negateLane p v custom e f n = .ok (p.nInputs,
      ⟨p.inputBitWidth, p.binPtIn, "User Defined", "Signed", "Saturate",
        "Truncate", 1 + p.multLatency + p.addLatency + p.convLatency, none⟩) := by
  simp [negateLane, h, latency]

/-- The child callback on an instance is re-entered on every parent
    redraw. Reuse the installed drawing only on a typed child cache hit. -/
theorem instance_child_progress (hash : Key → Nat) (xs : Args) (env : Environment)
    (h : Redrawing hash xs env) (hi : env.interrupted = false)
    (lib : env.library = false) (p : Config) (hp : parse xs = some p) (hd : Drawable p) :
    let act := prepare env.old env.force
    let keep := childHit hash p act env.child
    let pk := parentKey xs
    let ck := childKey p
    redraw hash xs env =
      .drawn ⟨generatedNodes p, intendedWires p⟩ act keep
        ⟨some 3, some (hash pk), some pk, some pk, true⟩
        (if keep then env.child else ⟨some 3, some (hash ck), some ck, some ck, true⟩) := by
  rw [redraw_commit hash xs env h hi p hp _ (redraw_success p hd)]
  simp [lib, save, Int.ne_of_gt hd.1]

theorem clock_boundary (p : Config) (h : Drawable p) (ins : Nat → Sample) (t i : Nat) :
    executeFixed p ins t i = .ok none ↔
      1 + p.multLatency + p.addLatency + p.convLatency < 0 ∨
      t < (1 + p.multLatency + p.addLatency + p.convLatency).toNat ∨ p.nInputs.toNat ≤ i := by
  rw [clocked_contract p h]
  simp only [Except.ok.injEq]
  split <;> simp_all

theorem disabled_still_rotates :
    executeFixed { nInputs := 1, inputBitWidth := 8, binPtIn := 7, async := "on" }
      (fun _ => ⟨9, fun j => if j = 0 then -128 else 42, true, false⟩) 6 0 =
      .ok (some ⟨9, 42, 127, true, some false⟩) := by rfl

end Casper.Blocks.TwiddleCoeffOne.Source
