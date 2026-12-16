import CasperLean.Blocks.TwiddleStageTwoCompleteCircuit

/-! Public numerical interpretations and useful-operation witnesses. Word and
field codecs are exact; correspondence to one vendor packed scalar bit-vector
is separately scoped. Fixed binary points are per-lane decoder metadata. -/
namespace Casper.TwiddleStage2

def fixedInterpretation (c : Config) (bus : Bus c) (i : Lane c) :
    FixedSample c.widthTail × FixedSample c.widthTail :=
  (⟨bus (i, false), c.bp i⟩, ⟨bus (i, true), c.bp i⟩)

theorem scalar_binary_point (c : Config) (i : Lane c) (b : Int)
    (hf : c.raw.floating = false) (hb : c.raw.binPts = [b]) : c.bp i = b := by
  simp [Config.bp, hf, hb]

theorem vector_binary_point (c : Config) (i : Lane c)
    (hf : c.raw.floating = false) (hn : c.raw.binPts.length ≠ 1) :
    c.bp i = c.raw.binPts[i.val]! := by simp [Config.bp, hf, hn]

/-- This result connects the actual output to scalar saturating integer
arithmetic and the configured lane metadata. Physical fixed value is the
reported integer count multiplied by 2^(-binaryPoint), for any integer bp. -/
theorem fixed_output_contract (c : Config) (h : History c) (k : Nat)
    (hf : c.raw.floating = false) :
    ∃ b, (execute c h (k + c.total)).bwo = some b ∧
      b.realEvent = k ∧ b.imagEvent = k ∧
      ∀ i : Lane c,
        let decoded := fixedInterpretation c b.data i
        decoded.1.binaryPoint = c.bp i ∧ decoded.2.binaryPoint = c.bp i ∧
        signedValue decoded.1.bits =
          (if specificationPhase c h k then signedValue (h.bi k (i, true))
           else signedValue (h.bi k (i, false))) ∧
        signedValue decoded.2.bits =
          (if specificationPhase c h k then
             saturatingNegation c.widthTail (signedValue (h.bi k (i, false)))
           else signedValue (h.bi k (i, true))) := by
  rw [execute_delivery]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro i
  cases hp : specificationPhase c h k <;>
    simp [fixedInterpretation, rotateSpecification,
      specificationNegate, hf, fixedSpecWord, signedValue_ofSigned]

def Config.fractionBits (c : Config) : Nat := (effectiveFrac c.raw).toNat - 1

open Config (fractionBits)

/-- A sign bit, at least one exponent bit and the selected stored fraction
bits fit the normalized component width. It makes no vendor claim. -/
def FloatingLayout (c : Config) : Prop :=
  0 < effectiveFrac c.raw ∧ effectiveFrac c.raw < componentWidth c.raw

theorem floating_layout_derived (c : Config) (hf : c.raw.floating = true) :
    FloatingLayout c := by
  obtain ⟨he,hf'⟩ := format_positive c hf
  simp only [FloatingLayout, componentWidth, hf, ite_true]
  omega

theorem floating_layout_fits (c : Config) (h : FloatingLayout c) :
    fractionBits c < c.widthTail := by
  have hw := c.width_exact
  unfold FloatingLayout at h
  unfold fractionBits Config.widthTail
  omega

def floatInterpretation (c : Config) (bus : Bus c) (i : Lane c) :
    FloatValue × FloatValue :=
  (decodeFloat c.fractionBits (bus (i, false)), decodeFloat c.fractionBits (bus (i, true)))

/-- End-to-end floating result: finite values, subnormals, signed zero,
infinities and NaN payloads obey the independent decoded sign-reversal
operation. No rounding occurs in this represented sign-bit primitive. -/
theorem floating_output_contract (c : Config) (h : History c) (k : Nat)
    (hf : c.raw.floating = true) :
    c.fractionBits < c.widthTail ∧
    ∃ b, (execute c h (k + c.total)).bwo = some b ∧
      b.realEvent = k ∧ b.imagEvent = k ∧
      ∀ i : Lane c,
        floatInterpretation c b.data i =
          if specificationPhase c h k then
            (decodeFloat c.fractionBits (h.bi k (i, true)),
             (decodeFloat c.fractionBits (h.bi k (i, false))).negate)
          else
            (decodeFloat c.fractionBits (h.bi k (i, false)),
             decodeFloat c.fractionBits (h.bi k (i, true))) := by
  refine ⟨floating_layout_fits c (floating_layout_derived c hf), ?_⟩
  rw [execute_delivery]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro i
  have code (x : Word c.widthTail) := (floating_lane_refinement c hf x).2.1
  cases hp : specificationPhase c h k <;>
    simp [floatInterpretation, rotateSpecification,
      specificationNegate, hf, ← code, floatNeg_decoded]

def constantHistory (c : Config) (valid : Bool) : History c :=
  { ai := fun _ _ => zeroWord c.widthTail
    bi := fun _ _ => zeroWord c.widthTail
    sync := fun _ => false
    valid := fun _ => valid }

/-- Productive witnesses exist for every represented positive configuration,
including continuous invalid/stalled input histories. -/
theorem productive_history (c : Config) (valid : Bool) (k : Nat) :
    ∃ b, (execute c (constantHistory c valid) (k + c.total)).bwo = some b ∧
      b.realEvent = k ∧ b.imagEvent = k :=
  delivery_identity c (constantHistory c valid) k

theorem startup_boundary (c : Config) (h : History c) :
    execute c h (c.total - 1) = ⟨none, none, none, none⟩ ∧
    execute c h c.total = deliveredCycle c h 0 := by
  have hp := c.post_pos
  have ht : 0 < c.total := by unfold Config.total; omega
  constructor
  · exact execute_startup c h (c.total - 1) (by omega)
  · simpa using execute_delivery c h 0

def fixedWitness (lanesTail widthTail fftTail : Nat) (async : Bool)
    (fits : packingFits (witnessRaw lanesTail widthTail fftTail async false)) : Config :=
  ⟨witnessRaw lanesTail widthTail fftTail async false,
   (productive_configuration lanesTail widthTail fftTail async false fits).1⟩

def singleWitness (lanesTail fftTail : Nat) (async : Bool) (h : lanesTail < 512) : Config :=
  ⟨witnessRaw lanesTail 31 fftTail async true,
   (productive_configuration lanesTail 31 fftTail async true (by
     simp [packingFits, witnessRaw, componentWidth, effectiveExp, effectiveFrac]
     omega)).1⟩

theorem singleWitness_layout (lanesTail fftTail : Nat) (async : Bool) (h : lanesTail < 512) :
    FloatingLayout (singleWitness lanesTail fftTail async h) ∧
    (singleWitness lanesTail fftTail async h).widthTail = 31 ∧
    (singleWitness lanesTail fftTail async h).fractionBits = 23 := by
  simp [FloatingLayout, singleWitness, witnessRaw, componentWidth, effectiveExp, effectiveFrac, Config.widthTail, fractionBits]

def customWitnessRaw (lanesTail fftTail exponentTail fractionTail : Nat)
    (async : Bool) : Raw :=
  { witnessRaw lanesTail (exponentTail + fractionTail + 1) fftTail async true with
    floatType := 2
    expWidth := (exponentTail + 1 : Nat)
    fracWidth := (fractionTail + 1 : Nat) }

theorem customWitness_resolved (lanesTail fftTail exponentTail fractionTail : Nat)
    (async : Bool) (fits : packingFits (customWitnessRaw lanesTail fftTail exponentTail fractionTail async)) :
    Resolved (customWitnessRaw lanesTail fftTail exponentTail fractionTail async) ∧
    packingFits (customWitnessRaw lanesTail fftTail exponentTail fractionTail async) := by
  refine ⟨?_, fits⟩
  unfold Resolved
  simp [customWitnessRaw, witnessRaw, componentWidth, validFormat, effectiveExp, effectiveFrac, BinaryPointsResolved, postRaw, negateRaw, tailRaw]
  omega

def customWitness (lanesTail fftTail exponentTail fractionTail : Nat)
    (async : Bool) (fits : packingFits (customWitnessRaw lanesTail fftTail exponentTail fractionTail async)) : Config :=
  ⟨customWitnessRaw lanesTail fftTail exponentTail fractionTail async,
   (customWitness_resolved lanesTail fftTail exponentTail fractionTail async fits).1⟩

theorem customWitness_layout (lanesTail fftTail exponentTail fractionTail : Nat)
    (async : Bool) (fits : packingFits (customWitnessRaw lanesTail fftTail exponentTail fractionTail async)) :
    FloatingLayout (customWitness lanesTail fftTail exponentTail fractionTail async fits) ∧
    (customWitness lanesTail fftTail exponentTail fractionTail async fits).fractionBits = fractionTail := by
  simp [FloatingLayout, customWitness, customWitnessRaw, witnessRaw, componentWidth, effectiveExp, effectiveFrac, fractionBits]
  omega

/-- Empty source state has no public ports or nodes and bypasses later
primitive-domain checks, even for malformed remaining integer parameters. -/
theorem empty_family_contract (p : Raw) (hz : p.nInputs = 0) :
    resolve p = .cleared ∧ drawing p = ⟨[], []⟩ ∧ ports p = ([], []) := by
  simp [resolve, drawing, ports, hz]

/- Evaluated MATLAB arrays. Payloads are already represented in the indicated
class. A complex storage flag matters to validateattributes(...,'real') even
when the imaginary values are zero. Equality compares the values. -/
inductive NumericClass where
  | double | single | logical
  | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64
  deriving DecidableEq, BEq

inductive Part where
  | finite (value : Rat)
  | posInf | negInf | nan
  deriving DecidableEq, BEq

abbrev Sample := Part × Part

inductive Value where
  | numbers (cls : NumericClass) (dims : List Nat) (isComplex : Bool) (data : List Sample)
  | chars (dims : List Nat) (units : List UInt16)
  | cells (dims : List Nat) (items : List Value)

def utf16 (s : String) : List UInt16 :=
  s.toList.flatMap (fun c =>
    let n := c.toNat
    if n < 65536 then [UInt16.ofNat n] else
    [UInt16.ofNat (55296 + (n - 65536) / 1024), UInt16.ofNat (56320 + (n - 65536) % 1024)])

def arraySize (ds : List Nat) : List Nat :=
  ds.take 2 ++ (((ds.drop 2).reverse.dropWhile (· == 1)).reverse)

def dimensions (v : Value) : List Nat :=
  match v with
  | .numbers _ ds _ _ | .chars ds _ | .cells ds _ => arraySize ds

def emptyValue (v : Value) : Bool := (dimensions v).contains 0

def chars (s : String) : Value :=
  let units := utf16 s
  .chars (if units.isEmpty then [0,0] else [1,units.length]) units

def realPart (i : Int) : Sample := (.finite i, .finite 0)

def vector (xs : List Int) : Value :=
  .numbers .double [1,xs.length] false (xs.map realPart)

def number (i : Int) : Value := vector [i]
def missing : Value := .numbers .double [1,1] false [(.nan, .finite 0)]

inductive ClassTag where
  | numeric (cls : NumericClass)
  | character | cell
  deriving BEq

def classOf (v : Value) : ClassTag :=
  match v with
  | .numbers cls _ _ _ => .numeric cls
  | .chars _ _ => .character
  | .cells _ _ => .cell

inductive ArrayToken where
  | startArray (dims : List Nat) (tag : Option ClassTag)
  | item (value : Sample)
  | closeArray
  deriving BEq

/- Delimited recursive values. Loose comparison identifies logical, numeric
and character code units, but never a cell with its contents. -/
mutual
def signature (strict : Bool) (v : Value) : List ArrayToken :=
  let tag := if strict || classOf v == .cell then some (classOf v) else none
  .startArray (dimensions v) tag ::
  (match v with
   | .numbers _ _ _ xs => xs.map ArrayToken.item
   | .chars _ xs => xs.map (fun u => ArrayToken.item (realPart u.toNat))
   | .cells _ xs => signatures strict xs) ++ [.closeArray]

def signatures (strict : Bool) : List Value → List ArrayToken
  | [] => []
  | x :: xs => signature strict x ++ signatures strict xs
end

def containsNaN (ts : List ArrayToken) : Bool :=
  ts.any (fun t => match t with
    | .item (a,b) => a == .nan || b == .nan
    | _ => false)

def isequaln (a b : Value) : Bool := signature false a == signature false b
def isequal (a b : Value) : Bool := !containsNaN (signature false a) && isequaln a b
def sameValues (a b : Value) : Bool := signature true a == signature true b
/-- Scalar-result strcmp. A scalar cell may wrap one character vector.
The original cell still participates intact in snapshot equality. -/
def strcmp (a : Value) (s : String) : Bool :=
  match a with
  | .cells ds [v] => arraySize ds == [1,1] && sameValues v (chars s)
  | _ => sameValues a (chars s)

def cellRow (xs : List Value) : Value := .cells [1,xs.length] xs
abbrev Args := List (String × Value)
def serialize (args : Args) : Value := cellRow (args.flatMap (fun kv => [chars kv.1, kv.2]))

def pairs : List Value → List (Value × Value)
  | a :: b :: rest => (a,b) :: pairs rest
  | _ => []

mutual
def depth (v : Value) : Nat :=
  match v with
  | .cells _ xs => listDepth xs + 1
  | _ => 0

def listDepth : List Value → Nat
  | [] => 0
  | x :: rest => max (depth x) (listDepth rest)
end

def lookupArgs (name : String) : Nat → Value → Value
  | k+1, .cells _ xs =>
    let entries := pairs xs
    match entries.find? (fun kv => sameValues kv.1 (chars name)) with
    | some kv => kv.2
    | none =>
      match entries.find? (fun kv => sameValues kv.1 (chars "defaults")) with
      | some kv => lookupArgs name k kv.2
      | none => missing
  | _, _ => missing

def getVar (name : String) (args : Value) : Value := lookupArgs name (depth args) args

def intPart (x : Sample) : Option Int :=
  match x with
  | (.finite r, .finite i) => if i = 0 ∧ r.den = 1 then some r.num else none
  | _ => none

def scalarInteger (logicalOK : Bool) (v : Value) : Option Int :=
  match v with
  | .numbers cls ds false [x] =>
    if arraySize ds == [1,1] && (logicalOK || cls != .logical) then intPart x else none
  | _ => none

def positiveScalar (v : Value) : Option Int :=
  (scalarInteger true v).filter (fun i => i > 0)

def intVector (logicalOK : Bool) (v : Value) : Option (List Int) :=
  match v with
  | .numbers cls ds false xs =>
    if (logicalOK || cls != .logical) &&
        (arraySize ds == [1,xs.length] || arraySize ds == [xs.length,1]) then
      xs.mapM intPart
    else none
  | _ => none

def floatingEnabled (v : Value) : Bool := strcmp v "on" || isequal v (number 1)
def customEnabled (v : Value) : Bool := isequal v (number 2) || strcmp v "custom"

theorem numeric_equality :
    isequal (chars "A") (number 65) ∧
    isequal (.numbers .single [1,1] true [realPart 1]) (number 1) ∧
    isequaln missing missing ∧ isequal missing missing = false ∧
    isequal (chars "😀") (vector [55357,56832]) ∧
    sameValues (.numbers .double [1,1] true [realPart 2]) (number 2) ∧
    sameValues (vector [1]) (number 1) := by decide

theorem recursive_snapshot_classes :
    let a := cellRow [cellRow [number 1, missing]]
    let b := cellRow [cellRow [.numbers .logical [1,1] false [realPart 1], missing]]
    isequaln a b ∧ sameValues a b = false ∧
    sameValues (.cells [0,2] []) (.cells [2,0] []) = false ∧
    sameValues (.numbers .int8 [0,0] false []) (.numbers .int8 [0,2] false []) = false := by decide

theorem defaults_first :
    let d := serialize [("defaults", serialize [("a", number 4)])]
    let k := serialize [("defaults", d), ("defaults", serialize [("a", number 9)])]
    getVar "a" k = number 4 ∧ getVar "defaults" k = d ∧ getVar "b" k = missing ∧
    getVar "a" (serialize [("defaults", d), ("a", number 7), ("a", number 8)]) = number 7 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/- Cache inputs are the evaluated callback arguments, including their literal
defaults cell. Hashing and reevaluation are host functions. A hash match alone
can never authorize reuse. -/
def parentDefaults : Args :=
  [("drawing_revision", number 3), ("drawing_version", number 2),
   ("n_inputs", number 1), ("FFTSize", chars "5"), ("input_bit_width", number 18),
   ("bin_pt_in", number 17), ("floating_point", chars "off"), ("float_type", chars "single"),
   ("exp_width", number 8), ("frac_width", number 24), ("add_latency", number 1),
   ("mult_latency", number 2), ("bram_latency", number 2), ("conv_latency", number 2),
   ("async", chars "off")]

def callbackNames : List String :=
  ["n_inputs", "FFTSize", "input_bit_width", "bin_pt_in", "floating_point", "float_type",
   "exp_width", "frac_width", "add_latency", "mult_latency", "bram_latency", "conv_latency", "async"]

def callback (read : String → Value) : Args := callbackNames.map (fun k => (k, read k))
def withDefaults (defaults args : Args) : Args := ("defaults", serialize defaults) :: args

def childDefaults (kind : String) : Args :=
  match kind with
  | "bus_create" => [("inputNum", number 2)]
  | "bus_expand" =>
    [("mode", chars "divisions of equal size"), ("outputNum", number 2), ("outputWidth", number 8),
     ("outputBinaryPt", number 7), ("outputArithmeticType", number 1), ("outputToWorkspace", chars "off"),
     ("variablePrefix", chars "out"), ("outputToModelAsWell", chars "off"),
     ("block_version", number 1), ("draw_version", number 3)]
  | "munge" =>
    [("divisions", number 4), ("div_size", vector [32,0,16,16]), ("order", vector [3,0,1,2]),
     ("arith_type_out", chars "Unsigned"), ("bin_pt_out", number 0), ("draw_version", number 3)]
  | "bus_negate" =>
    [("drawing_revision", number 4), ("n_bits_in", vector [8,8,8]), ("bin_pt_in", number 8),
     ("cmplx", chars "off"), ("floating_point", chars "off"), ("float_type", chars "single"),
     ("exp_width", number 8), ("frac_width", number 24), ("n_vectors", number 1),
     ("overflow", number 1), ("misc", chars "off"), ("csp_latency", number 2)]
  | _ => []

structure Saved where
  state : Option Nat := none
  version : Value := missing
  snapshot : Value := missing
  fields : Option Args := none
  persistent : Bool := false

structure Host where
  hashcell : Value → Nat
  library : Bool := false
  /-- None for unevaluated or empty source text. Some none is an evaluation failure. -/
  probe : String → Option (Option Value) := fun _ => none

def emptyCheck (h : Host) (args : Args) : Bool :=
  args.all (fun kv =>
    !emptyValue kv.2 ||
    match h.probe kv.1 with
    | none => true
    | some none => false
    | some (some v) => emptyValue v)

def snapshotHit (h : Host) (old : Saved) (key : Value) : Bool :=
  isequal old.version (number 3) && old.state == some (h.hashcell key) &&
  sameValues old.snapshot key

def fieldMatch (typed : Bool) (old args : Args) : Bool :=
  old.length == args.length && args.all (fun kv =>
    match old.lookup kv.1 with
    | none => false
    | some prev => (!typed || classOf prev == classOf kv.2) && isequaln prev kv.2)

def sameState (h : Host) (old : Saved) (args : Args) (exactFields : Bool) : Option Bool :=
  if !emptyCheck h args then none else
  some (snapshotHit h old (serialize args) &&
        (!exactFields || old.fields.any (fun fs => fieldMatch true fs args)))

def setFields (args : Args) : Args :=
  args.foldl (fun fs kv => kv :: fs.filter (fun x => x.1 != kv.1)) []

def saveState (h : Host) (key : Value) (args : Args) : Saved :=
  let fields := some (setFields args)
  if h.library then { fields, persistent := true }
  else { state := some (h.hashcell key), version := number 3, snapshot := key, fields, persistent := true }

def beginRedraw (old : Saved) : Saved := { old with state := none }

inductive SaveAction where
  | unchanged
  | failed
  | wrote (data : Saved)

/-- Ordinary calls always write. The separate-key variant can skip a persistent
write after comparing the old structure, rechecking the key and field classes. -/
def saveSeparate (h : Host) (old : Saved) (key args : Args) : SaveAction :=
  let data := saveState h (serialize key) args
  if old.persistent && old.state == data.state && isequaln old.version data.version &&
      isequaln old.snapshot data.snapshot && old.fields.any (fun fs => fieldMatch false fs (setFields args)) then
    match sameState h old key false with
    | none => .failed
    | some hit =>
      if hit && args.all (fun kv =>
          (old.fields.bind (fun fs => fs.lookup kv.1)).any (fun x => classOf x == classOf kv.2)) then
        .unchanged else .wrote data
  else .wrote data

theorem cache_requires_snapshot (h : Host) (s : Saved) (k : Value)
    (hit : snapshotHit h s k = true) :
    isequal s.version (number 3) = true ∧ s.state = some (h.hashcell k) ∧
      sameValues s.snapshot k = true := by
  simpa [snapshotHit, and_assoc] using hit

theorem redraw_invalidates (h : Host) (s : Saved) (k : Value) :
    snapshotHit h (beginRedraw s) k = false := by simp [snapshotHit, beginRedraw]

theorem save_snapshot (h : Host) (key : Value) (args : Args) (hl : h.library = false) :
    (saveState h key args).state = some (h.hashcell key) ∧
    (saveState h key args).snapshot = key ∧ (saveState h key args).version = number 3 ∧
    (saveState h key args).persistent = true := by simp [saveState, hl]

theorem library_no_hit (h : Host) (key : Value) (args : Args) (hl : h.library = true) :
    snapshotHit h (saveState h key args) key = false := by simp [saveState, hl, snapshotHit]

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | unlinked (kind : String)
  | implicitLink (ancestor kind : String)
  | unknown

structure Existing where
  handle : Nat
  parent : String
  name : String
  link : Link

def builtin (kind : String) : String :=
  if kind == "SubSystem" || kind == "S-Function" then "" else "built-in/" ++ kind

def origin (l : Link) : String :=
  match l with
  | .inactive s | .resolved s => s
  | .unlinked k => builtin k
  | .implicitLink s k => if s == "" then builtin k else s
  | .unknown => ""

inductive Reuse where
  | add (path : String) (args : Parameters)
  | keep (handle : Nat) (args : Parameters)
  | replace (handle : Nat) (path : String) (args : Parameters)
  | ambiguous

def reuseBlock (parent name ref : String) (args : Parameters) (found : List Existing) (force : Bool) : Reuse :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  let direct := (found.filter (fun b => b.parent == parent && b.name == name)).eraseDupsBy
    (fun x y => x.handle == y.handle)
  match direct with
  | [] => .add path args
  | [x] =>
    if ((origin x.link).replace "\n" " ").toLower == ref.toLower || force then
      .keep x.handle args else .replace x.handle path args
  | _ => .ambiguous

def childNames (kind : String) : List String :=
  match kind with
  | "bus_create" => ["inputNum"]
  | "bus_expand" => ["mode", "outputNum", "outputWidth", "outputBinaryPt", "outputArithmeticType",
      "show_format", "outputToWorkspace", "variablePrefix", "outputToModelAsWell"]
  | "munge" => ["divisions", "div_size", "order", "arith_type_out", "bin_pt_out"]
  | "bus_negate" => ["n_bits_in", "bin_pt_in", "floating_point", "float_type", "exp_width",
      "frac_width", "n_vectors", "cmplx", "overflow", "csp_latency", "misc"]
  | _ => []

def evaluated (x : Setting) : Value :=
  match x with
  | .text s => chars s
  | .scalar i => number i
  | .vector xs => vector xs

def childArg (kind name : String) (settings : Parameters) (bp : Value) : Value :=
  let explicitValue := (settings.lookup name).map evaluated
  if kind == "bus_negate" && name == "bin_pt_in" then bp
  else if kind == "bus_negate" && name == "floating_point" then
    number (if explicitValue.any (fun x => strcmp x "on") then 1 else 0)
  else if kind == "bus_negate" && name == "float_type" then
    number (if explicitValue.any (fun x => strcmp x "custom") then 2 else 1)
  else explicitValue.getD (match name with
    | "show_format" => chars "off"
    | "outputToModelAsWell" => chars "on"
    | _ => getVar name (serialize (childDefaults kind)))

/-- set_param changes only supplied fields. Current values have already
been evaluated by the host, so they need no mask conversion. -/
def childValue (kind name : String) (settings : Parameters) (bp : Value) (current : Args) : Value :=
  match settings.lookup name, current.lookup name with
  | none, some v => v
  | _, _ => childArg kind name settings bp

def childArgs (kind : String) (settings : Parameters) (bp : Value) (current : Args := []) : Args :=
  withDefaults (childDefaults kind)
    ((childNames kind).map (fun name => (name, childValue kind name settings bp current)))

def floatFormat (k : Value) : Option (Int × Int) := do
  if customEnabled (getVar "float_type" k) then
    let e ← positiveScalar (getVar "exp_width" k)
    let f ← positiveScalar (getVar "frac_width" k)
    return (e,f)
  else return (8,24)

def validCreate (k : Value) : Bool :=
  (scalarInteger false (getVar "inputNum" k)).any (fun n => n ≥ 0)

def maxBits : Int := 9007199254740992

def broadcast (xs : List Int) (n : Nat) : Option (List Int) :=
  if xs.length = n then some xs
  else if xs.length = 1 then some (List.replicate n xs[0]!) else none

def validDivision (w b a : Int) : Bool :=
  w > 0 && b ≤ w && ([0,1,2,9] : List Int).contains a && (a != 2 || (w == 1 && b == 0))

/-- On the generated routes logging is off. Equal mode checks only the first
descriptor and compares the total using integer division. -/
def expandCheck (k : Value) : Option Bool := do
  let widths ← intVector false (getVar "outputWidth" k)
  let points ← intVector false (getVar "outputBinaryPt" k)
  let kinds ← intVector false (getVar "outputArithmeticType" k)
  if strcmp (getVar "mode" k) "divisions of arbitrary size" then
    let bs ← broadcast points widths.length
    let ar ← broadcast kinds widths.length
    return widths.sum ≤ maxBits && (widths.zip (bs.zip ar)).all
      (fun x => validDivision x.1 x.2.1 x.2.2)
  else
    let n ← scalarInteger false (getVar "outputNum" k)
    let w ← widths.head?
    let b ← points.head?
    let a ← kinds.head?
    return n > 0 && validDivision w b a && n ≤ maxBits / w

def mungeCheck (k : Value) : Option Bool := do
  let d ← scalarInteger true (getVar "divisions" k)
  if d < 1 then return true
  let ws ← intVector true (getVar "div_size" k)
  let order ← intVector true (getVar "order" k)
  let bp ← scalarInteger true (getVar "bin_pt_out" k)
  if !(order.all (fun i => i ≥ 0 && i < d) && ws.all (fun w => w ≥ 0)) then return false
  if ws.length == 1 && ws[0]! > 0 && d > 1024 then return false
  let widths ← broadcast ws d.toNat
  let live := widths.filter (fun w => w != 0)
  let selected := (order.map (fun i => widths[i.toNat]?.getD 0)).filter (fun w => w != 0)
  return !live.isEmpty && live.length ≤ 1024 && widths.sum ≤ maxBits &&
    !selected.isEmpty && selected.length ≤ 1024 && selected.sum ≤ maxBits && bp ≤ selected.sum

def negateCheck (k : Value) : Option Bool := do
  let floating := floatingEnabled (getVar "floating_point" k)
  let widths ← if floating then do
      let n ← positiveScalar (getVar "n_vectors" k)
      let (e,f) ← floatFormat k
      pure (List.replicate n.toNat (e+f))
    else intVector true (getVar "n_bits_in" k)
  if !floating && widths.all (· == 0) then return true
  let points ← if floating then some [0] else intVector true (getVar "bin_pt_in" k)
  let codes ← intVector true (getVar "overflow" k)
  let n := max widths.length points.length
  return codes.all (fun x => 0 ≤ x && x ≤ 2) &&
    (widths.length == n || widths.length == 1) && (points.length == n || points.length == 1) &&
    !codes.isEmpty && n % codes.length == 0

def childValid (kind : String) (key : Value) : Bool :=
  match kind with
  | "bus_create" => validCreate key
  | "bus_expand" => (expandCheck key).getD false
  | "bus_negate" => (negateCheck key).getD false
  | "munge" => (mungeCheck key).getD false
  | _ => false

inductive Decision where
  | wrongMask | invalid | emptyError | hit | draw
  deriving DecidableEq

def childDecision (kind : String) (h : Host) (old : Saved) (maskOK : Bool) (args : Args) : Decision :=
  if !maskOK then .wrongMask else
  if kind != "munge" && !childValid kind (serialize args) then .invalid else
  match sameState h old args (kind == "munge" || kind == "bus_expand") with
  | none => .emptyError
  | some true => .hit
  | some false => if kind == "munge" && !childValid kind (serialize args) then .invalid else .draw

theorem validation_precedes_child_hit (kind : String) (h : Host) (old : Saved) (args : Args)
    (early : kind ≠ "munge") (bad : childValid kind (serialize args) = false) :
    childDecision kind h old true args = .invalid := by simp [childDecision, early, bad]

theorem munge_cache_first (h : Host) (old : Saved) (args : Args)
    (hit : sameState h old args true = some true) :
    childDecision "munge" h old true args = .hit := by simp [childDecision, hit]

/-- Host observations indexed by full child path. Added or replaced children
start without the previous instance's cache. -/
structure Site where
  host : Host
  saved : Saved
  maskOK : Bool
  found : List Existing
  force : Bool
  previous : Network
  /-- A live mask observation takes precedence over the last saved fields. -/
  current : Option Args := none

abbrev Sites := String → Site

def planReuse (whereAt : String) (site : Site) (d : Drawing) (ps : Bindings) : List (String × Reuse) :=
  d.nodes.map (fun node => (node.1, reuseBlock whereAt node.1 node.2
    ((ps.lookup node.1).getD []) site.found site.force))

def kindOf (name : String) : String :=
  match name with
  | "munge_in" | "munge_out" => "munge"
  | "bus_expand" | "split" | "debus" => "bus_expand"
  | "bus_create" | "join" | "bussify" => "bus_create"
  | "negate" => "bus_negate"
  | _ => ""

structure Update where
  path : String
  decision : Decision
  saved : Saved
  retained : Option Network

def childStep (sites : Sites) (bp : Value) (parent : String) (ps : Bindings)
    (actions : List (String × Reuse)) (name : String) : Update :=
  let path := parent ++ "/" ++ name
  let site := sites path
  let kind := kindOf name
  let (old, current) := match actions.lookup name with
    | some (.keep _ _) => (site.saved, site.current.getD (site.saved.fields.getD []))
    | _ => (({} : Saved), [])
  let args := childArgs kind ((ps.lookup name).getD []) bp current
  match childDecision kind site.host old site.maskOK args with
  | .hit => ⟨path, .hit, old, some site.previous⟩
  | .draw => ⟨path, .draw, saveState site.host (serialize args) args, none⟩
  | reason => ⟨path, reason, old, none⟩

def visit : Nat → Sites → Value → String → Network → List Update
  | 0, _, _, _, _ => []
  | fuel+1, sites, bp, parent, .scope d ps children =>
    let actions := planReuse parent (sites parent) d ps
    if actions.any (fun a => match a.2 with | .ambiguous => true | _ => false) then
      [⟨parent, .invalid, (sites parent).saved, none⟩]
    else children.flatMap (fun child =>
      let step := childStep sites bp parent ps actions child.1
      step :: if step.decision = .draw then visit fuel sites bp step.path child.2 else [])

def successful (u : Update) : Bool := decide (u.decision = .draw ∨ u.decision = .hit)

/-- Nonempty all-zero comparisons also satisfy a MATLAB if-condition. -/
def zeroLanes (v : Value) : Bool :=
  match v with
  | .numbers _ _ _ xs => !xs.isEmpty && xs.all (· == realPart 0)
  | .chars _ xs => !xs.isEmpty && xs.all (· == 0)
  | _ => false

def validateParent (k : Value) : Except String Raw := do
  let count := getVar "n_inputs" k
  if zeroLanes count then return maskDefaults
  let floating := floatingEnabled (getVar "floating_point" k)
  let custom := floating && customEnabled (getVar "float_type" k)
  let (w,e,f) ← if floating then do
      let some (e,f) := floatFormat k | throw "float format"
      pure (e+f,e,f)
    else do
      let some w := positiveScalar (getVar "input_bit_width" k) | throw "input_bit_width"
      pure (w,8,24)
  let some n := positiveScalar count | throw "n_inputs"
  return { nInputs := n, inputBitWidth := w, floating, floatType := if custom then 2 else 1,
           expWidth := e, fracWidth := f, async := strcmp (getVar "async" k) "on" }

/-- Resolve the expressions evaluated in the generated blocks. Keep the
original typed arguments in the cache and in the negate callback. -/
def resolveExpressions (p : Raw) (k : Value) : Option Raw := do
  if p.nInputs = 0 then return p
  let fft := getVar "FFTSize" k
  let size ← if sameValues fft (chars "5") then some 5 else scalarInteger true fft
  let add ← scalarInteger true (getVar "add_latency" k)
  let mul ← scalarInteger true (getVar "mult_latency" k)
  let bram ← scalarInteger true (getVar "bram_latency" k)
  let conv ← scalarInteger true (getVar "conv_latency" k)
  let points ← if p.floating then some [0] else intVector true (getVar "bin_pt_in" k)
  return { p with fftSize := size, binPts := points, addLatency := add, multLatency := mul,
                  bramLatency := bram, convLatency := conv }

inductive Initialization where
  | stopped (reason : String) (cache : Saved)
  | cached (net : Network)
  | finished (raw : Raw) (plan : Network) (updates : List Update) (cache : Saved)

def redraw (sites : Sites) (parent : String) (args : Args) (p : Raw) : Initialization :=
  let site := sites parent
  let invalidated := beginRedraw site.saved
  let k := serialize args
  match resolveExpressions p k with
  | none => .stopped "unresolved expression" invalidated
  | some raw =>
    if raw.nInputs = 0 then
      .finished raw (generatedNetwork raw) [] (saveState site.host k args)
    else if Resolved raw then
      let plan := generatedNetwork raw
      let updates := visit 3 sites (getVar "bin_pt_in" k) parent plan
      if updates.all successful then .finished raw plan updates (saveState site.host k args)
      else .stopped "child" invalidated
    else .stopped "outside runnable domain" invalidated

def initializeDrawing (sites : Sites) (parent : String) (varargin : Args) : Initialization :=
  let site := sites parent
  let args := withDefaults parentDefaults varargin
  match sameState site.host site.saved args false with
  | none => .stopped "empty parameter" site.saved
  | some true => .cached site.previous
  | some false =>
    if !site.maskOK then .stopped "wrong mask type" site.saved else
    match validateParent (serialize args) with
    | .error reason => .stopped reason site.saved
    | .ok p => redraw sites parent args p

def initializeCallback (sites : Sites) (parent : String) (read : String → Value) : Initialization :=
  initializeDrawing sites parent (callback read)

theorem initialization_priority (sites : Sites) (parent : String) (args : Args)
    (hit : sameState (sites parent).host (sites parent).saved
      (withDefaults parentDefaults args) false = some true) :
    initializeDrawing sites parent args = .cached (sites parent).previous := by
  simp [initializeDrawing, hit]

theorem invalid_parent_preserves_cache (sites : Sites) (parent : String) (args : Args) (reason : String)
    (miss : sameState (sites parent).host (sites parent).saved
      (withDefaults parentDefaults args) false = some false)
    (ok : (sites parent).maskOK = true)
    (bad : validateParent (serialize (withDefaults parentDefaults args)) = .error reason) :
    initializeDrawing sites parent args = .stopped reason (sites parent).saved := by
  simp [initializeDrawing, miss, ok, bad]

theorem empty_callback (sites : Sites) (parent : String) (args : Args)
    (miss : sameState (sites parent).host (sites parent).saved (withDefaults parentDefaults args) false = some false)
    (ok : (sites parent).maskOK = true)
    (hz : zeroLanes (getVar "n_inputs" (serialize (withDefaults parentDefaults args))) = true) :
    let key := withDefaults parentDefaults args
    initializeDrawing sites parent args =
      .finished maskDefaults (.scope ⟨[], []⟩ [] []) [] (saveState (sites parent).host (serialize key) key) := by
  have hv : validateParent (serialize (withDefaults parentDefaults args)) = .ok maskDefaults := by
    simp [validateParent, hz]
    rfl
  simp only [initializeDrawing, miss, ok, hv]
  rfl

theorem floating_packed_fields (c : Config) (hf : c.raw.floating = true) :
    let w := effectiveExp c.raw + effectiveFrac c.raw
    (c.widthTail + 1 : Int) = w ∧
    (mungeArgs c.lanes (componentWidth c.raw) false).lookup "div_size" =
      some (.vector (List.replicate (2*c.lanes) w)) ∧
    (mungeArgs c.lanes (componentWidth c.raw) true).lookup "div_size" =
      some (.vector (List.replicate (2*c.lanes) w)) ∧
    (negateArgs c.raw).lookup "n_bits_in" = some (.vector (List.replicate c.lanes w)) ∧
    (negateArgs c.raw).lookup "n_vectors" = some (.scalar c.raw.nInputs) ∧
    (parentParams c.raw).lookup "bus_expand" =
      some [("mode", .text "divisions of equal size"), ("outputNum", .scalar 2),
        ("outputWidth", .scalar (w*c.raw.nInputs)), ("outputBinaryPt", .scalar 0),
        ("outputArithmeticType", .scalar 0)] := by
  have hw : componentWidth c.raw = effectiveExp c.raw + effectiveFrac c.raw := by simp [componentWidth, hf]
  rw [c.width_exact, hw]
  refine ⟨rfl,rfl,rfl,?_,rfl,?_⟩
  · change some (Setting.vector (List.replicate c.lanes (componentWidth c.raw))) = _
    rw [hw]
  · unfold parentParams
    rw [hw]
    rfl

theorem conversion_clock_contract (c : Config) (h : History c) (k : Nat) :
    (c.total : Int) = c.raw.bramLatency + (c.raw.multLatency + c.raw.convLatency + c.raw.addLatency) ∧
    (negateArgs c.raw).lookup "csp_latency" = some (.scalar (1 + c.raw.convLatency)) ∧
    execute c h (k+c.total) = deliveredCycle c h k :=
  ⟨c.total_exact, rfl, execute_delivery c h k⟩

theorem single_ignores_fixed_width :
    let p := { initializerDefaults with floating := true }
    p.inputBitWidth = 18 ∧ componentWidth p = 32 ∧ Resolved p ∧ totalRaw p = 7 := by decide

theorem custom_ignores_fixed_width :
    let p := { initializerDefaults with floating := true, floatType := 2, inputBitWidth := -1, expWidth := 5, fracWidth := 11 }
    componentWidth p = 16 ∧ Resolved p ∧
      ¬ Resolved { p with expWidth := 0 } ∧ ¬ Resolved { p with fracWidth := 0 } := by decide

/- Exact helper transition equations. -/

theorem utf16_exact (s : String) :
    utf16 s = (
      s.toList.flatMap (fun c =>
        let n := c.toNat
        if n < 65536 then [UInt16.ofNat n] else
        [UInt16.ofNat (55296 + (n - 65536) / 1024), UInt16.ofNat (56320 + (n - 65536) % 1024)]) : List UInt16) := by rfl

theorem arraySize_exact (ds : List Nat) :
    arraySize ds = (
      ds.take 2 ++ (((ds.drop 2).reverse.dropWhile (· == 1)).reverse) : List Nat) := by rfl

theorem dimensions_exact (v : Value) :
    dimensions v = (
      match v with
      | .numbers _ ds _ _ | .chars ds _ | .cells ds _ => arraySize ds : List Nat) := by rfl

theorem emptyValue_exact (v : Value) :
    emptyValue v = ((dimensions v).contains 0 : Bool) := by rfl

theorem chars_exact (s : String) :
    chars s = (
      let units := utf16 s
      .chars (if units.isEmpty then [0,0] else [1,units.length]) units : Value) := by rfl

theorem realPart_exact (i : Int) :
    realPart i = ((.finite i, .finite 0) : Sample) := by rfl

theorem vector_exact (xs : List Int) :
    vector xs = (
      .numbers .double [1,xs.length] false (xs.map realPart) : Value) := by rfl

theorem number_exact (i : Int) :
    number i = (vector [i] : Value) := by rfl

theorem missing_exact :
    missing = (.numbers .double [1,1] false [(.nan, .finite 0)] : Value) := by rfl

theorem classOf_exact (v : Value) :
    classOf v = (
      match v with
      | .numbers cls _ _ _ => .numeric cls
      | .chars _ _ => .character
      | .cells _ _ => .cell : ClassTag) := by rfl

theorem signature_exact (strict : Bool) (v : Value) :
    signature strict v = (
      let tag := if strict || classOf v == .cell then some (classOf v) else none
      .startArray (dimensions v) tag ::
      (match v with
       | .numbers _ _ _ xs => xs.map ArrayToken.item
       | .chars _ xs => xs.map (fun u => ArrayToken.item (realPart u.toNat))
       | .cells _ xs => signatures strict xs) ++ [.closeArray] : List ArrayToken) := by cases v <;> rfl

theorem containsNaN_exact (ts : List ArrayToken) :
    containsNaN ts = (
      ts.any (fun t => match t with
        | .item (a,b) => a == .nan || b == .nan
        | _ => false) : Bool) := by rfl

theorem isequaln_exact (a b : Value) :
    isequaln a b = (signature false a == signature false b : Bool) := by rfl

theorem isequal_exact (a b : Value) :
    isequal a b = (!containsNaN (signature false a) && isequaln a b : Bool) := by rfl

theorem sameValues_exact (a b : Value) :
    sameValues a b = (signature true a == signature true b : Bool) := by rfl

theorem strcmp_exact (a : Value) (s : String) :
    strcmp a s = (
      match a with
      | .cells ds [v] => arraySize ds == [1,1] && sameValues v (chars s)
      | _ => sameValues a (chars s) : Bool) := by rfl

theorem cellRow_exact (xs : List Value) :
    cellRow xs = (.cells [1,xs.length] xs : Value) := by rfl

theorem serialize_exact (args : Args) :
    serialize args = (cellRow (args.flatMap (fun kv => [chars kv.1, kv.2])) : Value) := by rfl

theorem depth_exact (v : Value) :
    depth v = (
      match v with
      | .cells _ xs => listDepth xs + 1
      | _ => 0 : Nat) := by cases v <;> rfl

theorem getVar_exact (name : String) (args : Value) :
    getVar name args = (lookupArgs name (depth args) args : Value) := by rfl

theorem intPart_exact (x : Sample) :
    intPart x = (
      match x with
      | (.finite r, .finite i) => if i = 0 ∧ r.den = 1 then some r.num else none
      | _ => none : Option Int) := by rfl

theorem scalarInteger_exact (logicalOK : Bool) (v : Value) :
    scalarInteger logicalOK v = (
      match v with
      | .numbers cls ds false [x] =>
        if arraySize ds == [1,1] && (logicalOK || cls != .logical) then intPart x else none
      | _ => none : Option Int) := by rfl

theorem positiveScalar_exact (v : Value) :
    positiveScalar v = (
      (scalarInteger true v).filter (fun i => i > 0) : Option Int) := by rfl

theorem intVector_exact (logicalOK : Bool) (v : Value) :
    intVector logicalOK v = (
      match v with
      | .numbers cls ds false xs =>
        if (logicalOK || cls != .logical) &&
            (arraySize ds == [1,xs.length] || arraySize ds == [xs.length,1]) then
          xs.mapM intPart
        else none
      | _ => none : Option (List Int)) := by rfl

theorem floatingEnabled_exact (v : Value) :
    floatingEnabled v = (strcmp v "on" || isequal v (number 1) : Bool) := by rfl

theorem customEnabled_exact (v : Value) :
    customEnabled v = (isequal v (number 2) || strcmp v "custom" : Bool) := by rfl

theorem parentDefaults_exact :
    parentDefaults = (
      [("drawing_revision", number 3), ("drawing_version", number 2),
       ("n_inputs", number 1), ("FFTSize", chars "5"), ("input_bit_width", number 18),
       ("bin_pt_in", number 17), ("floating_point", chars "off"), ("float_type", chars "single"),
       ("exp_width", number 8), ("frac_width", number 24), ("add_latency", number 1),
       ("mult_latency", number 2), ("bram_latency", number 2), ("conv_latency", number 2),
       ("async", chars "off")] : Args) := by rfl

theorem callbackNames_exact :
    callbackNames = (
      ["n_inputs", "FFTSize", "input_bit_width", "bin_pt_in", "floating_point", "float_type",
       "exp_width", "frac_width", "add_latency", "mult_latency", "bram_latency", "conv_latency", "async"] : List String) := by rfl

theorem callback_exact (read : String → Value) :
    callback read = (callbackNames.map (fun k => (k, read k)) : Args) := by rfl

theorem withDefaults_exact (defaults args : Args) :
    withDefaults defaults args = (("defaults", serialize defaults) :: args : Args) := by rfl

theorem childDefaults_exact (kind : String) :
    childDefaults kind = (
      match kind with
      | "bus_create" => [("inputNum", number 2)]
      | "bus_expand" =>
        [("mode", chars "divisions of equal size"), ("outputNum", number 2), ("outputWidth", number 8),
         ("outputBinaryPt", number 7), ("outputArithmeticType", number 1), ("outputToWorkspace", chars "off"),
         ("variablePrefix", chars "out"), ("outputToModelAsWell", chars "off"),
         ("block_version", number 1), ("draw_version", number 3)]
      | "munge" =>
        [("divisions", number 4), ("div_size", vector [32,0,16,16]), ("order", vector [3,0,1,2]),
         ("arith_type_out", chars "Unsigned"), ("bin_pt_out", number 0), ("draw_version", number 3)]
      | "bus_negate" =>
        [("drawing_revision", number 4), ("n_bits_in", vector [8,8,8]), ("bin_pt_in", number 8),
         ("cmplx", chars "off"), ("floating_point", chars "off"), ("float_type", chars "single"),
         ("exp_width", number 8), ("frac_width", number 24), ("n_vectors", number 1),
         ("overflow", number 1), ("misc", chars "off"), ("csp_latency", number 2)]
      | _ => [] : Args) := by rfl

theorem emptyCheck_exact (h : Host) (args : Args) :
    emptyCheck h args = (
      args.all (fun kv =>
        !emptyValue kv.2 ||
        match h.probe kv.1 with
        | none => true
        | some none => false
        | some (some v) => emptyValue v) : Bool) := by rfl

theorem snapshotHit_exact (h : Host) (old : Saved) (key : Value) :
    snapshotHit h old key = (
      isequal old.version (number 3) && old.state == some (h.hashcell key) &&
      sameValues old.snapshot key : Bool) := by rfl

theorem fieldMatch_exact (typed : Bool) (old args : Args) :
    fieldMatch typed old args = (
      old.length == args.length && args.all (fun kv =>
        match old.lookup kv.1 with
        | none => false
        | some prev => (!typed || classOf prev == classOf kv.2) && isequaln prev kv.2) : Bool) := by rfl

theorem sameState_exact (h : Host) (old : Saved) (args : Args) (exactFields : Bool) :
    sameState h old args exactFields = (
      if !emptyCheck h args then none else
      some (snapshotHit h old (serialize args) &&
            (!exactFields || old.fields.any (fun fs => fieldMatch true fs args))) : Option Bool) := by rfl

theorem setFields_exact (args : Args) :
    setFields args = (
      args.foldl (fun fs kv => kv :: fs.filter (fun x => x.1 != kv.1)) [] : Args) := by rfl

theorem saveState_exact (h : Host) (key : Value) (args : Args) :
    saveState h key args = (
      let fields := some (setFields args)
      if h.library then { fields, persistent := true }
      else { state := some (h.hashcell key), version := number 3, snapshot := key, fields, persistent := true } : Saved) := by rfl

theorem beginRedraw_exact (old : Saved) :
    beginRedraw old = ({ old with state := none } : Saved) := by rfl

theorem saveSeparate_exact (h : Host) (old : Saved) (key args : Args) :
    saveSeparate h old key args = (
      let data := saveState h (serialize key) args
      if old.persistent && old.state == data.state && isequaln old.version data.version &&
          isequaln old.snapshot data.snapshot && old.fields.any (fun fs => fieldMatch false fs (setFields args)) then
        match sameState h old key false with
        | none => .failed
        | some hit =>
          if hit && args.all (fun kv =>
              (old.fields.bind (fun fs => fs.lookup kv.1)).any (fun x => classOf x == classOf kv.2)) then
            .unchanged else .wrote data
      else .wrote data : SaveAction) := by rfl

theorem builtin_exact (kind : String) :
    builtin kind = (
      if kind == "SubSystem" || kind == "S-Function" then "" else "built-in/" ++ kind : String) := by rfl

theorem origin_exact (l : Link) :
    origin l = (
      match l with
      | .inactive s | .resolved s => s
      | .unlinked k => builtin k
      | .implicitLink s k => if s == "" then builtin k else s
      | .unknown => "" : String) := by rfl

theorem reuseBlock_exact (parent name ref : String) (args : Parameters) (found : List Existing) (force : Bool) :
    reuseBlock parent name ref args found force = (
      let path := parent ++ "/" ++ name.replace "/" "//"
      let direct := (found.filter (fun b => b.parent == parent && b.name == name)).eraseDupsBy
        (fun x y => x.handle == y.handle)
      match direct with
      | [] => .add path args
      | [x] =>
        if ((origin x.link).replace "\n" " ").toLower == ref.toLower || force then
          .keep x.handle args else .replace x.handle path args
      | _ => .ambiguous : Reuse) := by rfl

theorem childNames_exact (kind : String) :
    childNames kind = (
      match kind with
      | "bus_create" => ["inputNum"]
      | "bus_expand" => ["mode", "outputNum", "outputWidth", "outputBinaryPt", "outputArithmeticType",
          "show_format", "outputToWorkspace", "variablePrefix", "outputToModelAsWell"]
      | "munge" => ["divisions", "div_size", "order", "arith_type_out", "bin_pt_out"]
      | "bus_negate" => ["n_bits_in", "bin_pt_in", "floating_point", "float_type", "exp_width",
          "frac_width", "n_vectors", "cmplx", "overflow", "csp_latency", "misc"]
      | _ => [] : List String) := by rfl

theorem evaluated_exact (x : Setting) :
    evaluated x = (
      match x with
      | .text s => chars s
      | .scalar i => number i
      | .vector xs => vector xs : Value) := by rfl

theorem childArg_exact (kind name : String) (settings : Parameters) (bp : Value) :
    childArg kind name settings bp = (
      let explicitValue := (settings.lookup name).map evaluated
      if kind == "bus_negate" && name == "bin_pt_in" then bp
      else if kind == "bus_negate" && name == "floating_point" then
        number (if explicitValue.any (fun x => strcmp x "on") then 1 else 0)
      else if kind == "bus_negate" && name == "float_type" then
        number (if explicitValue.any (fun x => strcmp x "custom") then 2 else 1)
      else explicitValue.getD (match name with
        | "show_format" => chars "off"
        | "outputToModelAsWell" => chars "on"
        | _ => getVar name (serialize (childDefaults kind))) : Value) := by rfl

theorem omitted_child_value (kind name : String) (settings : Parameters) (bp : Value)
    (current : Args) (v : Value) (absent : settings.lookup name = none)
    (present : current.lookup name = some v) :
    childValue kind name settings bp current = v := by simp [childValue, absent, present]

theorem supplied_child_value (kind name : String) (settings : Parameters) (bp : Value)
    (current : Args) (v : Setting) (present : settings.lookup name = some v) :
    childValue kind name settings bp current = childArg kind name settings bp := by
  simp [childValue, present]

theorem childArgs_exact (kind : String) (settings : Parameters) (bp : Value) (current : Args) :
    childArgs kind settings bp current = (
      withDefaults (childDefaults kind)
        ((childNames kind).map (fun name => (name, childValue kind name settings bp current))) : Args) := by rfl

theorem floatFormat_exact (k : Value) :
    floatFormat k = (do
      if customEnabled (getVar "float_type" k) then
        let e ← positiveScalar (getVar "exp_width" k)
        let f ← positiveScalar (getVar "frac_width" k)
        return (e,f)
      else return (8,24) : Option (Int × Int)) := by rfl

theorem validCreate_exact (k : Value) :
    validCreate k = (
      (scalarInteger false (getVar "inputNum" k)).any (fun n => n ≥ 0) : Bool) := by rfl

theorem maxBits_exact :
    maxBits = (9007199254740992 : Int) := by rfl

theorem broadcast_exact (xs : List Int) (n : Nat) :
    broadcast xs n = (
      if xs.length = n then some xs
      else if xs.length = 1 then some (List.replicate n xs[0]!) else none : Option (List Int)) := by rfl

theorem validDivision_exact (w b a : Int) :
    validDivision w b a = (
      w > 0 && b ≤ w && ([0,1,2,9] : List Int).contains a && (a != 2 || (w == 1 && b == 0)) : Bool) := by rfl

theorem expandCheck_exact (k : Value) :
    expandCheck k = (do
      let widths ← intVector false (getVar "outputWidth" k)
      let points ← intVector false (getVar "outputBinaryPt" k)
      let kinds ← intVector false (getVar "outputArithmeticType" k)
      if strcmp (getVar "mode" k) "divisions of arbitrary size" then
        let bs ← broadcast points widths.length
        let ar ← broadcast kinds widths.length
        return widths.sum ≤ maxBits && (widths.zip (bs.zip ar)).all
          (fun x => validDivision x.1 x.2.1 x.2.2)
      else
        let n ← scalarInteger false (getVar "outputNum" k)
        let w ← widths.head?
        let b ← points.head?
        let a ← kinds.head?
        return n > 0 && validDivision w b a && n ≤ maxBits / w : Option Bool) := by rfl

theorem mungeCheck_exact (k : Value) :
    mungeCheck k = (do
      let d ← scalarInteger true (getVar "divisions" k)
      if d < 1 then return true
      let ws ← intVector true (getVar "div_size" k)
      let order ← intVector true (getVar "order" k)
      let bp ← scalarInteger true (getVar "bin_pt_out" k)
      if !(order.all (fun i => i ≥ 0 && i < d) && ws.all (fun w => w ≥ 0)) then return false
      if ws.length == 1 && ws[0]! > 0 && d > 1024 then return false
      let widths ← broadcast ws d.toNat
      let live := widths.filter (fun w => w != 0)
      let selected := (order.map (fun i => widths[i.toNat]?.getD 0)).filter (fun w => w != 0)
      return !live.isEmpty && live.length ≤ 1024 && widths.sum ≤ maxBits &&
        !selected.isEmpty && selected.length ≤ 1024 && selected.sum ≤ maxBits && bp ≤ selected.sum : Option Bool) := by rfl

theorem negateCheck_exact (k : Value) :
    negateCheck k = (do
      let floating := floatingEnabled (getVar "floating_point" k)
      let widths ← if floating then do
          let n ← positiveScalar (getVar "n_vectors" k)
          let (e,f) ← floatFormat k
          pure (List.replicate n.toNat (e+f))
        else intVector true (getVar "n_bits_in" k)
      if !floating && widths.all (· == 0) then return true
      let points ← if floating then some [0] else intVector true (getVar "bin_pt_in" k)
      let codes ← intVector true (getVar "overflow" k)
      let n := max widths.length points.length
      return codes.all (fun x => 0 ≤ x && x ≤ 2) &&
        (widths.length == n || widths.length == 1) && (points.length == n || points.length == 1) &&
        !codes.isEmpty && n % codes.length == 0 : Option Bool) := by rfl

theorem childValid_exact (kind : String) (key : Value) :
    childValid kind key = (
      match kind with
      | "bus_create" => validCreate key
      | "bus_expand" => (expandCheck key).getD false
      | "bus_negate" => (negateCheck key).getD false
      | "munge" => (mungeCheck key).getD false
      | _ => false : Bool) := by rfl

theorem childDecision_exact (kind : String) (h : Host) (old : Saved) (maskOK : Bool) (args : Args) :
    childDecision kind h old maskOK args = (
      if !maskOK then .wrongMask else
      if kind != "munge" && !childValid kind (serialize args) then .invalid else
      match sameState h old args (kind == "munge" || kind == "bus_expand") with
      | none => .emptyError
      | some true => .hit
      | some false => if kind == "munge" && !childValid kind (serialize args) then .invalid else .draw : Decision) := by rfl

theorem planReuse_exact (whereAt : String) (site : Site) (d : Drawing) (ps : Bindings) :
    planReuse whereAt site d ps = (
      d.nodes.map (fun node => (node.1, reuseBlock whereAt node.1 node.2
        ((ps.lookup node.1).getD []) site.found site.force)) : List (String × Reuse)) := by rfl

theorem kindOf_exact (name : String) :
    kindOf name = (
      match name with
      | "munge_in" | "munge_out" => "munge"
      | "bus_expand" | "split" | "debus" => "bus_expand"
      | "bus_create" | "join" | "bussify" => "bus_create"
      | "negate" => "bus_negate"
      | _ => "" : String) := by rfl

theorem childStep_exact (sites : Sites) (bp : Value) (parent : String) (ps : Bindings)
    (actions : List (String × Reuse)) (name : String) :
    childStep sites bp parent ps actions name = (
      let path := parent ++ "/" ++ name
      let site := sites path
      let kind := kindOf name
      let (old, current) := match actions.lookup name with
        | some (.keep _ _) => (site.saved, site.current.getD (site.saved.fields.getD []))
        | _ => (({} : Saved), [])
      let args := childArgs kind ((ps.lookup name).getD []) bp current
      match childDecision kind site.host old site.maskOK args with
      | .hit => ⟨path, .hit, old, some site.previous⟩
      | .draw => ⟨path, .draw, saveState site.host (serialize args) args, none⟩
      | reason => ⟨path, reason, old, none⟩ : Update) := by rfl

theorem retained_prefix (bp : Value) :
    let settings := ((parentParams initializerDefaults).lookup "bus_expand").getD []
    (childArgs "bus_expand" settings bp [("variablePrefix", chars "z")]).lookup "variablePrefix" =
      some (chars "z") ∧
    (childArgs "bus_expand" settings bp).lookup "variablePrefix" = some (chars "out") := by
  exact ⟨rfl, rfl⟩

theorem reused_expand_hit (site : Site) (bp : Value) (settings : Parameters)
    (live : site.current = some [("variablePrefix", chars "z")])
    (ok : site.maskOK = true)
    (valid : childValid "bus_expand"
      (serialize (childArgs "bus_expand" settings bp [("variablePrefix", chars "z")])) = true)
    (cached : sameState site.host site.saved
      (childArgs "bus_expand" settings bp [("variablePrefix", chars "z")]) true = some true) :
    childStep (fun _ => site) bp "stage" [("bus_expand", settings)]
      [("bus_expand", .keep 1 settings)] "bus_expand" =
      ⟨"stage/bus_expand", .hit, site.saved, some site.previous⟩ := by
  simp [childStep, kindOf, live, childDecision, ok, valid, cached]

theorem successful_exact (u : Update) :
    successful u = (decide (u.decision = .draw ∨ u.decision = .hit) : Bool) := by rfl

theorem zeroLanes_exact (v : Value) :
    zeroLanes v = (
      match v with
      | .numbers _ _ _ xs => !xs.isEmpty && xs.all (· == realPart 0)
      | .chars _ xs => !xs.isEmpty && xs.all (· == 0)
      | _ => false : Bool) := by rfl

theorem validateParent_exact (k : Value) :
    validateParent k = (do
      let count := getVar "n_inputs" k
      if zeroLanes count then return maskDefaults
      let floating := floatingEnabled (getVar "floating_point" k)
      let custom := floating && customEnabled (getVar "float_type" k)
      let (w,e,f) ← if floating then do
          let some (e,f) := floatFormat k | throw "float format"
          pure (e+f,e,f)
        else do
          let some w := positiveScalar (getVar "input_bit_width" k) | throw "input_bit_width"
          pure (w,8,24)
      let some n := positiveScalar count | throw "n_inputs"
      return { nInputs := n, inputBitWidth := w, floating, floatType := if custom then 2 else 1,
               expWidth := e, fracWidth := f, async := strcmp (getVar "async" k) "on" } : Except String Raw) := by rfl

theorem resolveExpressions_exact (p : Raw) (k : Value) :
    resolveExpressions p k = (do
      if p.nInputs = 0 then return p
      let fft := getVar "FFTSize" k
      let size ← if sameValues fft (chars "5") then some 5 else scalarInteger true fft
      let add ← scalarInteger true (getVar "add_latency" k)
      let mul ← scalarInteger true (getVar "mult_latency" k)
      let bram ← scalarInteger true (getVar "bram_latency" k)
      let conv ← scalarInteger true (getVar "conv_latency" k)
      let points ← if p.floating then some [0] else intVector true (getVar "bin_pt_in" k)
      return { p with fftSize := size, binPts := points, addLatency := add, multLatency := mul,
                      bramLatency := bram, convLatency := conv } : Option Raw) := by rfl

theorem redraw_exact (sites : Sites) (parent : String) (args : Args) (p : Raw) :
    redraw sites parent args p = (
      let site := sites parent
      let invalidated := beginRedraw site.saved
      let k := serialize args
      match resolveExpressions p k with
      | none => .stopped "unresolved expression" invalidated
      | some raw =>
        if raw.nInputs = 0 then
          .finished raw (generatedNetwork raw) [] (saveState site.host k args)
        else if Resolved raw then
          let plan := generatedNetwork raw
          let updates := visit 3 sites (getVar "bin_pt_in" k) parent plan
          if updates.all successful then .finished raw plan updates (saveState site.host k args)
          else .stopped "child" invalidated
        else .stopped "outside runnable domain" invalidated : Initialization) := by rfl

theorem initializeDrawing_exact (sites : Sites) (parent : String) (varargin : Args) :
    initializeDrawing sites parent varargin = (
      let site := sites parent
      let args := withDefaults parentDefaults varargin
      match sameState site.host site.saved args false with
      | none => .stopped "empty parameter" site.saved
      | some true => .cached site.previous
      | some false =>
        if !site.maskOK then .stopped "wrong mask type" site.saved else
        match validateParent (serialize args) with
        | .error reason => .stopped reason site.saved
        | .ok p => redraw sites parent args p : Initialization) := by rfl

theorem initializeCallback_exact (sites : Sites) (parent : String) (read : String → Value) :
    initializeCallback sites parent read = (
      initializeDrawing sites parent (callback read) : Initialization) := by rfl

theorem serialized_pairs (a b : Value) (xs : List Value) :
    pairs (a :: b :: xs) = (a,b) :: pairs xs := by rfl

theorem signature_cons (strict : Bool) (x : Value) (xs : List Value) :
    signatures strict (x :: xs) = signature strict x ++ signatures strict xs := by rfl

theorem depth_cons (x : Value) (xs : List Value) :
    listDepth (x :: xs) = max (depth x) (listDepth xs) := by rfl

theorem recursive_defaults (name : String) (n : Nat) (ds : List Nat) (xs : List Value) :
    lookupArgs name (n+1) (.cells ds xs) =
      match (pairs xs).find? (fun kv => sameValues kv.1 (chars name)) with
      | some kv => kv.2
      | none =>
        match (pairs xs).find? (fun kv => sameValues kv.1 (chars "defaults")) with
        | some kv => lookupArgs name n kv.2
        | none => missing := by rfl

theorem column_defaults :
    let column := Value.cells [2,1] [chars "a", number 7]
    let nested := Value.cells [2,1] [chars "defaults", column]
    getVar "a" (serialize [("defaults", nested)]) = number 7 := by rfl

theorem scalar_cell_selectors :
    floatingEnabled (cellRow [chars "on"]) ∧ customEnabled (cellRow [chars "custom"]) ∧
    strcmp (cellRow [chars "on", chars "on"]) "on" = false ∧
    strcmp (cellRow [cellRow [chars "on"]]) "on" = false ∧
    strcmp (cellRow [vector [111,110]]) "on" = false ∧
    sameValues (cellRow [chars "on"]) (chars "on") = false := by decide

theorem scalar_cell_single :
    validateParent (serialize [("n_inputs", number 1), ("floating_point", cellRow [chars "on"])]) =
      .ok { initializerDefaults with floating := true, inputBitWidth := 32 } := by rfl

theorem scalar_cell_custom :
    validateParent (serialize [("n_inputs", number 1), ("floating_point", cellRow [chars "on"]),
        ("float_type", cellRow [chars "custom"]), ("exp_width", number 5), ("frac_width", number 11)]) =
      .ok { initializerDefaults with
        floating := true, floatType := 2, inputBitWidth := 16, expWidth := 5, fracWidth := 11 } := by rfl

theorem visit_scope (fuel : Nat) (sites : Sites) (bp : Value) (parent : String)
    (d : Drawing) (ps : Bindings) (children : List (String × Network)) :
    visit (fuel+1) sites bp parent (.scope d ps children) =
      let actions := planReuse parent (sites parent) d ps
      if actions.any (fun a => match a.2 with | .ambiguous => true | _ => false) then
        [⟨parent, .invalid, (sites parent).saved, none⟩]
      else children.flatMap (fun child =>
        let step := childStep sites bp parent ps actions child.1
        step :: if step.decision = .draw then visit fuel sites bp step.path child.2 else []) := by rfl

theorem typed_rejections :
    positiveScalar (.numbers .uint64 [0,2] false []) = none ∧
    positiveScalar (.numbers .single [1,1] true [realPart 1]) = none ∧
    positiveScalar (.numbers .double [1,1] false [(.posInf,.finite 0)]) = none ∧
    positiveScalar (.numbers .double [1,1] false [(.finite (Rat.mk' 1 2),.finite 0)]) = none ∧
    positiveScalar missing = none ∧ scalarInteger false (.numbers .logical [1,1] false [realPart 1]) = none ∧
    positiveScalar (.numbers .logical [1,1] false [realPart 1]) = some 1 := by decide

theorem loose_selectors :
    floatingEnabled (.numbers .logical [1,1] false [realPart 1]) ∧
    customEnabled (.numbers .uint16 [1,1] true [realPart 2]) ∧
    floatingEnabled (chars "on") ∧ customEnabled (chars "custom") ∧
    floatingEnabled (chars "1") = false ∧ customEnabled (vector [2,2]) = false := by decide

theorem rejected_packing :
    Resolved { initializerDefaults with nInputs := 513 } ∧
    ¬ packingFits { initializerDefaults with nInputs := 513 } ∧
    ¬ packingFits { initializerDefaults with inputBitWidth := 4503599627370497 } ∧
    packingFits { initializerDefaults with nInputs := 512, inputBitWidth := 8796093022208 } := by decide

theorem expand_prefix_cache_hit :
    let settings := ((parentParams initializerDefaults).lookup "bus_expand").getD []
    let host : Host := { hashcell := fun _ => 1 }
    let args := childArgs "bus_expand" (("variablePrefix", .text "z") :: settings) missing
    let site : Site := { host, saved := saveState host (serialize args) args, maskOK := true,
                         found := [], force := false, previous := .scope ⟨[], []⟩ [] [] }
    (childStep (fun _ => site) missing "stage" [("bus_expand", settings)]
      [("bus_expand", .keep 1 settings)] "bus_expand").decision = .hit := by decide +kernel

end Casper.TwiddleStage2
