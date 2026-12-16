import CasperLean.Blocks.CosinFamilyAddressComposition
import CasperLean.Blocks.CosinFamilyComposition
import CasperLean.Blocks.CosinFamilyWords
import CasperLean.Core.Ports

/-!
Public source-family entry point. Raw integer requests retain the adapter's
empty/error distinctions; only a successfully resolved configuration generates
an executable circuit. The stronger total `Config` interpreter remains useful
for internal lemmas, but its synthetic out-of-domain values are not presented
as supported MATLAB constructions.
-/
namespace Casper.Blocks.CosinFamily

inductive RawRunResult (α : Type u) where
  | empty
  | adapterInvalid (reason : AdapterError)
  | sourceFault (reason : SourceFault)
  | active (trace : List (Nat × List (Option (Output α))))

/-- Resolution followed by concrete coefficient construction and execution. -/
def runResolved (r : RawConfig) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) : RawRunResult α :=
  match resolveRaw r with
  | .empty => .empty
  | .adapterInvalid reason => .adapterInvalid reason
  | .sourceFault reason => .sourceFault reason
  | .active c => .active (run (generate c (constructedImages c coefficients)) ins initial horizon)

/-- Same explicit configuration classification, followed by the independent
finite-history specification rather than the circuit evaluator. -/
def resolvedSpec (r : RawConfig) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) : RawRunResult α :=
  match resolveRaw r with
  | .empty => .empty
  | .adapterInvalid reason => .adapterInvalid reason
  | .sourceFault reason => .sourceFault reason
  | .active c => .active (specRun c (constructedImages c coefficients) ins initial horizon)

/-- The complete resolved family: every signed-integer request, every resolved
coefficient evaluation, every optional input history, and every finite horizon.
There is no desired-output, child-correctness or implementation-equality premise. -/
theorem resolved_run_contract (r : RawConfig) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) :
    runResolved r coefficients ins initial horizon =
      resolvedSpec r coefficients ins initial horizon := by
  cases hr : resolveRaw r with
  | empty => simp [runResolved, resolvedSpec, hr]
  | adapterInvalid reason => simp [runResolved, resolvedSpec, hr]
  | sourceFault reason => simp [runResolved, resolvedSpec, hr]
  | active c =>
    simp only [runResolved, resolvedSpec, hr]
    exact congrArg RawRunResult.active (constructed_run_contract c coefficients ins initial horizon)

theorem runResolved_empty_iff (r : RawConfig) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) :
    runResolved r coefficients ins initial horizon = .empty ↔ r.tableBits = 0 := by
  constructor
  · intro h
    cases hr : resolveRaw r with
    | empty => exact (resolveRaw_empty_iff r).mp hr
    | adapterInvalid reason => simp [runResolved, hr] at h
    | sourceFault reason => simp [runResolved, hr] at h
    | active c => simp [runResolved, hr] at h
  · intro ht
    simp [runResolved, raw_empty_first r ht]

theorem runResolved_adapter_error (r : RawConfig) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) (reason : AdapterError)
    (h : resolveRaw r = .adapterInvalid reason) :
    runResolved r coefficients ins initial horizon = .adapterInvalid reason := by
  simp [runResolved, h]

theorem runResolved_source_fault (r : RawConfig) (coefficients : Coefficients)
    (ins : Inputs α) (initial : α) (horizon : Nat) (reason : SourceFault)
    (h : resolveRaw r = .sourceFault reason) :
    runResolved r coefficients ins initial horizon = .sourceFault reason := by
  simp [runResolved, h]

theorem resolved_active_execution (r : RawConfig) (c : Config)
    (coefficients : Coefficients) (ins : Inputs α) (initial : α) (horizon : Nat)
    (h : resolveRaw r = .active c) :
    runResolved r coefficients ins initial horizon =
      .active (specRun c (constructedImages c coefficients) ins initial horizon) := by
  simp only [runResolved, h]
  exact congrArg RawRunResult.active (constructed_run_contract c coefficients ins initial horizon)

theorem resolved_data_delivery (r : RawConfig) (c : Config)
    (coefficients : Coefficients) (ins : Inputs α) (lane : Bool)
    (time dataAddress signAddress : Nat) (h : resolveRaw r = .active c)
    (hd : addressAt c ins (dataLane c lane) time = some dataAddress)
    (hs : difference c ≠ 0 → addressAt c ins lane time = some signAddress) :
    dataOutput (generate c (constructedImages c coefficients)) ins lane (time + totalLatency c) =
      some (eventResult c (constructedImages c coefficients) lane dataAddress signAddress time) := by
  have hc := resolveRaw_active_domain r c h
  exact data_delivery_formula c _ ins lane time dataAddress signAddress
    (by omega) hd hs

/-- Every present source-family word has its exact width/metadata and clock
origins. Numeric-domain positivity is derived from successful raw resolution. -/
theorem resolved_word_contract (r : RawConfig) (c : Config)
    (coefficients : Coefficients) (ins : Inputs α) (lane : Bool)
    (time : Nat) (word : DataOutput) (h : resolveRaw r = .active c)
    (hout : dataOutput (generate c (constructedImages c coefficients)) ins lane time = some word) :
    WordTyped c lane word ∧
    word.dataOrigin = (if time < totalLatency c then none else some (time - totalLatency c)) ∧
    word.signOrigin = (if time < totalLatency c ∨ difference c = 0 then none
      else some (time - totalLatency c)) := by
  have hc := resolveRaw_active_domain r c h
  exact constructed_dataOutput_word_contract c coefficients ins lane time word
    (by omega) hc.2.1 hout

theorem resolved_productive_stream_exists (r : RawConfig) (c : Config)
    (coefficients : Coefficients) (h : resolveRaw r = .active c) :
    ∃ ins : Inputs Nat, LegalInputs c ins ∧
      (∀ lane time, ∃ word,
        dataOutput (generate c (constructedImages c coefficients)) ins lane
          (time + totalLatency c) = some word ∧
        word.dataOrigin = some time ∧ word.dataPort = thetaPort c (dataLane c lane)) ∧
      (c.misc = true → ∀ time,
        miscOutput (generate c (constructedImages c coefficients)) ins 0
          (time + totalLatency c) = some ⟨0, some time⟩) := by
  have hc := resolveRaw_active_domain r c h
  exact productive_stream_exists c _ (by omega)

theorem resolved_run_prefix (r : RawConfig) (coefficients : Coefficients)
    (ins other : Inputs α) (initial : α) (horizon : Nat)
    (h : InputsAgreeThrough ins other horizon) :
    runResolved r coefficients ins initial horizon =
      runResolved r coefficients other initial horizon := by
  cases hr : resolveRaw r with
  | empty => simp [runResolved, hr]
  | adapterInvalid reason => simp [runResolved, hr]
  | sourceFault reason => simp [runResolved, hr]
  | active c =>
    simp only [runResolved, hr]
    exact congrArg RawRunResult.active (run_prefix _ ins other initial horizon h)


/- MATLAB construction values. Finite components are exact rationals of the
already evaluated numbers, including values above the binary64 integer range. -/
inductive NumberClass where
  | double | single | logical | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq, Repr

inductive Part where
  | finite (q : Rat)
  | posInf | negInf | nan
  deriving DecidableEq, Repr

structure Scalar where
  real : Part
  imag : Part := .finite 0
  deriving DecidableEq, Repr

inductive Value where
  | text (s : String)
  | chars (dims : List Nat) (units : List UInt16)
  | numbers (kind : NumberClass) (dims : List Nat) (items : List Scalar)
  | cell (dims : List Nat) (items : List Value)
  deriving Repr

abbrev Args := List (String × Value)

def utf16Char (ch : Char) : List UInt16 :=
  let code := ch.toNat
  if code < 65536 then [UInt16.ofNat code] else
    [UInt16.ofNat (55296 + (code - 65536) / 1024), UInt16.ofNat (56320 + (code - 65536) % 1024)]

def utf16 (s : String) : List UInt16 := s.toList.flatMap utf16Char

def canonicalDims (dims : List Nat) : List Nat :=
  dims.take 2 ++ (((dims.drop 2).reverse.dropWhile (· == 1)).reverse)

def shape (v : Value) : List Nat :=
  match v with
  | .text s => if s.isEmpty then [0,0] else [1,(utf16 s).length]
  | .numbers _ dims _ | .chars dims _ | .cell dims _ => canonicalDims dims

def digit (n : Int) : Value := .numbers .double [1,1] [{real := .finite n}]

def charUnits (v : Value) : Option (List UInt16) :=
  match v with
  | .text s => some (utf16 s)
  | .chars dims units =>
    if canonicalDims dims = [1,units.length] ∨ (dims = [0,0] ∧ units = []) then some units else none
  | _ => none

def lowerUnit (u : UInt16) : UInt16 := if 65 ≤ u ∧ u ≤ 90 then u + 32 else u

def strcmp (v : Value) (s : String) : Bool := charUnits v == some (utf16 s)

def strcmpi (v : Value) (s : String) : Bool :=
  (charUnits v).map (List.map lowerUnit) == some ((utf16 s).map lowerUnit)

inductive MatClass where
  | char | cell | numeric (kind : NumberClass)
  deriving DecidableEq, Repr

def classOf (v : Value) : MatClass :=
  match v with
  | .text _ | .chars .. => .char
  | .numbers kind .. => .numeric kind
  | .cell .. => .cell

inductive Token where
  | header (kind : MatClass) (dims : List Nat)
  | number (value : Scalar)
  deriving DecidableEq, Repr

def unitToken (u : UInt16) : Token := .number {real := .finite u.toNat}

/-- Size headers also delimit empty cells. Strict mode retains every class tag. -/
def tokens (strict : Bool) (v : Value) : List Token :=
  let k := if strict || classOf v == .cell then classOf v else .numeric .double
  .header k (shape v) ::
    match v with
    | .text s => (utf16 s).map unitToken
    | .chars _ units => units.map unitToken
    | .numbers _ _ xs => xs.map Token.number
    | .cell _ xs => xs.flatMap (tokens strict)

def hasNan (t : Token) : Bool :=
  match t with
  | .number x => x.real == .nan || x.imag == .nan
  | _ => false

def isequaln (a b : Value) : Bool := tokens false a == tokens false b

def isequal (a b : Value) : Bool := isequaln a b && !(tokens false a).any hasNan

def sameValues (a b : Value) : Bool := tokens true a == tokens true b

def scalarValid (kind : NumberClass) (x : Scalar) : Bool :=
  let inRange := fun (lo hi : Int) =>
    match x.real with
    | .finite q => x.imag == .finite 0 && q.den == 1 && lo ≤ q.num && q.num ≤ hi
    | _ => false
  match kind with
  | .double | .single => true
  | .logical => inRange 0 1
  | .int8 => inRange (-128) 127
  | .uint8 => inRange 0 255
  | .int16 => inRange (-32768) 32767
  | .uint16 => inRange 0 65535
  | .int32 => inRange (-(2^31)) (2^31-1)
  | .uint32 => inRange 0 (2^32-1)
  | .int64 => inRange (-(2^63)) (2^63-1)
  | .uint64 => inRange 0 (2^64-1)

def validShape (dims : List Nat) (n : Nat) : Bool :=
  dims.length ≥ 2 && dims.foldl Nat.mul 1 == n

def wellFormed (v : Value) : Bool :=
  match v with
  | .text _ => true
  | .chars dims units => validShape dims units.length
  | .numbers k dims xs => validShape dims xs.length && xs.all (scalarValid k)
  | .cell dims xs => validShape dims xs.length && (xs.map wellFormed).all id

def realScalar (v : Value) : Option Rat :=
  match v with
  | .numbers _ _ [x] =>
    if shape v == [1,1] && x.imag == .finite 0 && wellFormed v then
      match x.real with
      | .finite q => some q
      | _ => none
    else none
  | _ => none

def integerValue (v : Value) : Option Int := do
  let q ← realScalar v
  guard (q.den = 1)
  pure q.num

def serialize (args : Args) : Value :=
  let xs := args.flatMap (fun (name,v) => [Value.text name,v])
  .cell [1,xs.length] xs

def pairValues : List Value → List (Value × Value)
  | k :: v :: more => (k,v) :: pairValues more
  | _ => []

def findValue (key : String) (items : List Value) : Option Value :=
  ((pairValues items).find? (fun pair => strcmp pair.1 key)).map Prod.snd

def missingValue : Value := .numbers .double [1,1] [{real := .nan}]

/-- Recursion consumes at least one nested cell. The fuel is derived from
the serialized value itself. There is no separate defaults environment. -/
def lookupValue (key : String) : Nat → Value → Value
  | 0, _ => missingValue
  | n+1, .cell _ items =>
    match findValue key items with
    | some v => v
    | none =>
      match findValue "defaults" items with
      | some nested => lookupValue key n nested
      | none => missingValue
  | _, _ => missingValue

def getVar (key : String) (args : Value) : Value := lookupValue key ((tokens true args).length + 1) args

def fallback : Args :=
  [("drawing_version",digit 10),("output0",.text "cos"),("output1",.text "-sin"),
   ("indep_theta",.text "off"),("phase",digit 0),("fraction",digit 3),("store",digit 3),
   ("table_bits",digit 5),("n_bits",digit 18),("bin_pt",digit 17),("bram_latency",digit 2),
   ("add_latency",digit 1),("mux_latency",digit 1),("neg_latency",digit 1),("conv_latency",digit 1),
   ("floating_point",.text "0"),("float_type",.text "single"),("exp_width",digit 8),
   ("frac_width",digit 24),("pack",.text "off"),("bram",.text "BRAM"),("misc",.text "off"),
   ("reg_retiming",.text "on"),("init_version",digit 4),("vmc_parameter_version",digit 3)]

def stateArgs (args : Args) : Args := ("defaults",serialize fallback) :: args

def callbackOrder : List String :=
  ["output0","output1","indep_theta","phase","fraction","table_bits","n_bits","bin_pt",
   "floating_point","float_type","exp_width","frac_width","bram_latency","add_latency",
   "mux_latency","neg_latency","conv_latency","store","pack","bram","misc"]

def maskCallback (fields : Args) : Args :=
  callbackOrder.map (fun key => (key,(fields.lookup key).getD missingValue))

def maskDefaults : Args :=
  [("output0",.text "sin"),("output1",.text "cos"),("indep_theta",.text "off"),
   ("phase",digit 0),("fraction",digit 0),("table_bits",digit 0),("n_bits",digit 18),
   ("bin_pt",digit 17),("floating_point",digit 0),("float_type",digit 1),("exp_width",digit 8),
   ("frac_width",digit 24),("store",digit 0),("pack",.text "off"),("bram",.text "BRAM"),
   ("misc",.text "off"),("bram_latency",digit 1),("add_latency",digit 1),("mux_latency",digit 1),
   ("neg_latency",digit 1),("conv_latency",digit 1)]

def enableUpdates (floatingCallback floating custom : Bool) : List (String × Bool) :=
  let widths := if floatingCallback then floating && custom else custom
  (if floatingCallback then [("float_type",floating)] else []) ++
    [("exp_width",widths),("frac_width",widths)] ++
    (if floatingCallback then [("n_bits",!floating),("bin_pt",!floating)] else [])

def parseWave (v : Value) : Option Wave :=
  if strcmp v "cos" then some .cos else if strcmp v "sin" then some .sin
  else if strcmp v "-cos" then some .negCos else if strcmp v "-sin" then some .negSin
  else none

def enabled (v : Value) : Option Bool :=
  if strcmp v "on" then some true else if strcmp v "off" then some false else none

def floatSelection (flag kind : Value) : Format :=
  if strcmpi flag "on" || strcmpi flag "1" || isequal flag (digit 1) then
    if strcmpi kind "custom" || strcmpi kind "2" || isequal kind (digit 2) then .custom else .single
  else .fixed

def validSelection (v : Value) : Bool := (charUnits v).isSome || (realScalar v).isSome

def decodeArgs (args : Args) : Option RawConfig := do
  let state := serialize (stateArgs args)
  guard (wellFormed state)
  let field := fun key => getVar key state
  let out0 ← parseWave (field "output0")
  let out1 ← if strcmp (field "output1") "none" then some none else
    (parseWave (field "output1")).map some
  let independent ← enabled (field "indep_theta")
  let phase ← realScalar (field "phase")
  let fraction ← integerValue (field "fraction")
  let store ← integerValue (field "store")
  let size ← integerValue (field "table_bits")
  let width ← integerValue (field "n_bits")
  let point ← integerValue (field "bin_pt")
  let bram ← integerValue (field "bram_latency")
  let add ← integerValue (field "add_latency")
  let mux ← integerValue (field "mux_latency")
  let neg ← integerValue (field "neg_latency")
  let conv ← integerValue (field "conv_latency")
  let pack ← enabled (field "pack")
  let mem := field "bram"
  guard (strcmp mem "BRAM" || strcmp mem "distributed RAM")
  let misc ← enabled (field "misc")
  let flag := field "floating_point"
  let kind := field "float_type"
  guard (validSelection flag && validSelection kind)
  let exp ← integerValue (field "exp_width")
  let frac ← integerValue (field "frac_width")
  pure {
    output0 := out0, output1 := out1, indepTheta := independent, phaseNumerator := phase.num,
    phaseDenominator := phase.den, fraction := fraction, store := store, tableBits := size,
    width := width, binaryPoint := point, bramLatency := bram, addLatency := add,
    muxLatency := mux, negLatency := neg, convLatency := conv, packed := pack, misc := misc,
    memory := if strcmp mem "BRAM" then .block else .distributed,
    format := floatSelection flag kind, expWidth := exp, fracWidth := frac}

structure Saved where
  hash : Option Nat
  version : Value
  snapshot : Value
  parameters : Option Args
  persistent : Bool
  deriving Repr

def setField (fields : Args) (item : String × Value) : Args :=
  (fields.filter (fun kv => kv.1 != item.1)) ++ [item]

def saveState (library : Bool) (hashcell : Value → Nat) (state : Args) : Saved :=
  let args := serialize state
  { hash := if library then none else some (hashcell args),
    version := if library then missingValue else digit 3,
    snapshot := if library then .cell [0,0] [] else args,
    parameters := some (state.foldl setField []), persistent := true }

def invalidateState (saved : Option Saved) : Option Saved :=
  saved.map (fun old => if old.parameters.isSome && old.hash.isSome then
    {old with hash := none} else old)

def parameterMatches (fields : Args) (item : String × Value) : Bool :=
  match fields.lookup item.1 with
  | none => false
  | some v => classOf v == classOf item.2 && isequaln v item.2

def sameState (hashcell : Value → Nat) (saved : Saved) (state : Args) : Bool :=
  let args := serialize state
  isequal saved.version (digit 3) && saved.hash == some (hashcell args) &&
    sameValues saved.snapshot args

def sameStateExact (hashcell : Value → Nat) (saved : Option Saved) (state : Args) : Bool :=
  match saved with
  | none => false
  | some old =>
    sameState hashcell old state &&
    match old.parameters with
    | none => false
    | some fields =>
      (fields.map Prod.fst).eraseDups.length == fields.length &&
      fields.length == state.length && state.all (parameterMatches fields)

theorem snapshot_required (hashcell : Value → Nat) (old : Saved) (state : Args)
    (hit : sameStateExact hashcell (some old) state = true) :
    isequal old.version (digit 3) = true ∧ old.hash = some (hashcell (serialize state)) ∧
    sameValues old.snapshot (serialize state) = true := by
  have hs : sameState hashcell old state = true := (Bool.and_eq_true_iff.mp hit).1
  simpa only [sameState, Bool.and_eq_true, beq_iff_eq, and_assoc] using hs

theorem parameters_required (hashcell : Value → Nat) (old : Saved) (state : Args)
    (hit : sameStateExact hashcell (some old) state = true) :
    ∃ fields, old.parameters = some fields ∧ fields.length = state.length ∧
      ∀ item ∈ state, parameterMatches fields item = true := by
  cases hp : old.parameters with
  | none => simp [sameStateExact, hp] at hit
  | some fields =>
    simp [sameStateExact, hp] at hit
    exact ⟨fields,rfl,hit.2.1.2,fun ⟨a,b⟩ => hit.2.2 a b⟩

structure Display where
  inputs : List (Nat × String)
  outputs : List (Nat × String)
  latency : Option Nat
  deriving Repr, DecidableEq

def maskDisplay (c : Config) : Display :=
  if c.tableBits = 0 then ⟨[],[],none⟩ else
  let latency := c.addLatency + c.muxLatency + c.convLatency + c.bramLatency +
    c.negLatency + c.muxLatency + (if c.format = .fixed then 0 else c.convLatency)
  ⟨[(1,"theta")] ++ (if c.indepTheta then [(2,"theta2")] else []) ++
      (if c.misc then [(if c.indepTheta then 3 else 2,"misci")] else []),
   [(1,outputName c false)] ++ (if c.hasSecond then [(2,outputName c true)] else []) ++
      (if c.misc then [(if c.hasSecond then 3 else 2,"misco")] else []),some latency⟩

theorem display_matches_plan (c : Config) :
    (maskDisplay c).inputs.map Prod.fst = (sourcePlan c).inputs ∧
    (maskDisplay c).outputs.map Prod.fst = (sourcePlan c).outputs ∧
    (maskDisplay c).latency = (if c.tableBits = 0 then none else some (totalLatency c)) := by
  by_cases ht : c.tableBits = 0
  · simp [maskDisplay, sourcePlan, ht]
  cases hi : c.indepTheta <;> cases ho : c.hasSecond <;> cases hm : c.misc <;>
    simp [maskDisplay, sourcePlan, ht, hi, ho, hm, totalLatency, addressLatency,
      finalLatency, outputConvertLatency] <;> omega

structure Existing where
  parent : List String
  name : String
  handle : Nat
  deriving Repr

def insertHandle (h : Nat) : List Nat → List Nat
  | [] => [h]
  | x :: xs => if h = x then x :: xs else if h < x then h :: x :: xs else x :: insertHandle h xs

theorem insertHandle_step (h x : Nat) (xs : List Nat) :
    insertHandle h (x :: xs) =
      (if h = x then x :: xs else if h < x then h :: x :: xs else x :: insertHandle h xs) := rfl

theorem insertHandle_empty (h : Nat) : insertHandle h [] = [h] := rfl

def uniqueHandles (existing : List Existing) (parent : List String) (name : String) : List Nat :=
  let hits := existing.filter (fun x => x.parent == parent && x.name == name)
  (hits.map Existing.handle).foldr insertHandle []

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | builtin (kind : String)
  | implicitLink (ancestor kind : String)
  | other

def builtInSource (kind : String) : String :=
  if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind

def linkSource (link : Link) : String :=
  match link with
  | .inactive s | .resolved s => s
  | .builtin kind => builtInSource kind
  | .implicitLink s kind => if s.isEmpty then builtInSource kind else s
  | .other => ""

inductive Reuse where
  | create | multiple | update (handle : Nat) | replace (handle : Nat)
  deriving Repr, DecidableEq

def reuseBlock (existing : List Existing) (parent : List String) (name ref : String)
    (link : Nat → Link) (force : Bool) : Reuse :=
  match uniqueHandles existing parent name with
  | [] => .create
  | [h] =>
    if ((linkSource (link h)).replace "\n" " ").toLower == ref.toLower || force
    then .update h else .replace h
  | _ => .multiple

def escapeName (name : String) : String := name.replace "/" "//"

def keepBlock (ports : List (Bool × Bool)) : Bool :=
  ports.isEmpty || (ports.all Prod.fst && ports.any Prod.snd)

def stockTokens : List String :=
  ["if","~","(","table_bits","=","=","0",")",
   ",","color","(","'black'",")",";","port_label","(",
   "'output'",",","1",",","output0",")",";","color",
   "(","'black'",")",";","port_label","(","'output'",",",
   "2",",","output1",")",";","color","(","'black'",
   ")",";","disp","(","[","'z^\x7b-'",",","num2str",
   "(","add_latency","+","mux_latency","+","conv_latency","+","bram_latency",
   "+","neg_latency","+","mux_latency",")",",","'}'","]",
   ",","'texmode'",",","'on'",")",";","color","(",
   "'black'",")",";","port_label","(","'input'",",","1",
   ",","'theta'",")",";","if","strcmp","(","misc",
   ",","'on'",")",",","color","(","'black'",")",
   ";","port_label","(","'input'",",","2",",","'misci'",
   ")",";","color","(","'black'",")",";","port_label",
   "(","'output'",",","3",",","'misco'",")",";",
   "end","end"]

def previousTokens : List String :=
  ["if","table_bits","~","=","0","color","(","'black'",
   ")",";","port_label","(","'input'",",","1",",",
   "'theta'",")",";","misc_input","=","2",";","if",
   "exist","(","'indep_theta'",",","'var'",")","&","&",
   "strcmp","(","indep_theta",",","'on'",")","port_label","(",
   "'input'",",","2",",","'theta2'",")",";","misc_input",
   "=","3",";","end","misc_output","=","2",";",
   "if","strcmp","(","output0",",","output1",")","port_label",
   "(","'output'",",","1",",","[","output0",",",
   "'0'","]",")",";","port_label","(","'output'",",",
   "2",",","[","output1",",","'1'","]",")",
   ";","misc_output","=","3",";","else","port_label","(",
   "'output'",",","1",",","output0",")",";","if",
   "~","strcmp","(","output1",",","'none'",")","port_label",
   "(","'output'",",","2",",","output1",")",";",
   "misc_output","=","3",";","end","end","if","strcmp",
   "(","misc",",","'on'",")","port_label","(","'input'",
   ",","misc_input",",","'misci'",")",";","port_label","(",
   "'output'",",","misc_output",",","'misco'",")",";","end",
   "latency","=","add_latency","+","mux_latency","+","conv_latency","+",
   "bram_latency","+","neg_latency","+","mux_latency",";","if","exist",
   "(","'floating_point'",",","'var'",")","&","&","(",
   "any","(","strcmpi","(","floating_point",",","\x7b","'on'",
   ",","'1'","}",")",")","|","|","isequal",
   "(","double","(","floating_point",")",",","1",")",
   ")","latency","=","latency","+","conv_latency",";","end",
   "disp","(","[","'z^\x7b-'",",","num2str","(","latency",
   ")",",","'}'","]",",","'texmode'",",","'on'",
   ")",";","end"]

def currentTokens : List String :=
  ["if","table_bits","~","=","0","color","(","'black'",
   ")",";","port_label","(","'input'",",","1",",",
   "'theta'",")",";","misc_input","=","2",";","if",
   "exist","(","'indep_theta'",",","'var'",")","&","&",
   "strcmp","(","indep_theta",",","'on'",")","port_label","(",
   "'input'",",","2",",","'theta2'",")",";","misc_input",
   "=","3",";","end","misc_output","=","2",";",
   "if","strcmp","(","output0",",","output1",")","port_label",
   "(","'output'",",","1",",","[","output0",",",
   "'0'","]",")",";","port_label","(","'output'",",",
   "2",",","[","output1",",","'1'","]",")",
   ";","misc_output","=","3",";","else","port_label","(",
   "'output'",",","1",",","output0",")",";","if",
   "~","strcmp","(","output1",",","'none'",")","port_label",
   "(","'output'",",","2",",","output1",")",";",
   "misc_output","=","3",";","end","end","if","strcmp",
   "(","misc",",","'on'",")","port_label","(","'input'",
   ",","misc_input",",","'misci'",")",";","port_label","(",
   "'output'",",","misc_output",",","'misco'",")",";","end",
   "latency","=","double","(","add_latency",")","+","double",
   "(","mux_latency",")","+","double","(","conv_latency",")",
   "+","double","(","bram_latency",")","+","double","(",
   "neg_latency",")","+","double","(","mux_latency",")",";",
   "if","exist","(","'floating_point'",",","'var'",")","&",
   "&","(","any","(","strcmpi","(","floating_point",",",
   "\x7b","'on'",",","'1'","}",")",")","|",
   "|","isequal","(","double","(","floating_point",")",",",
   "1",")",")","latency","=","latency","+","double",
   "(","conv_latency",")",";","end","disp","(","[",
   "'z^\x7b-'",",","num2str","(","latency",")",",","'}'",
   "]",",","'texmode'",",","'on'",")",";","end"]

def legacyDisplay (display : List String) : Bool :=
  display != currentTokens && (display == stockTokens || display == previousTokens)

inductive Action where
  | checkMask | emptyCheck | checkCache | invalidate | munge | migrate | resolve
  | deleteLines | draw | clean | renumber | clearAttributes | save
  deriving Repr, DecidableEq

inductive Outcome where
  | wrongMask | badEmpty | badArgument | invalid (e : AdapterError) | hit | cleared
  | obstruction (e : SourceFault) | duplicate | drawn (c : Config)
  deriving Repr, DecidableEq

structure Context where
  maskType : String := "cosin"
  library : Bool := false
  display : List String := currentTokens
  saved : Option Saved := none
  existing : List Existing := []
  link : Nat → Link := fun _ => .other
  force : Bool := false
  /-- An evaluated name with a nonempty string whose eval_param fails or is nonempty. -/
  emptyErrors : List String := []
  hashcell : Value → Nat

structure Result where
  outcome : Outcome
  saved : Option Saved
  display : List String
  actions : List Action
  graph : Option Graph
  deriving Repr

def hasConflict (ctx : Context) (g : Graph) : Bool :=
  (inventory g.nodes).any (fun (path,ref,_,_) =>
    match path.reverse with
    | [] => false
    | name :: parents => reuseBlock ctx.existing parents.reverse name ref ctx.link ctx.force == .multiple)

def stopBefore (ctx : Context) (why : Outcome) (actions : List Action) : Result :=
  ⟨why,ctx.saved,ctx.display,actions,none⟩

def redraw (ctx : Context) (state : Args) (resolution : RawResolution) : Result :=
  let legacy := legacyDisplay ctx.display
  let next := if legacy then currentTokens else ctx.display
  let steps := [.checkMask,.emptyCheck,.checkCache,.invalidate,.munge] ++
      (if legacy then [Action.migrate] else []) ++ [.resolve,.invalidate,.deleteLines]
  let expired := invalidateState (invalidateState ctx.saved)
  let saved := saveState ctx.library ctx.hashcell state
  match resolution with
  | .adapterInvalid e => stopBefore ctx (.invalid e) [.checkMask,.emptyCheck]
  | .sourceFault e => ⟨.obstruction e,expired,next,steps ++ [.draw],none⟩
  | .empty => ⟨.cleared,saved,next,steps ++ [.clean,.clearAttributes,.save],some {}⟩
  | .active c =>
    let graph := sourceGraph c
    if hasConflict ctx graph then ⟨.duplicate,expired,next,steps ++ [.draw],none⟩
    else ⟨.drawn c,saved,next,steps ++ [.draw,.clean,.renumber,.clearAttributes,.save],some graph⟩

def cachedOrRedraw (ctx : Context) (args : Args) (resolution : RawResolution) : Result :=
  let state := stateArgs args
  if sameStateExact ctx.hashcell ctx.saved state && !legacyDisplay ctx.display then
    stopBefore ctx .hit [.checkMask,.emptyCheck,.checkCache]
  else redraw ctx state resolution

def emptyFailure (ctx : Context) (args : Args) : Bool :=
  (stateArgs args).any (fun (name,v) => (shape v).contains 0 && ctx.emptyErrors.contains name)

/-- Typed adapter admission precedes the cache. The action list records the
initializer's own get_var calls after invalidation and optional migration. -/
def initializeMask (ctx : Context) (args : Args) : Result :=
  if ctx.maskType != "cosin" then stopBefore ctx .wrongMask [.checkMask]
  else if emptyFailure ctx args then stopBefore ctx .badEmpty [.checkMask,.emptyCheck]
  else match decodeArgs args with
    | none => stopBefore ctx .badArgument [.checkMask,.emptyCheck]
    | some r =>
      match resolveRaw r with
      | .adapterInvalid e => stopBefore ctx (.invalid e) [.checkMask,.emptyCheck]
      | other => cachedOrRedraw ctx args other

theorem validation_before_cache (ctx : Context) (args : Args)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (bad : decodeArgs args = none) :
    initializeMask ctx args = stopBefore ctx .badArgument [.checkMask,.emptyCheck] := by
  simp [initializeMask,hm,he,bad]

theorem cache_miss_redraw (ctx : Context) (args : Args) (r : RawConfig) (c : Config)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (hd : decodeArgs args = some r) (hr : resolveRaw r = .active c)
    (miss : sameStateExact ctx.hashcell ctx.saved (stateArgs args) = false ∨ legacyDisplay ctx.display = true)
    (unique : hasConflict ctx (sourceGraph c) = false) :
    (initializeMask ctx args).outcome = .drawn c ∧
    (initializeMask ctx args).saved = some (saveState ctx.library ctx.hashcell (stateArgs args)) ∧
    (initializeMask ctx args).graph = some (sourceGraph c) := by
  rcases miss with h | h <;> simp [initializeMask,hm,he,hd,hr,cachedOrRedraw,h,redraw,unique]

theorem cache_miss_clear (ctx : Context) (args : Args) (r : RawConfig)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (hd : decodeArgs args = some r) (hr : resolveRaw r = .empty)
    (miss : sameStateExact ctx.hashcell ctx.saved (stateArgs args) = false ∨ legacyDisplay ctx.display = true) :
    (initializeMask ctx args).outcome = .cleared ∧
    (initializeMask ctx args).saved = some (saveState ctx.library ctx.hashcell (stateArgs args)) := by
  rcases miss with h | h <;> simp [initializeMask,hm,he,hd,hr,cachedOrRedraw,h,redraw]

theorem cache_hit_untouched (ctx : Context) (args : Args) (r : RawConfig) (c : Config)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (hd : decodeArgs args = some r) (hr : resolveRaw r = .active c)
    (hit : sameStateExact ctx.hashcell ctx.saved (stateArgs args) = true)
    (current : legacyDisplay ctx.display = false) :
    initializeMask ctx args = stopBefore ctx .hit [.checkMask,.emptyCheck,.checkCache] := by
  simp [initializeMask,hm,he,hd,hr,cachedOrRedraw,hit,current]

theorem small_table_subsystems (c : Config) (ht : c.tableBits ≠ 0)
    (small : c.tableBits + c.fraction < 3) :
    (derive c).packed = true ∧ (derive c).lookupBits = c.tableBits ∧
    addressBits c = c.tableBits ∧ difference c = 0 ∧
    sourceGraph c = [thetaGraph c,laneGraph c false,if c.hasSecond then laneGraph c true else {},
      memoryGraph c,miscGraph c].foldl unionGraph {} := by
  simp [sourceGraph, ht, difference, addressBits, derive, normalizedPacked, normalizedStore,
    forceFullStorage, small]

theorem none_ports (c : Config) (ht : c.tableBits ≠ 0) (ho : c.hasSecond = false) :
    outputPorts c = (if c.misc then [1,2] else [1]) ∧ paired c = false ∧
    sourceGraph c = [thetaGraph c,laneGraph c false,{},memoryGraph c,miscGraph c].foldl unionGraph {} := by
  cases hm : c.misc <;> simp [outputPorts, sourceGraph, paired, ht, ho, hm]

theorem custom_ram_type (c : Config) (hf : c.format = .custom) :
    dataType c false =
      [("gui_display_data_type","Floating-point"),("arith_type","Floating-point"),
       ("preci_type","Custom"),("exp_width",toString c.expWidth),("frac_width",toString c.fracWidth),
       ("n_bits",toString (c.expWidth+c.fracWidth)),("bin_pt","0"),("explicit_period","on")] ∧
    memoryWordWidth c = floatWordWidth c.expWidth c.fracWidth := by
  simp [dataType, precisionName, resolvedExpWidth, resolvedFracWidth, memoryWordWidth, hf]

theorem generated_topology (c : Config) (images : Images c) :
    (generate c images).nodes = (sourceGraph c).nodes ∧
    (generate c images).wires = (sourceGraph c).wires ∧
    inventory (generate c images).nodes = inventory (sourceGraph c).nodes := by
  by_cases ht : c.tableBits = 0
  · simp [generate,ht,sourceGraph]
  · simp [generate,ht]

theorem drawn_execution (ctx : Context) (args : Args) (r : RawConfig) (c : Config)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (hd : decodeArgs args = some r) (hr : resolveRaw r = .active c)
    (miss : sameStateExact ctx.hashcell ctx.saved (stateArgs args) = false ∨ legacyDisplay ctx.display = true)
    (unique : hasConflict ctx (sourceGraph c) = false)
    (coefficients : Coefficients) (ins : Inputs α) (initial : α) (horizon : Nat) :
    (initializeMask ctx args).graph = some (sourceGraph c) ∧
    runResolved r coefficients ins initial horizon =
      .active (specRun c (constructedImages c coefficients) ins initial horizon) :=
  ⟨(cache_miss_redraw ctx args r c hm he hd hr miss unique).2.2,
    resolved_active_execution r c coefficients ins initial horizon hr⟩

theorem packed_rom_exact (c : Config) (coefficients : Coefficients)
    (k : Fin (lookupDepth c)) (ht : c.tableBits ≠ 0)
    (hp : paired c = true) (hf : c.format = .fixed) :
    (generate c (constructedImages c coefficients)).rom[k.val]? =
      some (quantizeFixed c.width c.binaryPoint
          (dyadicRational (coefficients (coefficientRequest c false k.val))) * 2^c.width +
        quantizeFixed c.width c.binaryPoint
          (dyadicRational (coefficients (coefficientRequest c true k.val)))) := by
  simp [generate,ht,hp,storedWord_exact,constructedImages_packed c coefficients _ _ hf,
    packWords,wordModulus]

theorem endpoint_bit_exact (c : Config) (lane : Bool) (theta : Nat) :
    endpointAt c lane theta =
      (needsEndpoint c && (addressChildCandidate c lane theta / lookupDepth c) % 2 == 1) := by
  have hp := lookupDepth_pos c
  have hb := candidate_bound c lane theta
  unfold endpointAt
  rw [← candidate_formula]
  by_cases h : addressChildCandidate c lane theta = lookupDepth c
  · simp [h,Nat.div_self hp]
  · have hl : addressChildCandidate c lane theta < lookupDepth c := by omega
    simp [Nat.div_eq_of_lt hl,h]

theorem endpoint_selected (c : Config) (images : Images c) (lane : Bool)
    (theta t : Nat) (ht : c.tableBits ≠ 0) (he : endpointAt c lane theta = true) :
    memoryRead (generate c images) lane ⟨taggedAddress c lane theta,some t⟩ =
      some ⟨endpointWord c lane,some t⟩ := by
  rw [memoryRead_generate _ _ _ _ ht,taggedAddress_formula]
  simp [taggedFormula, he, imageRead, (Bool.and_eq_true_iff.mp he).1]

theorem lookupValue_nested (key : String) (n : Nat) (dims : List Nat) (items : List Value)
    (nested : Value) (miss : findValue key items = none)
    (h : findValue "defaults" items = some nested) :
    lookupValue key (n+1) (.cell dims items) = lookupValue key n nested := by
  simp [lookupValue, miss,h]

theorem lookupValue_first (key : String) (n : Nat) (dims : List Nat) (items : List Value)
    (v : Value) (h : findValue key items = some v) :
    lookupValue key (n+1) (.cell dims items) = v := by
  simp [lookupValue,h]

theorem typed_snapshot_example :
    let a := Value.cell [1,1] [.numbers .double [1,1] [{real := .finite 1}]]
    let b := Value.cell [1,1] [.numbers .uint8 [1,1] [{real := .finite 1}]]
    isequaln a b = true ∧ sameValues a b = false := by
  simp only [isequaln, sameValues, tokens, List.flatMap_cons, List.flatMap_nil]
  decide

theorem character_example :
    isequal (.text "𝄞") (.chars [1,2] [55348,56606]) = true ∧
    isequal (.text "A") (digit 65) = true ∧
    floatSelection (.chars [1,2] [79,78]) (.chars [1,1] [50]) = .custom := by
  simp only [isequal, isequaln, tokens, floatSelection, digit]
  decide

theorem scalar_example :
    let a := Value.numbers .double [1,1] [{real := .posInf, imag := .nan}]
    let b := Value.numbers .single [1,1] [{real := .negInf, imag := .nan}]
    isequaln a b = false ∧ isequal a a = false ∧ isequaln a a = true ∧
      isequaln (.numbers .double [2,0] []) (.numbers .double [3,0,2] []) = false := by
  simp only [isequal, isequaln, tokens]
  decide

theorem handles_example :
    uniqueHandles [⟨[],"x",9⟩,⟨[],"x",2⟩,⟨["child"],"x",1⟩,⟨[],"x",2⟩] [] "x" = [2,9] := by decide

theorem serialize_empty : serialize [] = .cell [1,0] [] := rfl

theorem pairValues_step (k v : Value) (more : List Value) :
    pairValues (k :: v :: more) = (k,v) :: pairValues more := rfl

theorem tokens_cell (strict : Bool) (dims : List Nat) (xs : List Value) :
    tokens strict (.cell dims xs) =
      .header .cell (canonicalDims dims) :: xs.flatMap (tokens strict) := by
  rw [tokens]
  cases strict <;> rfl

theorem tokens_numeric (strict : Bool) (k : NumberClass) (dims : List Nat) (xs : List Scalar) :
    tokens strict (.numbers k dims xs) =
      .header (if strict then .numeric k else .numeric .double) (canonicalDims dims) ::
        xs.map Token.number := by
  rw [tokens]
  cases strict <;> rfl

theorem wellFormed_cell (dims : List Nat) (xs : List Value) :
    wellFormed (.cell dims xs) = (validShape dims xs.length && (xs.map wellFormed).all id) := by
  rw [wellFormed]

theorem wellFormed_numeric (k : NumberClass) (dims : List Nat) (xs : List Scalar) :
    wellFormed (.numbers k dims xs) = (validShape dims xs.length && xs.all (scalarValid k)) := by
  rw [wellFormed]

theorem same_args_saved (lib : Bool) (hashcell : Value → Nat) (args : Args) :
    (saveState lib hashcell (stateArgs args)).hash =
       (if lib then none else some (hashcell (serialize (("defaults",serialize fallback) :: args)))) ∧
    (saveState lib hashcell (stateArgs args)).parameters =
      some ((("defaults",serialize fallback) :: args).foldl setField []) ∧
    (saveState lib hashcell (stateArgs args)).persistent = true := by
  exact ⟨rfl,rfl,rfl⟩

theorem config_defaults_exact :
    initializerDefaults = ⟨.cos,.negSin,true,false,0,1,3,3,5,18,17,2,1,1,1,1,false,false,
      .block,.fixed,8,24⟩ ∧
    libraryDefaults = ⟨.sin,.cos,true,false,0,1,0,0,0,18,17,1,1,1,1,1,false,false,
      .block,.fixed,8,24⟩ ∧
    ({} : RawConfig) = ⟨.cos,some .negSin,false,0,1,3,3,5,18,17,2,1,1,1,1,false,false,
      .block,.fixed,8,24⟩ := ⟨rfl,rfl,rfl⟩

theorem empty_shapes (k : NumberClass) (dims : List Nat) :
    shape (.numbers k dims []) = canonicalDims dims ∧
    wellFormed (.numbers k dims []) = validShape dims 0 := by
  rw [wellFormed_numeric]
  simp [shape]

theorem tokens_text (strict : Bool) (s : String) :
    tokens strict (.text s) =
      .header (if strict then .char else .numeric .double)
        (if s.isEmpty then [0,0] else [1,(utf16 s).length]) :: (utf16 s).map unitToken := by
  rw [tokens]
  cases strict <;> rfl

theorem tokens_chars (strict : Bool) (dims : List Nat) (xs : List UInt16) :
    tokens strict (.chars dims xs) =
      .header (if strict then .char else .numeric .double) (canonicalDims dims) ::
        xs.map unitToken := by
  rw [tokens]
  cases strict <;> rfl

theorem fault_invalidates (ctx : Context) (args : Args) (r : RawConfig) (e : SourceFault)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (hd : decodeArgs args = some r) (hr : resolveRaw r = .sourceFault e)
    (miss : sameStateExact ctx.hashcell ctx.saved (stateArgs args) = false ∨ legacyDisplay ctx.display = true) :
    (initializeMask ctx args).outcome = .obstruction e ∧
    (initializeMask ctx args).saved = invalidateState (invalidateState ctx.saved) := by
  rcases miss with h | h <;> simp [initializeMask,hm,he,hd,hr,cachedOrRedraw,h,redraw]

theorem adapter_before_cache (ctx : Context) (args : Args) (r : RawConfig) (e : AdapterError)
    (hm : ctx.maskType = "cosin") (he : emptyFailure ctx args = false)
    (hd : decodeArgs args = some r) (hr : resolveRaw r = .adapterInvalid e) :
    initializeMask ctx args = stopBefore ctx (.invalid e) [.checkMask,.emptyCheck] := by
  simp [initializeMask,hm,he,hd,hr]

theorem paired_lanes (c : Config) (images : Images c) (a t : Nat)
    (hp : paired c = true) (ht : c.tableBits ≠ 0) (ha : a < lookupDepth c) :
    memoryRead (generate c images) false ⟨a,some t⟩ = some ⟨(images false ⟨a,ha⟩).val,some t⟩ ∧
    memoryRead (generate c images) true ⟨a,some t⟩ = some ⟨(images true ⟨a,ha⟩).val,some t⟩ := by
  simp [paired] at hp
  rw [memoryRead_generate _ _ _ _ ht, memoryRead_generate _ _ _ _ ht]
  simp [imageRead,imageLane,ha,Nat.ne_of_lt ha,hp.1.1.1.1,hp.1.1.2]

theorem no_second_misc (c : Config) (images : Images c) (ins : Inputs α)
    (initial : α) (t : Nat) (ht : c.tableBits ≠ 0) (ho : c.hasSecond = false) (hm : c.misc = true) :
    outputAt (generate c images) ins initial 2 (t + totalLatency c) = (rawMisc c ins t).map Output.misc := by
  simp [outputAt, outputPorts, ht, ho, hm, misc_delivery]

/- Exact source equations for local constructors and their compositions. -/

theorem utf16Char_equation (ch : Char) :
    utf16Char ch = (show List UInt16 from
      let code := ch.toNat
      if code < 65536 then [UInt16.ofNat code] else
        [UInt16.ofNat (55296 + (code - 65536) / 1024), UInt16.ofNat (56320 + (code - 65536) % 1024)]) := rfl

theorem utf16_equation (s : String) :
    utf16 s = (show List UInt16 from
      s.toList.flatMap utf16Char) := rfl

theorem canonicalDims_equation (dims : List Nat) :
    canonicalDims dims = (show List Nat from
      dims.take 2 ++ (((dims.drop 2).reverse.dropWhile (· == 1)).reverse)) := rfl

theorem shape_equation (v : Value) :
    shape v = (show List Nat from
      match v with
      | .text s => if s.isEmpty then [0,0] else [1,(utf16 s).length]
      | .numbers _ dims _ | .chars dims _ | .cell dims _ => canonicalDims dims) := rfl

theorem digit_equation (n : Int) :
    digit n = (show Value from
      .numbers .double [1,1] [{real := .finite n}]) := rfl

theorem charUnits_equation (v : Value) :
    charUnits v = (show Option (List UInt16) from
      match v with
      | .text s => some (utf16 s)
      | .chars dims units =>
        if canonicalDims dims = [1,units.length] ∨ (dims = [0,0] ∧ units = []) then some units else none
      | _ => none) := rfl

theorem lowerUnit_equation (u : UInt16) :
    lowerUnit u = (show UInt16 from
      if 65 ≤ u ∧ u ≤ 90 then u + 32 else u) := rfl

theorem strcmp_equation (v : Value) (s : String) :
    strcmp v s = (show Bool from
      charUnits v == some (utf16 s)) := rfl

theorem strcmpi_equation (v : Value) (s : String) :
    strcmpi v s = (show Bool from
      (charUnits v).map (List.map lowerUnit) == some ((utf16 s).map lowerUnit)) := rfl

theorem classOf_equation (v : Value) :
    classOf v = (show MatClass from
      match v with
      | .text _ | .chars .. => .char
      | .numbers kind .. => .numeric kind
      | .cell .. => .cell) := rfl

theorem unitToken_equation (u : UInt16) :
    unitToken u = (show Token from
      .number {real := .finite u.toNat}) := rfl

theorem hasNan_equation (t : Token) :
    hasNan t = (show Bool from
      match t with
      | .number x => x.real == .nan || x.imag == .nan
      | _ => false) := rfl

theorem isequaln_equation (a b : Value) :
    isequaln a b = (show Bool from
      tokens false a == tokens false b) := rfl

theorem isequal_equation (a b : Value) :
    isequal a b = (show Bool from
      isequaln a b && !(tokens false a).any hasNan) := rfl

theorem sameValues_equation (a b : Value) :
    sameValues a b = (show Bool from
      tokens true a == tokens true b) := rfl

theorem scalarValid_equation (kind : NumberClass) (x : Scalar) :
    scalarValid kind x = (show Bool from
      let inRange := fun (lo hi : Int) =>
        match x.real with
        | .finite q => x.imag == .finite 0 && q.den == 1 && lo ≤ q.num && q.num ≤ hi
        | _ => false
      match kind with
      | .double | .single => true
      | .logical => inRange 0 1
      | .int8 => inRange (-128) 127
      | .uint8 => inRange 0 255
      | .int16 => inRange (-32768) 32767
      | .uint16 => inRange 0 65535
      | .int32 => inRange (-(2^31)) (2^31-1)
      | .uint32 => inRange 0 (2^32-1)
      | .int64 => inRange (-(2^63)) (2^63-1)
      | .uint64 => inRange 0 (2^64-1)) := rfl

theorem validShape_equation (dims : List Nat) (n : Nat) :
    validShape dims n = (show Bool from
      dims.length ≥ 2 && dims.foldl Nat.mul 1 == n) := rfl

theorem realScalar_equation (v : Value) :
    realScalar v = (show Option Rat from
      match v with
      | .numbers _ _ [x] =>
        if shape v == [1,1] && x.imag == .finite 0 && wellFormed v then
          match x.real with
          | .finite q => some q
          | _ => none
        else none
      | _ => none) := rfl

theorem integerValue_equation (v : Value) :
    integerValue v = (show Option Int from
      do
      let q ← realScalar v
      guard (q.den = 1)
      pure q.num) := rfl

theorem serialize_equation (args : Args) :
    serialize args = (show Value from
      let xs := args.flatMap (fun (name,v) => [Value.text name,v])
      .cell [1,xs.length] xs) := rfl

theorem findValue_equation (key : String) (items : List Value) :
    findValue key items = (show Option Value from
      ((pairValues items).find? (fun pair => strcmp pair.1 key)).map Prod.snd) := rfl

theorem missingValue_equation :
    missingValue  = (show Value from
      .numbers .double [1,1] [{real := .nan}]) := rfl

theorem getVar_equation (key : String) (args : Value) :
    getVar key args = (show Value from
      lookupValue key ((tokens true args).length + 1) args) := rfl

theorem fallback_equation :
    fallback  = (show Args from
      [("drawing_version",digit 10),("output0",.text "cos"),("output1",.text "-sin"),
       ("indep_theta",.text "off"),("phase",digit 0),("fraction",digit 3),("store",digit 3),
       ("table_bits",digit 5),("n_bits",digit 18),("bin_pt",digit 17),("bram_latency",digit 2),
       ("add_latency",digit 1),("mux_latency",digit 1),("neg_latency",digit 1),("conv_latency",digit 1),
       ("floating_point",.text "0"),("float_type",.text "single"),("exp_width",digit 8),
       ("frac_width",digit 24),("pack",.text "off"),("bram",.text "BRAM"),("misc",.text "off"),
       ("reg_retiming",.text "on"),("init_version",digit 4),("vmc_parameter_version",digit 3)]) := rfl

theorem stateArgs_equation (args : Args) :
    stateArgs args = (show Args from
      ("defaults",serialize fallback) :: args) := rfl

theorem callbackOrder_equation :
    callbackOrder  = (show List String from
      ["output0","output1","indep_theta","phase","fraction","table_bits","n_bits","bin_pt",
       "floating_point","float_type","exp_width","frac_width","bram_latency","add_latency",
       "mux_latency","neg_latency","conv_latency","store","pack","bram","misc"]) := rfl

theorem maskCallback_equation (fields : Args) :
    maskCallback fields = (show Args from
      callbackOrder.map (fun key => (key,(fields.lookup key).getD missingValue))) := rfl

theorem maskDefaults_equation :
    maskDefaults  = (show Args from
      [("output0",.text "sin"),("output1",.text "cos"),("indep_theta",.text "off"),
       ("phase",digit 0),("fraction",digit 0),("table_bits",digit 0),("n_bits",digit 18),
       ("bin_pt",digit 17),("floating_point",digit 0),("float_type",digit 1),("exp_width",digit 8),
       ("frac_width",digit 24),("store",digit 0),("pack",.text "off"),("bram",.text "BRAM"),
       ("misc",.text "off"),("bram_latency",digit 1),("add_latency",digit 1),("mux_latency",digit 1),
       ("neg_latency",digit 1),("conv_latency",digit 1)]) := rfl

theorem enableUpdates_equation (floatingCallback floating custom : Bool) :
    enableUpdates floatingCallback floating custom = (show List (String × Bool) from
      let widths := if floatingCallback then floating && custom else custom
      (if floatingCallback then [("float_type",floating)] else []) ++
        [("exp_width",widths),("frac_width",widths)] ++
        (if floatingCallback then [("n_bits",!floating),("bin_pt",!floating)] else [])) := rfl

theorem parseWave_equation (v : Value) :
    parseWave v = (show Option Wave from
      if strcmp v "cos" then some .cos else if strcmp v "sin" then some .sin
      else if strcmp v "-cos" then some .negCos else if strcmp v "-sin" then some .negSin
      else none) := rfl

theorem enabled_equation (v : Value) :
    enabled v = (show Option Bool from
      if strcmp v "on" then some true else if strcmp v "off" then some false else none) := rfl

theorem floatSelection_equation (flag kind : Value) :
    floatSelection flag kind = (show Format from
      if strcmpi flag "on" || strcmpi flag "1" || isequal flag (digit 1) then
        if strcmpi kind "custom" || strcmpi kind "2" || isequal kind (digit 2) then .custom else .single
      else .fixed) := rfl

theorem validSelection_equation (v : Value) :
    validSelection v = (show Bool from
      (charUnits v).isSome || (realScalar v).isSome) := rfl

theorem decodeArgs_equation (args : Args) :
    decodeArgs args = (show Option RawConfig from
      do
      let state := serialize (stateArgs args)
      guard (wellFormed state)
      let field := fun key => getVar key state
      let out0 ← parseWave (field "output0")
      let out1 ← if strcmp (field "output1") "none" then some none else
        (parseWave (field "output1")).map some
      let independent ← enabled (field "indep_theta")
      let phase ← realScalar (field "phase")
      let fraction ← integerValue (field "fraction")
      let store ← integerValue (field "store")
      let size ← integerValue (field "table_bits")
      let width ← integerValue (field "n_bits")
      let point ← integerValue (field "bin_pt")
      let bram ← integerValue (field "bram_latency")
      let add ← integerValue (field "add_latency")
      let mux ← integerValue (field "mux_latency")
      let neg ← integerValue (field "neg_latency")
      let conv ← integerValue (field "conv_latency")
      let pack ← enabled (field "pack")
      let mem := field "bram"
      guard (strcmp mem "BRAM" || strcmp mem "distributed RAM")
      let misc ← enabled (field "misc")
      let flag := field "floating_point"
      let kind := field "float_type"
      guard (validSelection flag && validSelection kind)
      let exp ← integerValue (field "exp_width")
      let frac ← integerValue (field "frac_width")
      pure {
        output0 := out0, output1 := out1, indepTheta := independent, phaseNumerator := phase.num,
        phaseDenominator := phase.den, fraction := fraction, store := store, tableBits := size,
        width := width, binaryPoint := point, bramLatency := bram, addLatency := add,
        muxLatency := mux, negLatency := neg, convLatency := conv, packed := pack, misc := misc,
        memory := if strcmp mem "BRAM" then .block else .distributed,
        format := floatSelection flag kind, expWidth := exp, fracWidth := frac}) := rfl

theorem setField_equation (fields : Args) (item : String × Value) :
    setField fields item = (show Args from
      (fields.filter (fun kv => kv.1 != item.1)) ++ [item]) := rfl

theorem saveState_equation (library : Bool) (hashcell : Value → Nat) (state : Args) :
    saveState library hashcell state = (show Saved from
      let args := serialize state
      { hash := if library then none else some (hashcell args),
        version := if library then missingValue else digit 3,
        snapshot := if library then .cell [0,0] [] else args,
        parameters := some (state.foldl setField []), persistent := true }) := rfl

theorem invalidateState_equation (saved : Option Saved) :
    invalidateState saved = (show Option Saved from
      saved.map (fun old => if old.parameters.isSome && old.hash.isSome then
        {old with hash := none} else old)) := rfl

theorem parameterMatches_equation (fields : Args) (item : String × Value) :
    parameterMatches fields item = (show Bool from
      match fields.lookup item.1 with
      | none => false
      | some v => classOf v == classOf item.2 && isequaln v item.2) := rfl

theorem sameState_equation (hashcell : Value → Nat) (saved : Saved) (state : Args) :
    sameState hashcell saved state = (show Bool from
      let args := serialize state
      isequal saved.version (digit 3) && saved.hash == some (hashcell args) &&
        sameValues saved.snapshot args) := rfl

theorem sameStateExact_equation (hashcell : Value → Nat) (saved : Option Saved) (state : Args) :
    sameStateExact hashcell saved state = (show Bool from
      match saved with
      | none => false
      | some old =>
        sameState hashcell old state &&
        match old.parameters with
        | none => false
        | some fields =>
          (fields.map Prod.fst).eraseDups.length == fields.length &&
          fields.length == state.length && state.all (parameterMatches fields)) := rfl

theorem maskDisplay_equation (c : Config) :
    maskDisplay c = (show Display from
      if c.tableBits = 0 then ⟨[],[],none⟩ else
      let latency := c.addLatency + c.muxLatency + c.convLatency + c.bramLatency +
        c.negLatency + c.muxLatency + (if c.format = .fixed then 0 else c.convLatency)
      ⟨[(1,"theta")] ++ (if c.indepTheta then [(2,"theta2")] else []) ++
          (if c.misc then [(if c.indepTheta then 3 else 2,"misci")] else []),
       [(1,outputName c false)] ++ (if c.hasSecond then [(2,outputName c true)] else []) ++
          (if c.misc then [(if c.hasSecond then 3 else 2,"misco")] else []),some latency⟩) := rfl

theorem uniqueHandles_equation (existing : List Existing) (parent : List String) (name : String) :
    uniqueHandles existing parent name = (show List Nat from
      let hits := existing.filter (fun x => x.parent == parent && x.name == name)
      (hits.map Existing.handle).foldr insertHandle []) := rfl

theorem builtInSource_equation (kind : String) :
    builtInSource kind = (show String from
      if kind = "SubSystem" ∨ kind = "S-Function" then "" else "built-in/" ++ kind) := rfl

theorem linkSource_equation (link : Link) :
    linkSource link = (show String from
      match link with
      | .inactive s | .resolved s => s
      | .builtin kind => builtInSource kind
      | .implicitLink s kind => if s.isEmpty then builtInSource kind else s
      | .other => "") := rfl

theorem reuseBlock_equation (existing : List Existing) (parent : List String) (name ref : String)
    (link : Nat → Link) (force : Bool) :
    reuseBlock existing parent name ref link force = (show Reuse from
      match uniqueHandles existing parent name with
      | [] => .create
      | [h] =>
        if ((linkSource (link h)).replace "\n" " ").toLower == ref.toLower || force
        then .update h else .replace h
      | _ => .multiple) := rfl

theorem escapeName_equation (name : String) :
    escapeName name = (show String from
      name.replace "/" "//") := rfl

theorem legacyDisplay_equation (display : List String) :
    legacyDisplay display = (show Bool from
      display != currentTokens && (display == stockTokens || display == previousTokens)) := rfl

theorem hasConflict_equation (ctx : Context) (g : Graph) :
    hasConflict ctx g = (show Bool from
      (inventory g.nodes).any (fun (path,ref,_,_) =>
        match path.reverse with
        | [] => false
        | name :: parents => reuseBlock ctx.existing parents.reverse name ref ctx.link ctx.force == .multiple)) := rfl

theorem stopBefore_equation (ctx : Context) (why : Outcome) (actions : List Action) :
    stopBefore ctx why actions = (show Result from
      ⟨why,ctx.saved,ctx.display,actions,none⟩) := rfl

theorem redraw_equation (ctx : Context) (state : Args) (resolution : RawResolution) :
    redraw ctx state resolution = (show Result from
      let legacy := legacyDisplay ctx.display
      let next := if legacy then currentTokens else ctx.display
      let steps := [.checkMask,.emptyCheck,.checkCache,.invalidate,.munge] ++
          (if legacy then [Action.migrate] else []) ++ [.resolve,.invalidate,.deleteLines]
      let expired := invalidateState (invalidateState ctx.saved)
      let saved := saveState ctx.library ctx.hashcell state
      match resolution with
      | .adapterInvalid e => stopBefore ctx (.invalid e) [.checkMask,.emptyCheck]
      | .sourceFault e => ⟨.obstruction e,expired,next,steps ++ [.draw],none⟩
      | .empty => ⟨.cleared,saved,next,steps ++ [.clean,.clearAttributes,.save],some {}⟩
      | .active c =>
        let graph := sourceGraph c
        if hasConflict ctx graph then ⟨.duplicate,expired,next,steps ++ [.draw],none⟩
        else ⟨.drawn c,saved,next,steps ++ [.draw,.clean,.renumber,.clearAttributes,.save],some graph⟩) := rfl

theorem cachedOrRedraw_equation (ctx : Context) (args : Args) (resolution : RawResolution) :
    cachedOrRedraw ctx args resolution = (show Result from
      let state := stateArgs args
      if sameStateExact ctx.hashcell ctx.saved state && !legacyDisplay ctx.display then
        stopBefore ctx .hit [.checkMask,.emptyCheck,.checkCache]
      else redraw ctx state resolution) := rfl

theorem emptyFailure_equation (ctx : Context) (args : Args) :
    emptyFailure ctx args = (show Bool from
      (stateArgs args).any (fun (name,v) => (shape v).contains 0 && ctx.emptyErrors.contains name)) := rfl

theorem initializeMask_equation (ctx : Context) (args : Args) :
    initializeMask ctx args = (show Result from
      if ctx.maskType != "cosin" then stopBefore ctx .wrongMask [.checkMask]
      else if emptyFailure ctx args then stopBefore ctx .badEmpty [.checkMask,.emptyCheck]
      else match decodeArgs args with
        | none => stopBefore ctx .badArgument [.checkMask,.emptyCheck]
        | some r =>
          match resolveRaw r with
          | .adapterInvalid e => stopBefore ctx (.invalid e) [.checkMask,.emptyCheck]
          | other => cachedOrRedraw ctx args other) := rfl

end Casper.Blocks.CosinFamily

namespace Casper.Blocks.CosinFamily
namespace Simulink
open Casper.Simulink

open Casper.HW

/-- Keep the requested one-based port numbers, including optional theta2
and the arbitrary-width misc path. -/
def inputs (c : Config) (misc : Ty) : Ports :=
  ⟨{p : Nat // p ∈ inputPorts c}, fun p =>
    if p.val = miscInputPort c then misc else unsignedTy c.tableBits, c.tableBits != 0⟩

def outputs (c : Config) (misc : Ty) : Ports :=
  let data := if c.format = .fixed then signedTy c.width c.binaryPoint else packed (outputWordWidth c)
  ⟨{p : Nat // p ∈ outputPorts c}, fun p =>
    if p.val = (if c.hasSecond then 3 else 2) then misc else data, c.tableBits != 0⟩

def encode {c : Config} {misc : Ty} (x : Stream (inputs c misc)) : Inputs Nat :=
  fun p t => if h : p ∈ inputPorts c then
    let bits := ((x t).data ⟨p, h⟩).toNat
    some (if p = miscInputPort c then .misc bits else .address bits)
  else none

def frame (c : Config) (misc : Ty) (y : Nat → Option (Output Nat)) (pulse : Bool) :
    PortFrame (outputs c misc) :=
  ⟨fun i => match y i.val with
    | some (.data v) => BitVec.ofNat _ v.bits
    | some (.misc v) => BitVec.ofNat _ v.value
    | none => 0, pulse⟩

def block (c : Config) (coeff : Coefficients) (misc : Ty) :
    SimulinkBlock (inputs c misc) (outputs c misc) :=
  ⟨fun x t => frame c misc (fun p =>
      outputAt (generate c (constructedImages c coeff)) (encode x) 0 p t)
    (pipeline false (pulses x) (totalLatency c) t)⟩

theorem spec (c : Config) (coeff : Coefficients) (misc : Ty) :
    Spec (block c coeff misc) (fun x t => frame c misc
      (fun p => publicSpec c (constructedImages c coeff) (encode x) 0 p t)
      (history false (pulses x) (totalLatency c) t)) := by
  intro x
  funext t
  simp only [block, outputAt_eq_publicSpec, pipeline_eq_history]

theorem sync (c : Config) (coeff : Coefficients) (misc : Ty) (h : c.tableBits ≠ 0) :
    SyncContract (block c coeff misc) (totalLatency c) := by
  have hi : (inputs c misc).hasSync = true := by simp [inputs, h]
  refine ⟨hi, hi, fun x => ?_⟩
  rw [spec c coeff misc x]
  funext t
  change ((outputs c misc).hasSync && history false (pulses x) (totalLatency c) t) = _
  rw [show (outputs c misc).hasSync = true from hi, Bool.true_and]
  unfold history shift
  repeat (first | split | rfl | omega)

end Simulink
end Casper.Blocks.CosinFamily
