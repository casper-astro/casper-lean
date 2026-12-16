import CasperLean.Blocks.FirTapAsyncArithmetic
import CasperLean.Blocks.FirTapAsyncPipeline

/-!
# The resolved `casper_library_downconverter/fir_tap_async` circuit

This interpreter uses the clock recurrence `pipeState`, with outputs sampled
before the current clock's simultaneous register update.  It is not
`Netlist.run`.  Arithmetic primitive choices omitted by the MATLAB initializer
are explicit in `Policies`; no vendor defaults or MATLAB evaluation are assumed.

The public generator has an empty width-zero configuration.  Active single taps
have two data inputs, two one-enabled-event bypass outputs, and two products.
Double taps add `a+c` and `b+d` (or the explicitly resolved AddSub operation)
before multiplying and add the `c_out`/`d_out` bypass outputs. `dv_in` is present
only when the mask string is exactly `"on"`; it gates every stateful child.
There is no reset, ready, valid-output, or backpressure port.  A zero-latency
arithmetic path remains combinational on disabled clocks.

Wide 64-bit coefficients have source-level validation before cache lookup.
The resolved adapter separately rejects negative active widths and latencies.
-/

namespace CasperLean.FirTapAsync

/-- Scalar MATLAB classes. The small-integer case represents lossless casts
    through 32 bits. Numeric values are resolved dyadics. -/
inductive TapFactor where
  | numeric (x : Fixed)
  | small (x : Int)
  | int64 (x : Int64)
  | uint64 (x : UInt64)
  deriving DecidableEq, Repr

def factorValue : TapFactor → Fixed
  | .numeric x => x
  | .small x => ⟨x, 0⟩
  | .int64 x => ⟨x.toInt, 0⟩
  | .uint64 x => ⟨x.toNat, 0⟩

/-- An integer round-trips through binary64 iff the bits below its
    53-significant-bit window vanish. MATLAB's saturating cast at intmax
    can hide loss, so test both maxima explicitly. -/
def losesBits (n : Int) : Bool :=
  n.natAbs % 2 ^ (n.natAbs.log2 - 52) != 0

def needsWords : TapFactor → Bool
  | .int64 x => x == Int64.maxValue || losesBits x.toInt
  | .uint64 x => x == 18446744073709551615 || losesBits x.toNat
  | _ => false

inductive Drive where
  | plain
  | cast
  | words (integer : Int)
  deriving DecidableEq, Repr

def driveFor (factor : TapFactor) (width : Int) : Drive :=
  if width ≠ 0 ∧ needsWords factor then .words (factorValue factor).code
  else match factor with
    | .numeric _ => .plain
    | _ => .cast

def highWord (n : Int) : Int := (n / 4294967296) % 8589934592
def lowWord (n : Int) : Int := n % 4294967296

def signedConcat (hi lo : Int) : Int :=
  let bits := hi * 4294967296 + lo
  if bits ≥ 18446744073709551616 then bits - 36893488147419103232 else bits

/-- The upper constant carries 33 bits, including the sign extension.
    Unsigned inputs with bit 63 set stay positive after reinterpretation. -/
theorem signedConcat_exact (n : Int) (lo : -9223372036854775808 ≤ n)
    (hi : n < 18446744073709551616) :
    0 ≤ highWord n ∧ highWord n < 8589934592 ∧
    0 ≤ lowWord n ∧ lowWord n < 4294967296 ∧
    signedConcat (highWord n) (lowWord n) = n := by
  unfold highWord lowWord signedConcat
  dsimp only
  split <;> omega

/-- Class tags preserve class-only changes in the ordered scalar mask.
    The resolved width and point also carry the remaining raw attribute
    checks (numeric or logical, scalar, real, finite and integral). -/
structure ScalarTags where
  factor : String := "double"
  add : String := "double"
  mult : String := "double"
  width : String := "double"
  point : String := "double"
  deriving DecidableEq, Repr

structure Params where
  factor : TapFactor
  tags : ScalarTags := {}
  widthAttributes : Bool := true
  pointAttributes : Bool := true
  addLatency : Int
  multLatency : Int
  coeffBitWidth : Int
  coeffBinPt : Int
  asyncSetting : String
  dblSetting : String
  deriving DecidableEq, Repr

/-- Values in the generated enclosing library mask, not initializer fallbacks. -/
def libraryDefaults : Params :=
  { factor := .numeric ⟨1, 0⟩, addLatency := 1, multLatency := 2,
    coeffBitWidth := 0, coeffBinPt := 24, asyncSetting := "off", dblSetting := "off" }

/-- Both actual MATLAB initializers use the empty defaults cell array. -/
def initializerFallbacks : List (String × String) := []

structure LanePolicy where
  addFull : Bool
  subtract : Bool
  addRounding : Quantization
  addOverflow : Overflow
  multFull : Bool
  multSigned : Bool
  multRounding : Quantization
  multOverflow : Overflow
  deriving DecidableEq, Repr

/-- The AddSub initializer fixes these three settings when explicit precision
    is selected. At full precision they do not narrow the result. -/
def LanePolicy.addPrecision (p : LanePolicy) : Precision :=
  if p.addFull then .full
  else .quantized ⟨18, 16, true⟩ p.addRounding p.addOverflow

/-- Mult fixes width 18 and binary point 17, but not precision or signedness. -/
def LanePolicy.multPrecision (p : LanePolicy) : Precision :=
  if p.multFull then .full
  else .quantized ⟨18, 17, p.multSigned⟩ p.multRounding p.multOverflow

structure Policies where
  /-- Retained for callers sharing Policies. Both tap paths force signed. -/
  coeffSigned : Bool
  coeffRounding : Quantization
  coeffOverflow : Overflow
  realLane : LanePolicy
  imagLane : LanePolicy
  deriving DecidableEq, Repr

/-- A useful mathematical witness, explicitly not an inferred vendor default. -/
def exactPolicies : Policies :=
  { coeffSigned := true
    coeffRounding := .nearestEven
    coeffOverflow := .saturate
    realLane :=
      { addFull := true
        subtract := false
        addRounding := .truncate
        addOverflow := .wrap
        multFull := true
        multSigned := true
        multRounding := .truncate
        multOverflow := .wrap }
    imagLane :=
      { addFull := true
        subtract := false
        addRounding := .truncate
        addOverflow := .wrap
        multFull := true
        multSigned := true
        multRounding := .truncate
        multOverflow := .wrap } }

structure Config where
  asyncOps : Bool
  doubled : Bool
  addLatency : Nat
  multLatency : Nat
  coeffFormat : WordFormat
  coefficient : Fixed
  policies : Policies
  drive : Drive := .plain
  deriving DecidableEq, Repr

inductive ResolveError where
  | negativeCoefficientWidth
  | negativeMultLatency
  | negativeAddLatency
  | directDoubleOnSingle
  | wrongMaskType
  | invalidWideWidth
  | invalidWidePoint
  deriving DecidableEq, Repr

inductive Resolved where
  | empty
  | active (config : Config)
  deriving DecidableEq, Repr

def makeConfig (p : Params) (policies : Policies) (doubled : Bool) : Config :=
  let format : WordFormat := ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
  let drive := driveFor p.factor p.coeffBitWidth
  let coeff := match drive with
    | .words n => applyPrecision (.quantized format .nearestAway .saturate)
        ⟨signedConcat (highWord n) (lowWord n), 0⟩
    | _ => applyPrecision (.quantized format policies.coeffRounding policies.coeffOverflow)
        (factorValue p.factor)
  { asyncOps := p.asyncSetting == "on", doubled := doubled,
    addLatency := if doubled then p.addLatency.toNat else 0,
    multLatency := p.multLatency.toNat, coeffFormat := format,
    coefficient := coeff, policies := policies, drive := drive }

/-- Only a nonempty wide-word request invokes validateattributes. -/
def wordError (p : Params) : Option ResolveError :=
  if p.coeffBitWidth = 0 ∨ needsWords p.factor = false then none
  else if !p.widthAttributes || p.coeffBitWidth < 1 || 4096 < p.coeffBitWidth then
    some .invalidWideWidth
  else if !p.pointAttributes then some .invalidWidePoint
  else none

/-- The adapter runs only on a miss, after the source validation. -/
def resolveBody (p : Params) (policies : Policies) (doubled : Bool) :
    Except ResolveError Resolved :=
  if p.coeffBitWidth = 0 then .ok .empty
  else if p.coeffBitWidth < 0 then .error .negativeCoefficientWidth
  else if p.multLatency < 0 then .error .negativeMultLatency
  else if doubled = true ∧ p.addLatency < 0 then .error .negativeAddLatency
  else .ok (.active (makeConfig p policies doubled))

def resolveDouble (p : Params) (policies : Policies) : Except ResolveError Resolved :=
  if let some e := wordError p then .error e
  else if p.dblSetting = "on" then resolveBody p policies true
  else .error .directDoubleOnSingle

def resolve (p : Params) (policies : Policies) : Except ResolveError Resolved :=
  if p.dblSetting = "on" then resolveDouble p policies
  else if let some e := wordError p then .error e
  else resolveBody p policies false

/-- The expression syntax tree keeps both exact integer halves, including
    for 64-bit values which fit a single Constant. Decimal leaves stand for
    mat2str(double(...),17) on the represented scalar values. -/
inductive CoeffText where
  | blank
  | decimal (x : Fixed)
  | shiftedSum (kind : String) (high low : Int)
  deriving DecidableEq, Repr

def coeffText (p : Params) : CoeffText :=
  if p.coeffBitWidth = 0 then .blank
  else
    let n := (factorValue p.factor).code
    match p.factor with
    | .int64 _ => .shiftedSum "int64" (n / 4294967296) (lowWord n)
    | .uint64 _ => .shiftedSum "uint64" (n / 4294967296) (lowWord n)
    | _ => .decimal (factorValue p.factor)

inductive MaskValue where
  | emptyCell
  | number (kind : String) (value : Int)
  | factor (kind : String) (value : TapFactor)
  | text (value : String)
  | expression (value : CoeffText)
  deriving DecidableEq, Repr

abbrev TapKey := List (String × MaskValue)

/-- Key lookup for the tap's name/value pairs, with the supplied defaults.
    none represents the missing-value NaN sentinel. -/
def getVar (name : String) (args defaults : TapKey) : Option MaskValue :=
  (args.lookup name).orElse fun _ => defaults.lookup name

def stateArgs (p : Params) : TapKey :=
  [("defaults", .emptyCell), ("fir_draw_version", .number "double" 1),
   ("factor", .factor p.tags.factor p.factor),
   ("add_latency", .number p.tags.add p.addLatency),
   ("mult_latency", .number p.tags.mult p.multLatency),
   ("coeff_bit_width", .number p.tags.width p.coeffBitWidth),
   ("coeff_bin_pt", .number p.tags.point p.coeffBinPt),
   ("async", .text p.asyncSetting), ("dbl", .text p.dblSetting),
   ("coeff_text", .expression (coeffText p))]

/-- A scalar UserData record. Missing, legacy and malformed cache data
    are represented by absent fields. The legacy hash may collide. -/
structure TapCache where
  version : Option Nat := none
  state : Option Nat := none
  snapshot : Option TapKey := none
  parameters : Option TapKey := none
  persistent : Bool := false
  deriving DecidableEq, Repr

abbrev TapHash := TapKey → Nat

def cacheHit (hash : TapHash) (old : TapCache) (p : Params) : Bool :=
  let key := stateArgs p
  old.version == some 3 && old.state == some (hash key) &&
    old.snapshot == some key &&
    (old.parameters.bind fun args => getVar "coeff_text" args []) ==
      some (.expression (coeffText p))

def invalidate (old : TapCache) : TapCache :=
  if old.parameters.isSome && old.state.isSome then { old with state := none } else old

def saveTap (hash : TapHash) (library : Bool) (p : Params) : TapCache :=
  let key := stateArgs p
  if library then { parameters := some key, persistent := true }
  else ⟨some 3, some (hash key), some key, some key, true⟩

inductive DrawPlan where
  | reject (e : ResolveError)
  | retain
  | rebuild (doubled : Bool)
  deriving DecidableEq, Repr

/-- Exactly one initializer owns the cache on the same block. A direct
    double call with dbl off can return on a hit before the mode error. -/
def planTap (doubled : Bool) (hash : TapHash) (old : TapCache) (p : Params) : DrawPlan :=
  if let some e := wordError p then .reject e
  else if cacheHit hash old p then .retain
  else if doubled && p.dblSetting != "on" then .reject .directDoubleOnSingle
  else .rebuild doubled

def planDouble (mask : String) (hash : TapHash) (old : TapCache) (p : Params) : DrawPlan :=
  if mask ≠ "fir_tap_async" then .reject .wrongMaskType
  else planTap true hash old p

def planPublic (mask : String) (hash : TapHash) (old : TapCache) (p : Params) : DrawPlan :=
  if mask ≠ "fir_tap_async" then .reject .wrongMaskType
  else if p.dblSetting = "on" then planDouble mask hash old p
  else planTap false hash old p

def finishTap (existing : Resolved) (p : Params) (q : Policies) :
    DrawPlan → Except ResolveError Resolved
  | .reject e => .error e
  | .retain => .ok existing
  | .rebuild d => resolveBody p q d

def resolveFrontend (mask : String) (hash : TapHash) (old : TapCache)
    (existing : Resolved) (p : Params) (q : Policies) : Except ResolveError Resolved :=
  finishTap existing p q (planPublic mask hash old p)

def resolveDoubleFrontend (mask : String) (hash : TapHash) (old : TapCache)
    (existing : Resolved) (p : Params) (q : Policies) : Except ResolveError Resolved :=
  finishTap existing p q (planDouble mask hash old p)

/-- The two observable cache checkpoints are immediately before the first
    line deletion and after the attempt. completed means cleanup succeeded. -/
def cacheTrace (hash : TapHash) (old : TapCache) (p : Params) (library completed : Bool) :
    DrawPlan → TapCache × TapCache
  | .rebuild _ =>
    let expired := invalidate old
    (expired, if completed then saveTap hash library p else expired)
  | _ => (old, old)

/-- Direct child selection after a depth-one name search. The environment
    supplies the canonical parent, block kind, handle and normalized template
    comparison. Duplicate search hits for one handle are harmless. -/
structure SearchHit where
  block : Bool
  parent : String
  handle : Nat

inductive ReuseAction where
  | create (path : String)
  | configure (handle : Nat)
  | replace (handle : Nat) (path : String)
  | multiple
  deriving DecidableEq, Repr

def reuseChild (parent name : String) (hits : List SearchHit)
    (matchesTemplate : Nat → Bool) (forceReuse : Bool) : ReuseAction :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  let handles := (hits.filter (fun h => h.block && h.parent == parent)).map SearchHit.handle
  match handles.eraseDups with
  | [] => .create path
  | [id] => if matchesTemplate id || forceReuse then .configure id else .replace id path
  | _ => .multiple

structure Frame where
  a : Fixed
  b : Fixed
  c : Fixed
  d : Fixed
  deriving DecidableEq, Repr

structure Pair where
  real : Fixed
  imag : Fixed
  deriving DecidableEq, Repr

structure Initial where
  bypass : PipeState Frame
  adder : PipeState Pair
  multiplier : PipeState Pair

structure Output where
  bypass : Frame
  arithmetic : Pair
  deriving DecidableEq, Repr

/-- Verification-only origin labels. `none` records initial state; it is not a
    valid-output signal and does not suppress physical initialized data. -/
structure Origins where
  bypass : Option Nat
  arithmetic : Option Nat
  deriving DecidableEq, Repr

def enable (c : Config) (dv : Nat → Bool) (t : Nat) : Bool := !c.asyncOps || dv t

def directPair (x : Frame) : Pair := ⟨x.a, x.b⟩

def secondOperand (p : LanePolicy) (x : Fixed) : Fixed :=
  if p.subtract then ⟨-x.code, x.point⟩ else x

def addFrame (c : Config) (x : Frame) : Pair :=
  { real := add c.policies.realLane.addPrecision x.a
      (secondOperand c.policies.realLane x.c),
    imag := add c.policies.imagLane.addPrecision x.b
      (secondOperand c.policies.imagLane x.d) }

def mulPair (c : Config) (x : Pair) : Pair :=
  { real := mul c.policies.realLane.multPrecision c.coefficient x.real,
    imag := mul c.policies.imagLane.multPrecision c.coefficient x.imag }

def preAdder (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : Pair :=
  if c.doubled then
    pipeOut c.addLatency initial.adder (enable c dv) (fun n => addFrame c (input n)) t
  else directPair (input t)

/-- Concrete generated-circuit interpreter. Each child is an executable enabled
    shift-register recurrence, and its arithmetic is concrete integer code. -/
def execute (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : Output :=
  { bypass := pipeOut 1 initial.bypass (enable c dv) input t,
    arithmetic := pipeOut c.multLatency initial.multiplier (enable c dv)
      (fun n => mulPair c (preAdder c initial dv input n)) t }

structure ExecutionState where
  bypass : PipeState Frame
  adder : Option (PipeState Pair)
  multiplier : PipeState Pair

/-- Internal state at a clock boundary. Only each child's configured finite
    prefix is observable; unused tails merely allow a uniform pipeline type. -/
def stateAt (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : ExecutionState :=
  { bypass := pipeState initial.bypass (enable c dv) input t,
    adder := if c.doubled then some
      (pipeState initial.adder (enable c dv) (fun n => addFrame c (input n)) t)
      else none,
    multiplier := pipeState initial.multiplier (enable c dv)
      (fun n => mulPair c (preAdder c initial dv input n)) t }

def arithmeticDelay (c : Config) : Nat :=
  (if c.doubled then c.addLatency else 0) + c.multLatency

def adderOrigin (c : Config) (dv : Nat → Bool) (t : Nat) : Option Nat :=
  if c.doubled then pipeOut c.addLatency (fun _ => none) (enable c dv) some t
  else some t

def origins (c : Config) (dv : Nat → Bool) (t : Nat) : Origins :=
  { bypass := pipeOut 1 (fun _ => none) (enable c dv) some t,
    arithmetic := pipeOut c.multLatency (fun _ => none) (enable c dv)
      (adderOrigin c dv) t }

/-- Literal numerical specification of the pre-adder, independent of `add` and
    `addExact`. Primitive conversion is covered by the arithmetic module. -/
def specAddLane (p : LanePolicy) (a b : Fixed) : Fixed :=
  let point := max a.point b.point
  let bcode := if p.subtract then -b.code else b.code
  applyPrecision p.addPrecision
    ⟨a.code * powerTwo (point - a.point).toNat +
      bcode * powerTwo (point - b.point).toNat, point⟩

def specAddFrame (c : Config) (x : Frame) : Pair :=
  ⟨specAddLane c.policies.realLane x.a x.c,
    specAddLane c.policies.imagLane x.b x.d⟩

/-- Literal numerical specification independent of `mul` and `mulExact`. -/
def specMulPair (c : Config) (x : Pair) : Pair :=
  { real := applyPrecision c.policies.realLane.multPrecision
      ⟨c.coefficient.code * x.real.code, c.coefficient.point + x.real.point⟩,
    imag := applyPrecision c.policies.imagLane.multPrecision
      ⟨c.coefficient.code * x.imag.code, c.coefficient.point + x.imag.point⟩ }

def specPreAdder (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : Pair :=
  if c.doubled then
    pipeSpec c.addLatency initial.adder (enable c dv)
      (fun n => specAddFrame c (input n)) t
  else ⟨(input t).a, (input t).b⟩

/-- Independent history-indexed public contract. This definition never calls
    `execute`, `preAdder`, `pipeState`, `pipeOut`, `add`, or `mul`. -/
def spec (c : Config) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : Output :=
  { bypass := pipeSpec 1 initial.bypass (enable c dv) input t,
    arithmetic := pipeSpec c.multLatency initial.multiplier (enable c dv)
      (fun n => specMulPair c (specPreAdder c initial dv input n)) t }

def inputPorts (c : Config) : List String :=
  (if c.doubled then ["a", "b", "c", "d"] else ["a", "b"]) ++
    (if c.asyncOps then ["dv_in"] else [])

def outputPorts (c : Config) : List String :=
  if c.doubled then ["a_out", "b_out", "c_out", "d_out", "real", "imag"]
  else ["a_out", "b_out", "real", "imag"]

def publicValues (c : Config) (output : Output) : List Fixed :=
  if c.doubled then
    [output.bypass.a, output.bypass.b, output.bypass.c, output.bypass.d,
      output.arithmetic.real, output.arithmetic.imag]
  else [output.bypass.a, output.bypass.b, output.arithmetic.real, output.arithmetic.imag]

def runFamily (resolved : Resolved) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : List Fixed :=
  match resolved with
  | .empty => []
  | .active c => publicValues c (execute c initial dv input t)

def familySpec (resolved : Resolved) (initial : Initial) (dv : Nat → Bool)
    (input : Nat → Frame) (t : Nat) : List Fixed :=
  match resolved with
  | .empty => []
  | .active c => publicValues c (spec c initial dv input t)

structure Node where
  name : String
  primitive : String
  parameters : List (String × String)
  deriving DecidableEq, Repr

structure Graph where
  inputs : List String
  outputs : List String
  children : List Node
  wires : List (String × String)
  deriving DecidableEq, Repr

def enSetting (c : Config) : String := if c.asyncOps then "on" else "off"

def registerNode (c : Config) (name : String) : Node :=
  ⟨name, "xbsIndex_r4/Register", [("en", enSetting c)]⟩

def arithmeticEn (c : Config) (latency : Nat) : String :=
  if c.asyncOps && 0 < latency then "on" else "off"

def constantNode (c : Config) : Node :=
  ⟨if c.doubled then "coefficient" else "Constant", "xbsIndex_r4/Constant",
    [("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed (2's comp)"),
     ("const", if c.drive = .cast then "double(factor)" else "factor"),
     ("n_bits", "coeff_bit_width"), ("bin_pt", "coeff_bin_pt"), ("explicit_period", "on")]⟩

def coefficientNodes (c : Config) : List Node :=
  match c.drive with
  | .words n =>
    [⟨"coeff_high", "xbsIndex_r4/Constant",
      [("gui_display_data_type", "Fixed-point"), ("const", toString (highWord n)),
       ("arith_type", "Unsigned"), ("n_bits", "33"), ("bin_pt", "0"), ("explicit_period", "on")]⟩,
     ⟨"coeff_low", "xbsIndex_r4/Constant",
      [("gui_display_data_type", "Fixed-point"), ("const", toString (lowWord n)),
       ("arith_type", "Unsigned"), ("n_bits", "32"), ("bin_pt", "0"), ("explicit_period", "on")]⟩,
     ⟨"coeff_concat", "xbsIndex_r4/Concat", [("num_inputs", "2")]⟩,
     ⟨"coeff_signed", "xbsIndex_r4/Reinterpret",
      [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
       ("force_bin_pt", "on"), ("bin_pt", "0")]⟩,
     ⟨"coeff_format", "xbsIndex_r4/Convert",
      [("arith_type", "Signed  (2's comp)"), ("n_bits", "coeff_bit_width"),
       ("bin_pt", "coeff_bin_pt"), ("quantization", "Round  (unbiased: +/- Inf)"),
       ("overflow", "Saturate"), ("latency", "0")]⟩]
  | _ => [constantNode c]

def coeffPort (c : Config) : String :=
  match c.drive with
  | .words _ => "coeff_format/1"
  | _ => if c.doubled then "coefficient/1" else "Constant/1"

def coefficientWires (c : Config) : List (String × String) :=
  match c.drive with
  | .words _ =>
    [("coeff_high/1", "coeff_concat/1"), ("coeff_low/1", "coeff_concat/2"),
     ("coeff_concat/1", "coeff_signed/1"), ("coeff_signed/1", "coeff_format/1")]
  | _ => []

def multiplierNode (c : Config) (name : String) : Node :=
  ⟨name, "xbsIndex_r4/Mult",
    [("n_bits", "18"), ("bin_pt", "17"), ("latency", "mult_latency"),
      ("use_behavioral_HDL", "on"), ("use_rpm", "off"),
      ("placement_style", "Rectangular shape"), ("en", arithmeticEn c c.multLatency)]⟩

def adderNode (c : Config) (name : String) : Node :=
  ⟨name, "xbsIndex_r4/AddSub",
    [("latency", "add_latency"), ("arith_type", "Signed  (2's comp)"),
      ("n_bits", "18"), ("bin_pt", "16"), ("use_behavioral_HDL", "on"),
      ("use_rpm", "on"), ("en", arithmeticEn c c.addLatency)]⟩

def singleWires (port : String) : List (String × String) :=
  [("b/1", "Mult1/2"), ("b/1", "Register1/1"),
    ("a/1", "Mult0/2"), ("a/1", "Register0/1"),
    (port, "Mult1/1"), (port, "Mult0/1"),
    ("Mult0/1", "real/1"), ("Mult1/1", "imag/1"),
    ("Register0/1", "a_out/1"), ("Register1/1", "b_out/1")]

def doubleWires (port : String) : List (String × String) :=
  [("d/1", "AddSub1/2"), ("d/1", "Register3/1"),
    ("c/1", "AddSub0/2"), ("c/1", "Register2/1"),
    ("b/1", "AddSub1/1"), ("b/1", "Register1/1"),
    ("a/1", "AddSub0/1"), ("a/1", "Register0/1"),
    ("Register0/1", "a_out/1"), ("Register1/1", "b_out/1"),
    ("Register2/1", "c_out/1"), (port, "Mult0/1"),
    (port, "Mult1/1"), ("Register3/1", "d_out/1"),
    ("AddSub0/1", "Mult0/2"), ("Mult0/1", "real/1"),
    ("AddSub1/1", "Mult1/2"), ("Mult1/1", "imag/1")]

def enableWires (c : Config) : List (String × String) :=
  if c.asyncOps then
    [("dv_in/1", "Register0/2"), ("dv_in/1", "Register1/2")] ++
    (if c.doubled then [("dv_in/1", "Register2/2"), ("dv_in/1", "Register3/2")] else []) ++
    (if 0 < c.multLatency then [("dv_in/1", "Mult0/3"), ("dv_in/1", "Mult1/3")] else []) ++
    (if c.doubled && 0 < c.addLatency then [("dv_in/1", "AddSub0/3"), ("dv_in/1", "AddSub1/3")] else [])
  else []

/-- Source-prescribed behavioral nodes and connections. Coordinates and visual
    mask annotations are intentionally omitted because they do not affect execution. -/
def graph (c : Config) : Graph :=
  { inputs := inputPorts c, outputs := outputPorts c,
    children :=
      coefficientNodes c ++ [multiplierNode c "Mult0", multiplierNode c "Mult1",
        registerNode c "Register0", registerNode c "Register1"] ++
      (if c.doubled then [registerNode c "Register2", registerNode c "Register3",
        adderNode c "AddSub0", adderNode c "AddSub1"] else []),
    wires := coefficientWires c ++
      (if c.doubled then doubleWires (coeffPort c) else singleWires (coeffPort c)) ++ enableWires c }

def resolvedGraph : Resolved → Graph
  | .empty => ⟨[], [], [], []⟩
  | .active c => graph c

/-- The zero-width generated library state succeeds before any resolved
primitive legality checks, for either dispatch target. -/
theorem resolveBody_empty_contract (p : Params) (policies : Policies) (doubled : Bool)
    (h : p.coeffBitWidth = 0) : resolveBody p policies doubled = .ok .empty := by
  simp [resolveBody, h]

end CasperLean.FirTapAsync
