/- Scalar convert. The integer specification is independent of the callback,
   physical child settings and scheduling of the generated circuit. -/
import CasperLean.Blocks.Convert
import CasperLean.Core.FixedProofs

namespace Casper.Convert.Family
open Casper.Fixed Casper.HW

def quantizer (p : ConvertP) : Quant :=
  if p.binPtOut = p.binPtIn then .truncate else p.q

def chop (p : ConvertP) : ℕ := (p.binPtIn - p.binPtOut).toNat

def Admitted (p : ConvertP) : Prop :=
  0 ≤ p.binPtOut ∧ p.binPtOut ≤ p.binPtIn ∧ p.binPtIn ≤ 4095

instance (p : ConvertP) : Decidable (Admitted p) := by unfold Admitted; infer_instance

/-- Either optional pair can already be present. A redraw needing either
    missing path installs both. -/
structure Paths where
  parity : Bool := false
  widen : Bool := false
  deriving DecidableEq, Repr

def parityMode (q : Quant) : Bool := q == .roundEven || q == .roundOdd

def nativeMode (q : Quant) : Bool := q == .truncate || q == .roundInf

def extended (p : ConvertP) (old : Paths) : Prop :=
  old.parity ∨ p.binPtOut = 0 ∨ (53 < chop p ∧ old.widen = false)

instance (p : ConvertP) (old : Paths) : Decidable (extended p old) := by
  unfold extended; infer_instance

def SliceValid (p : ConvertP) (w : ℕ) (old : Paths := {}) : Prop :=
  0 < w ∧ (parityMode (quantizer p) = true →
    chop p < w ∨ (chop p = w ∧ extended p old))

instance (p : ConvertP) (w : ℕ) (old : Paths) : Decidable (SliceValid p w old) := by
  unfold SliceValid; infer_instance

/-- The extra bit at index w is the original sign. No data bit is
    prepended to the adder input. -/
def parityBit (w x d : ℕ) : ℕ :=
  if d = w then x / 2^(w-1) % 2 else x / 2^d % 2

def correction (q : Quant) (w x d : ℕ) : ℕ :=
  match q with
  | .roundEven => parityBit w x d
  | .roundOdd => 1 - parityBit w x d
  | .roundUp => 1
  | .roundZero => x / 2^(w-1) % 2
  | _ => 0

/-- Total bit-pattern formula. The ideal rounding theorem separately
    identifies the result for canonical signed words. -/
def unfitted (p : ConvertP) (w x : ℕ) : ℤ :=
  let q := quantizer p
  let d := chop p
  let z := ofBits true (w+1) (x*2 + correction q w x d)
  if q = .roundInf then Fixed.round .roundInf z (d+1)
  else (z + (if q = .truncate then 0 else (2:ℤ)^d - 1)) / 2^(d+1)

def word (p : ConvertP) (w x : ℕ) : ℕ :=
  toBits p.nBitsOut (fit p.o true p.nBitsOut (unfitted p w x))

def outputType (p : ConvertP) : Ty :=
  { w := p.nBitsOut, arith := .signed, bp := p.binPtOut }

def valueAt (p : ConvertP) (old : Paths) (input : Option TV) : Option TV := do
  let v ← input
  if SliceValid p v.ty.w old then pure ⟨outputType p, word p v.ty.w v.bits⟩ else none

def convertValue (p : ConvertP) : Option TV → Option TV := valueAt p {}

def sample (p : ConvertP) (input : ℕ → Option TV) (t : ℕ) (old : Paths := {}) : Option TV := do
  let _ ← valueAt p old (input t)
  if t < p.latency then pure ⟨outputType p, 0⟩ else valueAt p old (input (t-p.latency))

abbrev Streams := Array (Array (Option TV))

def inputAt (ins : Streams) (t : ℕ) : Option TV :=
  (ins[0]?.bind (·[t]?)).getD none

def specification (p : ConvertP) (old : Paths) (ins : Streams) (T : ℕ) : Streams :=
  if Admitted p then #[(List.range (T+1)).toArray.map fun t => sample p (inputAt ins) t old]
  else #[]

def sourceEvent (latency t : ℕ) : Option ℕ :=
  if latency ≤ t then some (t - latency) else none

inductive SourceOverflow | wrap | saturate | error
  deriving DecidableEq, Repr

def SourceOverflow.hardware : SourceOverflow → Ovf
  | .wrap | .error => .wrap
  | .saturate => .saturate

/-- Resolved mask parameters. The source's `impl` selector changes hardware
resource metadata, which the arithmetic primitive model erases. Width and
latency are resolved nonnegative integral values;
raw MATLAB expressions and vendor parameter rejection are separate boundaries. -/
structure Configuration where
  binPtIn : ℤ
  nBitsOut : ℕ
  binPtOut : ℤ
  q : Quant
  overflow : SourceOverflow
  latency : ℕ
  impl : ℤ := 0
  deriving Repr

def Configuration.model (c : Configuration) : ConvertP :=
  ⟨c.binPtIn, c.nBitsOut, c.binPtOut, c.q, c.overflow.hardware, c.latency⟩

/-- Exact resource-selector branch from `convert_init.m`. -/
def Configuration.behavioralHDL (c : Configuration) : Bool := c.impl == 2

/-- All selector values other than one choose Fabric, including raw integral
values outside the mask menu. All values other than two disable behavioral HDL. -/
def Configuration.hardwareSelection (c : Configuration) : String :=
  if c.impl = 1 then "DSP48" else "Fabric"

/-- The initializer always requests the pipelined implementation. -/
def Configuration.pipelined (_c : Configuration) : Bool := true

/-- Source library-mask defaults, distinct from the init function's sole
fallback default `latency = 2`. -/
def libraryDefaults : Configuration :=
  ⟨7, 4, 3, .truncate, .wrap, 4, 0⟩

def initializerLatencyDefault : ℕ := 2

theorem library_defaults_and_fallback :
    libraryDefaults = ⟨7,4,3,.truncate,.wrap,4,0⟩ ∧ initializerLatencyDefault = 2 :=
  ⟨rfl,rfl⟩

def resolveQuantization : String → Option Quant
  | "Truncate" => some .truncate
  | "Round  (unbiased: +/- Inf)" => some .roundInf
  | "Round  (unbiased: Even Values)" => some .roundEven
  | "Round  (unbiased: Zero)" => some .roundZero
  | "Round  (unbiased: Odd Values)" => some .roundOdd
  | "Round  (biased: Up)" => some .roundUp
  | "Round  (biased: Down)" => some .roundDown
  | _ => none

def resolveOverflow : String → Option SourceOverflow
  | "Wrap" => some .wrap
  | "Saturate" => some .saturate
  | "Error" => some .error
  | _ => none

/-- Integer-valued raw arguments remain integers until admission to the
resolved model. A negative width or latency is recorded as unrepresented,
not silently truncated to zero. This is a model admission procedure, not a
claim that MATLAB or a vendor setter rejects arguments in this order. -/
structure RawConfiguration where
  binPtIn : ℤ
  nBitsOut : ℤ
  binPtOut : ℤ
  quantization : String
  overflow : String
  latency : ℤ
  implementation : ℤ
  deriving Repr

def RawConfiguration.resolve (r : RawConfiguration) : Option Configuration := do
  if 0 ≤ r.binPtOut ∧ r.binPtOut ≤ r.binPtIn ∧ r.binPtIn ≤ 4095 ∧
      0 ≤ r.nBitsOut ∧ 0 ≤ r.latency then
    let q ← if r.binPtIn = r.binPtOut then some .truncate else resolveQuantization r.quantization
    let o ← resolveOverflow r.overflow
    pure ⟨r.binPtIn,r.nBitsOut.toNat,r.binPtOut,q,o,r.latency.toNat,r.implementation⟩
  else none

def Overflows (p : ConvertP) (width bits : ℕ) : Prop :=
  unfitted p width bits < lo true p.nBitsOut ∨
    hi true p.nBitsOut < unfitted p width bits

instance (p : ConvertP) (width bits : ℕ) : Decidable (Overflows p width bits) :=
  inferInstanceAs (Decidable (unfitted p width bits < lo true p.nBitsOut ∨
    hi true p.nBitsOut < unfitted p width bits))

/-- Arithmetic simulation observation for a conversion event. This does not
claim the timing of a vendor simulator's exception or a new hardware sideband. -/
inductive Observation where
  | generationRejected
  | absent
  | value (v : TV)
  | overflow (unfittedInteger : ℤ)
  deriving DecidableEq, Repr

def observe (c : Configuration) (input : Option TV) : Observation :=
  let p := c.model
  if ¬Admitted p then .generationRejected
  else match input with
    | none => .absent
    | some v =>
        if ¬SliceValid p v.ty.w then .absent
        else if c.overflow = .error ∧ Overflows p v.ty.w v.bits then
          .overflow (unfitted p v.ty.w v.bits)
        else .value ⟨outputType p, word p v.ty.w v.bits⟩

/- Executable circuit. The mode decoder supplies the physical slice,
   logic function, adder mode and display string in one place. -/
structure Mode where
  msb : Bool
  offset : ℕ
  gate : LogicFn
  adder : Quant
  label : String
  deriving Repr

def mode (q : Quant) (d : ℕ) : Mode :=
  match q with
  | .truncate => ⟨false,0,.nor,.truncate,"truncate"⟩
  | .roundInf => ⟨false,0,.nor,.roundInf,"round inf"⟩
  | .roundEven => ⟨false,d,.and,.truncate,"round even"⟩
  | .roundZero => ⟨true,0,.and,.truncate,"round zero"⟩
  | .roundOdd => ⟨false,d,.xor,.truncate,"round odd"⟩
  | .roundUp => ⟨false,0,.or,.truncate,"round half up"⟩
  | .roundDown => ⟨false,0,.nor,.truncate,"round half down"⟩

structure Bias where
  signed : Bool
  width : ℕ
  literal : ℤ
  deriving Repr

def bias (q : Quant) (d point : ℕ) : Bias :=
  if nativeMode q then ⟨false,point,0⟩
  else if d ≤ 53 then ⟨false,point,2^d-1⟩
  else ⟨true,d,-1⟩

def needUpgrade (p : ConvertP) (old : Paths) : Bool :=
  let q := quantizer p
  let d := chop p
  ((mode q d).offset > 0 && p.binPtOut == 0 && !old.parity) ||
    (!nativeMode q && d > 53 && !old.widen)

def installed (p : ConvertP) (old : Paths) : Paths :=
  if needUpgrade p old then ⟨true,true⟩ else old

structure Drawing where
  paths : Paths
  selector : Mode
  constant : Bias
  point : ℤ
  width : ℕ
  outPoint : ℤ
  policy : SourceOverflow
  delay : ℕ
  behavioral : Bool
  resource : String
  pipelined : Bool

def draw (c : Configuration) (old : Paths) : Drawing :=
  let q := quantizer c.model
  let d := chop c.model
  let point := c.binPtIn + 1
  ⟨installed c.model old,mode q d,bias q d point.toNat,point,c.nBitsOut,c.binPtOut,
    c.overflow,c.latency,c.behavioralHDL,c.hardwareSelection,c.pipelined⟩

def SourceOverflow.text : SourceOverflow → String
  | .error => "Error" | .wrap => "Wrap" | .saturate => "Saturate"

abbrev Params := List (String × String)
structure Child where
  name : String
  kind : String
  params : Params
  deriving Repr

def onOff (v : Bool) := if v then "on" else "off"

/-- Parameters in setter order. The inherited parameters appear in nodes. -/
def Drawing.setters (g : Drawing) : List (String × Params) :=
  [("bit",[("base0",if g.selector.msb then "MSB of Input" else "LSB of Input"),
           ("bit0",toString g.selector.offset)]),
   ("tweak_op",[("logical_function",g.selector.gate.str)]),
   ("almost_half",[("const",toString g.constant.literal),("gui_display_data_type","Fixed-point"),
    ("arith_type",if g.constant.signed then "Signed (2's comp)" else "Unsigned"),
    ("n_bits",toString g.constant.width),("bin_pt","0")])] ++
  (if g.paths.widen then [("bias_widen",[("n_bits",toString g.point)])] else []) ++
  [("force1",[("bin_pt",toString g.point)]),
   ("force2",[("force_arith_type","on"),("arith_type","Unsigned"),
      ("force_bin_pt","on"),("bin_pt",toString g.point)]),
   ("adder",[("n_bits",toString g.width),("bin_pt",toString g.outPoint),
    ("quantization",quantStr g.selector.adder),("overflow",g.policy.text),("latency",toString g.delay),
    ("use_behavioral_HDL",onOff g.behavioral),("hw_selection",g.resource),("pipelined",onOff g.pipelined)])]

def Drawing.nodes (g : Drawing) : List Child :=
  let child := fun name kind (params : Params) =>
    Child.mk name ("xbsIndex_r4/" ++ kind) (params ++ (g.setters.lookup name).getD [])
  [⟨"in","Inport",[("Port","1")]⟩,
   child "Reinterpret" "Reinterpret" [("force_arith_type","on"),("arith_type","Unsigned"),
     ("force_bin_pt","on"),("bin_pt","0")],
   child "Constant" "Constant" [("const","1"),("gui_display_data_type","Fixed-point"),
     ("arith_type","Unsigned"),("n_bits","1"),("bin_pt","0"),("explicit_period","off"),("period","1")],
   child "bit" "Slice" [("mode","Lower Bit Location + Width"),("nbits","1"),("boolean_output","off")],
   child "tweak_op" "Logical" [("inputs","2"),("en","off"),("latency","0"),("precision","Full"),
     ("align_bp","on")],
   child "Concat" "Concat" [("num_inputs","2")],
   child "almost_half" "Constant" [("explicit_period","off"),("period","1")],
   child "force1" "Reinterpret" [("force_arith_type","on"),("arith_type","Signed  (2's comp)"),
     ("force_bin_pt","on")],
   child "force2" "Reinterpret" [],
   child "adder" "AddSub" [("mode","Addition"),("precision","User Defined"),
     ("arith_type","Signed  (2's comp)"),("use_carryin","off"),("use_carryout","off"),("en","off")],
   ⟨"out","Outport",[("Port","1")]⟩] ++
  (if g.paths.widen then
    [child "bias_unsigned" "Reinterpret" [("force_arith_type","on"),("arith_type","Unsigned"),
      ("force_bin_pt","on"),("bin_pt","0"),("Position","[325 120 365 138]")],
     child "bias_widen" "Convert" [("arith_type","Unsigned"),("bin_pt","0"),("quantization","Truncate"),
      ("overflow","Wrap"),("latency","0"),("Position","[390 120 430 138]")]] else []) ++
  (if g.paths.parity then
    [child "parity_sign" "Slice" [("mode","Upper Bit Location + Width"),("bit1","0"),
      ("base1","MSB of Input"),("nbits","1"),("boolean_output","off"),("Position","[55 145 95 163]")],
     child "parity_input" "Concat" [("num_inputs","2"),("Position","[125 145 165 185]")]] else [])

abbrev Edge := String × ℕ × String × ℕ

def Drawing.wires (g : Drawing) : List Edge :=
  [("in",1,"Reinterpret",1),("Reinterpret",1,"Concat",1),("bit",1,"tweak_op",1),
   ("Constant",1,"tweak_op",2),("tweak_op",1,"Concat",2),("Concat",1,"force1",1),
   ("force1",1,"adder",1),("force2",1,"adder",2),("adder",1,"out",1)] ++
  (if g.paths.widen then [("almost_half",1,"bias_unsigned",1),("bias_unsigned",1,"bias_widen",1),
    ("bias_widen",1,"force2",1)] else [("almost_half",1,"force2",1)]) ++
  (if g.paths.parity then [("Reinterpret",1,"parity_sign",1),("parity_sign",1,"parity_input",1),
    ("Reinterpret",1,"parity_input",2),("parity_input",1,"bit",1)] else [("in",1,"bit",1)])

def Drawing.annotation (g : Drawing) : String :=
  s!"N_{g.point - 1} ==> {g.width}_{g.outPoint}\n{g.selector.label}, {g.policy.text.toLower}\nlatency = {g.delay}"

/-- The widened constant is reinterpreted as unsigned before the Convert.
    Thus a signed d-bit -1 contributes the positive integer 2^d-1. -/
def Bias.read (b : Bias) (widen : Bool) (point : ℕ) : ℤ :=
  let raw := b.literal % 2^b.width
  if widen then raw % 2^point else raw

def Mode.select (m : Mode) (ext : Bool) (w x : ℕ) : Option ℕ :=
  if w = 0 then none
  else if m.msb then some (x / 2^(w-1) % 2)
  else if m.offset < w then some (x / 2^m.offset % 2)
  else if ext && m.offset == w then some (x / 2^(w-1) % 2)
  else none

def gateOne (fn : LogicFn) (b : ℕ) : ℕ :=
  match fn with
  | .nor => 0 | .or => 1 | .and => b | .xor => 1-b | .nand => 1-b | .xnor => b

def Drawing.eval (g : Drawing) (input : Option TV) : Option TV := do
  let v ← input
  let bit ← g.selector.select g.paths.parity v.ty.w v.bits
  let guardBit := gateOne g.selector.gate bit
  let a := ofBits true (v.ty.w+1) (v.bits*2 + guardBit)
  let b := g.constant.read g.paths.widen g.point.toNat
  let y := requant g.selector.adder (a+b) g.point g.outPoint
  pure ⟨{ w := g.width, arith := .signed, bp := g.outPoint },
    toBits g.width (fit g.policy.hardware true g.width y)⟩

def Drawing.tick (g : Drawing) (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← g.eval (x t)
  if g.delay = 0 then pure now
  else if g.delay ≤ t then g.eval (x (t-g.delay)) else pure {now with bits := 0}

def execute (g : Drawing) (ins : Streams) (T : ℕ) : Streams :=
  #[(Array.range (T+1)).map (g.tick (inputAt ins))]

def generate (c : Configuration) (old : Paths) : Option Drawing :=
  if c.binPtIn < -4096 ∨ c.binPtIn > 4095 ∨ c.binPtOut < -4096 ∨ c.binPtOut > 4095 then none
  else if c.binPtOut < 0 then none
  else if c.binPtOut > c.binPtIn then none
  else some (draw c old)

def run (c : Configuration) (old : Paths) (ins : Streams) (T : ℕ) : Streams :=
  ((generate c old).map fun g => execute g ins T).getD #[]

end Casper.Convert.Family
