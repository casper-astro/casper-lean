import Std

/-!
Resolved, scalar synchronous model of the pinned SID 53 subsystem.
The external boundary includes MATLAB expressions, inherited port resolution,
vendor conversion of the pi constants, pipeline initialization, and counter
reset priority. This model explicitly uses zero-filled pipelines and reset
priority. It does not assert that those choices have been proved about Xilinx.
-/
namespace Casper.Blocks.FineDelSubBlk

def sourceCatalog : String := "casper_library_delays/Fine_del_sub_blk"
def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"
def counterStep : Nat := 2
def pipelineLatency : Nat := 3

structure SourceNode where
  sid : Nat
  name : String
  kind : String
  parameters : List (String × String)
  deriving DecidableEq

structure Wire where
  fromSid : Nat
  fromPort : Nat
  toSid : Nat
  toPort : Nat
  deriving DecidableEq

def maskDefaults : List (String × String) :=
  [("fft_len", "1024"), ("theta_bits", "12"), ("theta_binary_bits", "9")]

def maskInitialization : String :=
  "low_limit = (2^theta_bits)*pi /8;\nup_limit = (2^theta_bits)-((2^theta_bits)*pi /8);"

def sourceNodes : List SourceNode :=
  [⟨54, "theta_fract", "Inport", [("Port", "1")]⟩,
   ⟨55, "sync", "Inport", [("Port", "2")]⟩,
   ⟨56, "AddSub", "xbsIndex_r4/AddSub",
     [("mode", "Addition"), ("precision", "User Defined"), ("arith_type", "Unsigned"),
      ("n_bits", "theta_bits"), ("bin_pt", "0"), ("quantization", "Truncate"),
      ("overflow", "Wrap"), ("latency", "0"), ("en", "off"),
      ("use_carryin", "off"), ("use_carryout", "off")]⟩,
   ⟨57, "Constant", "xbsIndex_r4/Constant",
     [("const", "0"), ("arith_type", "Unsigned"), ("n_bits", "10"), ("bin_pt", "0"),
      ("gui_display_data_type", "Fixed-point"), ("explicit_period", "off"), ("period", "1")]⟩,
   ⟨58, "Delay1", "xbsIndex_r4/Delay", [("latency", "3"), ("rst", "off"), ("en", "off"), ("reg_retiming", "off")]⟩,
   ⟨59, "Delay2", "xbsIndex_r4/Delay", [("latency", "3"), ("rst", "off"), ("en", "off"), ("reg_retiming", "off")]⟩,
   ⟨60, "Delay3", "xbsIndex_r4/Delay", [("latency", "3"), ("rst", "off"), ("en", "off"), ("reg_retiming", "off")]⟩,
   ⟨61, "FFT_Chnl_Cnt1", "xbsIndex_r4/Counter",
     [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Up"),
      ("load_pin", "off"), ("explicit_period", "on"), ("period", "1"),
      ("n_bits", "ceil(log2(fft_len))"),
      ("arith_type", "Unsigned"), ("bin_pt", "0"), ("start_count", "0"),
      ("cnt_by_val", "2"), ("rst", "on"), ("en", "off")]⟩,
   ⟨62, "FFT_Chnl_Cnt2", "xbsIndex_r4/Counter",
     [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Up"),
      ("load_pin", "off"), ("explicit_period", "on"), ("period", "1"),
      ("n_bits", "ceil(log2(fft_len))"),
      ("arith_type", "Unsigned"), ("bin_pt", "0"), ("start_count", "0"),
      ("cnt_by_val", "2"), ("rst", "on"), ("en", "on")]⟩,
   ⟨63, "Fract_Theta_Mult1", "xbsIndex_r4/Mult",
     [("precision", "User Defined"), ("arith_type", "Unsigned"),
      ("n_bits", "theta_bits"), ("bin_pt", "0"), ("quantization", "Truncate"),
      ("overflow", "Wrap"), ("latency", "3"), ("en", "off"),
      ("use_embedded", "on"), ("optimum_pipeline", "off"), ("pipeline", "on")]⟩,
   ⟨64, "Fract_Theta_Mult2", "xbsIndex_r4/Mult",
     [("precision", "User Defined"), ("arith_type", "Unsigned"),
      ("n_bits", "theta_bits"), ("bin_pt", "0"), ("quantization", "Truncate"),
      ("overflow", "Wrap"), ("latency", "3"), ("en", "off"),
      ("use_embedded", "on"), ("optimum_pipeline", "off"), ("pipeline", "on")]⟩,
   ⟨65, "Fract_Theta_Reg", "xbsIndex_r4/Register", [("init", "0"), ("rst", "off"), ("en", "on")]⟩,
   ⟨66, "Mux", "xbsIndex_r4/Mux",
     [("inputs", "2"), ("precision", "Full"), ("latency", "0"), ("en", "off"),
      ("arith_type", "Unsigned"), ("n_bits", "16"), ("bin_pt", "14"),
      ("quantization", "Truncate"), ("overflow", "Wrap")]⟩,
   ⟨67, "Neg_Pi_Const", "xbsIndex_r4/Constant",
     [("const", "up_limit"), ("arith_type", "Unsigned"), ("n_bits", "theta_bits"), ("bin_pt", "0"),
      ("gui_display_data_type", "Fixed-point"), ("explicit_period", "off"), ("period", "1")]⟩,
   ⟨68, "Pos_Pi_Const", "xbsIndex_r4/Constant",
     [("const", "low_limit"), ("arith_type", "Unsigned"), ("n_bits", "theta_bits"), ("bin_pt", "0"),
      ("gui_display_data_type", "Fixed-point"), ("explicit_period", "off"), ("period", "1")]⟩,
   ⟨69, "Reinterpret", "xbsIndex_r4/Reinterpret",
     [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
      ("force_bin_pt", "on"), ("bin_pt", "theta_binary_bits")]⟩,
   ⟨70, "Relational1", "xbsIndex_r4/Relational", [("mode", "a>=b"), ("op_type", "Bool"), ("latency", "0"), ("en", "off")]⟩,
   ⟨71, "Relational2", "xbsIndex_r4/Relational", [("mode", "a=b"), ("op_type", "Bool"), ("latency", "0"), ("en", "off")]⟩,
   ⟨72, "fract_theta_out", "Outport", [("Port", "1")]⟩]

def sourceEdges : List Wire :=
  [⟨71, 1, 62, 1⟩, ⟨58, 1, 71, 1⟩, ⟨69, 1, 72, 1⟩,
   ⟨55, 1, 61, 1⟩, ⟨55, 1, 65, 2⟩, ⟨54, 1, 65, 1⟩,
   ⟨59, 1, 66, 1⟩, ⟨62, 1, 64, 2⟩, ⟨60, 1, 66, 2⟩,
   ⟨57, 1, 71, 2⟩, ⟨64, 1, 56, 2⟩, ⟨66, 1, 69, 1⟩,
   ⟨56, 1, 66, 3⟩, ⟨67, 1, 56, 1⟩, ⟨70, 1, 62, 2⟩,
   ⟨70, 1, 59, 1⟩, ⟨68, 1, 70, 2⟩, ⟨63, 1, 70, 1⟩,
   ⟨63, 1, 60, 1⟩, ⟨61, 1, 58, 1⟩, ⟨61, 1, 63, 2⟩,
   ⟨65, 1, 64, 1⟩, ⟨65, 1, 63, 1⟩]

theorem source_structure :
    sourceNodes.length = 19 ∧ sourceEdges.length = 23 ∧
    sourceNodes.map SourceNode.sid = List.range' 54 19 ∧
    counterStep = 2 ∧ pipelineLatency = 3 := by decide

/- Independent inventory and destination/source port pairs. The count alone
cannot distinguish a rewire or a change to one copy of a repeated child. -/
theorem source_inventory :
    sourceNodes.map (fun n => (n.sid, n.name, n.kind)) =
      [(54, "theta_fract", "Inport"), (55, "sync", "Inport"),
       (56, "AddSub", "xbsIndex_r4/AddSub"), (57, "Constant", "xbsIndex_r4/Constant"),
       (58, "Delay1", "xbsIndex_r4/Delay"), (59, "Delay2", "xbsIndex_r4/Delay"),
       (60, "Delay3", "xbsIndex_r4/Delay"), (61, "FFT_Chnl_Cnt1", "xbsIndex_r4/Counter"),
       (62, "FFT_Chnl_Cnt2", "xbsIndex_r4/Counter"), (63, "Fract_Theta_Mult1", "xbsIndex_r4/Mult"),
       (64, "Fract_Theta_Mult2", "xbsIndex_r4/Mult"), (65, "Fract_Theta_Reg", "xbsIndex_r4/Register"),
       (66, "Mux", "xbsIndex_r4/Mux"), (67, "Neg_Pi_Const", "xbsIndex_r4/Constant"),
       (68, "Pos_Pi_Const", "xbsIndex_r4/Constant"), (69, "Reinterpret", "xbsIndex_r4/Reinterpret"),
       (70, "Relational1", "xbsIndex_r4/Relational"), (71, "Relational2", "xbsIndex_r4/Relational"),
       (72, "fract_theta_out", "Outport")] := rfl

theorem source_routing :
    sourceEdges.map (fun w => ((w.toSid, w.toPort), (w.fromSid, w.fromPort))) =
      [((62,1),(71,1)), ((71,1),(58,1)), ((72,1),(69,1)),
       ((61,1),(55,1)), ((65,2),(55,1)), ((65,1),(54,1)),
       ((66,1),(59,1)), ((64,2),(62,1)), ((66,2),(60,1)),
       ((71,2),(57,1)), ((56,2),(64,1)), ((69,1),(66,1)),
       ((66,3),(56,1)), ((56,1),(67,1)), ((62,2),(70,1)),
       ((59,1),(70,1)), ((70,2),(68,1)), ((70,1),(63,1)),
       ((60,1),(63,1)), ((58,1),(61,1)), ((63,2),(61,1)),
       ((64,1),(65,1)), ((63,1),(65,1))] := rfl

/- The mux's saved precision fields are inactive under Full precision. -/
theorem source_parameters :
    let constant := fun v w => [("const", v), ("arith_type", "Unsigned"), ("n_bits", w),
      ("bin_pt", "0"), ("gui_display_data_type", "Fixed-point"), ("explicit_period", "off"), ("period", "1")]
    let delay := [("latency", "3"), ("rst", "off"), ("en", "off"), ("reg_retiming", "off")]
    let counter := fun en => [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Up"),
      ("load_pin", "off"), ("explicit_period", "on"), ("period", "1"), ("n_bits", "ceil(log2(fft_len))"),
      ("arith_type", "Unsigned"), ("bin_pt", "0"), ("start_count", "0"), ("cnt_by_val", "2"),
      ("rst", "on"), ("en", en)]
    let arithmetic := [("precision", "User Defined"), ("arith_type", "Unsigned"), ("n_bits", "theta_bits"),
      ("bin_pt", "0"), ("quantization", "Truncate"), ("overflow", "Wrap")]
    let mult := arithmetic ++ [("latency", "3"), ("en", "off"), ("use_embedded", "on"),
      ("optimum_pipeline", "off"), ("pipeline", "on")]
    let compare := fun op => [("mode", op), ("op_type", "Bool"), ("latency", "0"), ("en", "off")]
    sourceNodes.map SourceNode.parameters =
      [[("Port", "1")], [("Port", "2")],
       [("mode", "Addition")] ++ arithmetic ++ [("latency", "0"), ("en", "off"),
         ("use_carryin", "off"), ("use_carryout", "off")],
       constant "0" "10", delay, delay, delay, counter "off", counter "on", mult, mult,
       [("init", "0"), ("rst", "off"), ("en", "on")],
       [("inputs", "2"), ("precision", "Full"), ("latency", "0"), ("en", "off"),
        ("arith_type", "Unsigned"), ("n_bits", "16"), ("bin_pt", "14"),
        ("quantization", "Truncate"), ("overflow", "Wrap")],
       constant "up_limit" "theta_bits", constant "low_limit" "theta_bits",
       [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
        ("force_bin_pt", "on"), ("bin_pt", "theta_binary_bits")],
       compare "a>=b", compare "a=b", [("Port", "1")]] := rfl

/- All integer raw mask inputs remain visible. This is a model-domain
classification, not a claim about MATLAB or vendor rejection messages/order. -/
structure RawMask where
  fftLen : Int
  thetaBits : Int
  thetaBinaryBits : Int
  deriving DecidableEq

inductive RawClass where
  | nonpositiveFft | nonpositiveTheta | unitFft | general
  deriving DecidableEq

def classify (r : RawMask) : RawClass :=
  if r.fftLen ≤ 0 then .nonpositiveFft
  else if r.thetaBits ≤ 0 then .nonpositiveTheta
  else if r.fftLen = 1 then .unitFft else .general

def maskDefault : RawMask := ⟨1024, 12, 9⟩

theorem standalone_mask :
    sourceCatalog = "casper_library_delays/Fine_del_sub_blk" ∧
    sourceRevision = "6989d899ee09873333fdad1b6c182869bcfa027f" ∧
    maskDefaults = [("fft_len", "1024"), ("theta_bits", "12"), ("theta_binary_bits", "9")] ∧
    maskDefault = ⟨1024, 12, 9⟩ ∧
    maskInitialization =
      "low_limit = (2^theta_bits)*pi /8;\nup_limit = (2^theta_bits)-((2^theta_bits)*pi /8);" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def counterBitsForLength (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

/- Natural zero widths are a total mathematical extension. The actual
resolved positive-width domain is covered as a subset; nonpositive raw
widths are not silently asserted to be valid vendor configurations. -/
structure Config where
  counterBits : Nat
  thetaBits : Nat
  thetaBinaryBits : Int
  inputBits : Nat
  inputSigned : Bool
  inputBinaryBits : Int
  lowConstant : Nat
  upperConstant : Nat
  deriving DecidableEq

def modulus (bits : Nat) : Nat := 2 ^ bits
def wrap (bits value : Nat) : Nat := value % modulus bits
def wrapInt (bits : Nat) (value : Int) : Nat :=
  (value % (modulus bits : Int)).toNat

def signedInteger (bits code : Nat) : Int :=
  if 2 * wrap bits code < modulus bits then (wrap bits code : Int)
  else (wrap bits code : Int) - (modulus bits : Int)

def inputInteger (c : Config) (code : Nat) : Int :=
  if c.inputSigned then signedInteger c.inputBits code else (wrap c.inputBits code : Int)

def truncateToInteger (value : Int) : Int → Int
  | .ofNat n => value / (modulus n : Int)
  | .negSucc n => value * (modulus (n + 1) : Int)

def quantize (c : Config) (held counter : Nat) : Nat :=
  wrapInt c.thetaBits (truncateToInteger (inputInteger c held * (counter : Int)) c.inputBinaryBits)

def lowValue (c : Config) : Nat := wrap c.thetaBits c.lowConstant
def upperValue (c : Config) : Nat := wrap c.thetaBits c.upperConstant
def bump (bits counter : Nat) : Nat := wrap bits (counter + counterStep)

structure Input where
  theta : Nat
  sync : Bool
  deriving DecidableEq

structure Pipe3 (α : Type) where
  first : α
  second : α
  third : α
  deriving DecidableEq

def Pipe3.fill {α : Type} (z : α) : Pipe3 α := ⟨z, z, z⟩
def Pipe3.push {α : Type} (p : Pipe3 α) (x : α) : Pipe3 α := ⟨x, p.first, p.second⟩

structure State where
  held : Nat
  counter1 : Nat
  counter2 : Nat
  counterDelay : Pipe3 Nat
  mult1 : Pipe3 Nat
  mult2 : Pipe3 Nat
  selectDelay : Pipe3 Bool
  productDelay : Pipe3 Nat
  deriving DecidableEq

def initial : State :=
  ⟨0, 0, 0, Pipe3.fill 0, Pipe3.fill 0, Pipe3.fill 0, Pipe3.fill false, Pipe3.fill 0⟩

structure Comb where
  mul1Input : Nat
  mul2Input : Nat
  threshold : Bool
  reset2 : Bool
  added : Nat
  selected : Nat
  deriving DecidableEq

/- The named combinational nodes form the typed, specialized circuit
interpreter. Sequential children consume these pre-edge values together. -/
def combinational (c : Config) (s : State) : Comb :=
  let a := wrap c.thetaBits (upperValue c + s.mult2.third)
  ⟨quantize c s.held s.counter1, quantize c s.held s.counter2,
   decide (lowValue c ≤ s.mult1.third), decide (s.counterDelay.third = 0),
   a, if s.selectDelay.third then a else s.productDelay.third⟩

def step (c : Config) (s : State) (i : Input) : State :=
  let v := combinational c s
  { held := if i.sync then wrap c.inputBits i.theta else s.held
    counter1 := if i.sync then 0 else bump c.counterBits s.counter1
    counter2 := if v.reset2 then 0 else if v.threshold then bump c.counterBits s.counter2 else s.counter2
    counterDelay := s.counterDelay.push s.counter1
    mult1 := s.mult1.push v.mul1Input
    mult2 := s.mult2.push v.mul2Input
    selectDelay := s.selectDelay.push v.threshold
    productDelay := s.productDelay.push s.mult1.third }

def run (c : Config) (i : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => step c (run c i t) (i t)

/- A binary point is represented exactly, not converted through a Float.
The denotation of this record is mantissa times 2 to the negative binaryPoint.
The fraction representation below makes that denotation fully executable. -/
structure Dyadic where
  mantissa : Int
  binaryPoint : Int
  deriving DecidableEq

def Dyadic.fraction (d : Dyadic) : Int × Nat :=
  match d.binaryPoint with
  | .ofNat n => (d.mantissa, modulus n)
  | .negSucc n => (d.mantissa * (modulus (n + 1) : Int), 1)

structure Output where
  code : Nat
  width : Nat
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq

def Output.value (o : Output) : Dyadic :=
  ⟨if o.signed then signedInteger o.width o.code else (wrap o.width o.code : Int), o.binaryPoint⟩

def output (c : Config) (s : State) : Output :=
  ⟨(combinational c s).selected, c.thetaBits, true, c.thetaBinaryBits⟩

def traceAt (c : Config) (i : Nat → Input) (t : Nat) : Output := output c (run c i t)

structure Delivery where
  clock : Nat
  value : Output
  deriving DecidableEq

def runTrace (c : Config) (i : Nat → Input) (n : Nat) : List Delivery :=
  (List.range n).map (fun t => ⟨t, traceAt c i t⟩)

theorem modulus_pos (bits : Nat) : 0 < modulus bits := by
  induction bits with
  | zero => decide
  | succ n ih => simp only [modulus, Nat.pow_succ] at *; omega

theorem wrap_lt (bits value : Nat) : wrap bits value < modulus bits :=
  Nat.mod_lt _ (modulus_pos bits)

theorem wrapInt_lt (bits : Nat) (value : Int) : wrapInt bits value < modulus bits := by
  have hm : (0 : Int) < (modulus bits : Int) := Int.natCast_pos.mpr (modulus_pos bits)
  have h0 := Int.emod_nonneg value (Int.ne_of_gt hm)
  have h1 := Int.emod_lt_of_pos value hm
  simp only [wrapInt]
  omega

theorem quantize_lt (c : Config) (held counter : Nat) :
    quantize c held counter < modulus c.thetaBits := wrapInt_lt _ _

theorem truncation_exact (value : Int) (fractionBits : Nat) :
    value = (modulus fractionBits : Int) * truncateToInteger value (Int.ofNat fractionBits) +
      value % (modulus fractionBits : Int) ∧
    0 ≤ value % (modulus fractionBits : Int) ∧
    value % (modulus fractionBits : Int) < (modulus fractionBits : Int) := by
  have hm : (0 : Int) < (modulus fractionBits : Int) := Int.natCast_pos.mpr (modulus_pos fractionBits)
  exact ⟨(Int.mul_ediv_add_emod value (modulus fractionBits : Int)).symm,
    Int.emod_nonneg value (Int.ne_of_gt hm), Int.emod_lt_of_pos value hm⟩

theorem negative_binary_point_exact (value : Int) (n : Nat) :
    truncateToInteger value (Int.negSucc n) = value * (modulus (n + 1) : Int) := rfl

theorem signed_reinterpret_exact (c : Config) (s : State) :
    (output c s).value = ⟨signedInteger c.thetaBits (combinational c s).selected, c.thetaBinaryBits⟩ := rfl

/- This explicitly binds all child input paths, including the current (not
delayed) held slope at Mult2 and the absence of sync on any pipeline reset. -/
theorem child_composition (c : Config) (s : State) (i : Input) :
    (combinational c s).mul1Input = quantize c s.held s.counter1 ∧
    (combinational c s).mul2Input = quantize c s.held s.counter2 ∧
    (combinational c s).threshold = decide (lowValue c ≤ s.mult1.third) ∧
    (combinational c s).reset2 = decide (s.counterDelay.third = 0) ∧
    (combinational c s).selected =
      (if s.selectDelay.third then wrap c.thetaBits (upperValue c + s.mult2.third) else s.productDelay.third) ∧
    (step c s i).counterDelay = s.counterDelay.push s.counter1 ∧
    (step c s i).mult1 = s.mult1.push (quantize c s.held s.counter1) ∧
    (step c s i).mult2 = s.mult2.push (quantize c s.held s.counter2) ∧
    (step c s i).selectDelay = s.selectDelay.push (decide (lowValue c ≤ s.mult1.third)) ∧
    (step c s i).productDelay = s.productDelay.push s.mult1.third := by
  simp [combinational, step]

end Casper.Blocks.FineDelSubBlk
