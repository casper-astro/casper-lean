/-
  `casper_library_ffts/fft_stage_n`, from `fft_stage_n_init.m` at
  0b8150e7eac330f9a32a30974579a92c6bc01218 (SHA-256
  bb49e8009a7d48ede466fb152ef7830a0081d5d515253f45bd595e3b859e6b9d).

  The raw drawing keeps both the distributed and BRAM delay branches, their
  fanout/control paths, and the actual butterfly mask. Its resolved-child
  arguments are explicit: this is a structural transcription, not a theorem
  about an arbitrary child's meaning. `fftStageN` binds the existing generated
  children. The zero-initialized bank model already takes expanded widths/BPs;
  equivalence to the source's numerical `doubles2unsigned` initialization is
  a separate obligation. The current butterfly model supports fixed-point sync
  only, so the bound initializer reports its other cases as model limitations.

  This transcription uses naturals for hardware widths, nonnegative latencies,
  and stage indices 1..FFTSize. Fanout uses the source's double-precision
  log2/ceil formula, with Lean `Float`; correspondence of the math libraries
  and out-of-range UInt64 conversion has not been externally validated.
  `Prim` does not retain every presentation-only source field (such as constant
  period and some counter/slice expression strings); the mask lists retained
  here are not a byte-for-byte full Simulink parameter dump.
-/
import CasperLean.Blocks.Butterfly
import CasperLean.Blocks.Timing
import CasperLean.Blocks.Delay
import CasperLean.Blocks.BusSinglePortRamZero

namespace Casper.Blocks
open Casper.HW

/-- Values read from the mask; defaults are those saved in the pinned library mask. -/
structure FftStageNP where
  nInputs : ℕ := 0
  FFTSize : ℕ := 4
  FFTStage : ℕ := 4
  inputBitWidth : ℕ := 18
  binPtIn : ℤ := 17
  coeffBitWidth : ℕ := 18
  /-- Truth of the script's numeric `floating_point == 1` test. -/
  floatingPoint : Bool := false
  /-- Truth of the script's numeric `float_type == 2` test. -/
  customFloat : Bool := false
  expWidth : ℕ := 8
  fracWidth : ℕ := 24
  bitgrowth : Bool := false
  downshift : Bool := false
  async : Bool := false
  addLatency : ℕ := 1
  multLatency : ℕ := 2
  bramLatency : ℕ := 2
  convLatency : ℕ := 1
  addPipeLatency : ℕ := 0
  multPipeLatency : ℕ := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Wrap"
  delaysBram : Bool := false
  coeffsBitLimit : ℕ := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : ℕ := 4
  useHdl : Bool := false
  useEmbedded : Bool := false
  hardcodeShifts : Bool := false
  dsp48Adders : Bool := false
  deriving Repr

inductive FSN
  | in1 | in2 | ofIn | sync | shift | en | din0 | dsync0 | enRep0 | expand0
  | counter | slice1 | mux1 | mux0 | dmux0 | dsync1 | enRep1 | expand1
  | dsync2 | din1 | addr0 | addr1 | delay0 | delay1 | we0 | we1 | din2 | den0 | dmux1 | den1
  | syncDelay | logical0 | delay4 | slice0 | butterfly | logical1
  | out1 | out2 | ofOut | syncOut | dvalid
  deriving DecidableEq, Repr

def fftStageNName : FSN → String
  | .in1 => "in1" | .in2 => "in2" | .ofIn => "of_in" | .sync => "sync" | .shift => "shift"
  | .en => "en" | .din0 => "din0" | .dsync0 => "dsync0" | .enRep0 => "en_replicate0"
  | .expand0 => "bus_expand0" | .counter => "counter" | .slice1 => "slice1" | .mux1 => "mux1"
  | .mux0 => "mux0" | .dmux0 => "dmux0" | .dsync1 => "dsync1" | .enRep1 => "en_replicate1"
  | .expand1 => "bus_expand1" | .dsync2 => "dsync2" | .din1 => "din1" | .addr0 => "addr0"
  | .addr1 => "addr1" | .delay0 => "delay0" | .delay1 => "delay1" | .we0 => "we0" | .we1 => "we1"
  | .din2 => "din2" | .den0 => "den0" | .dmux1 => "dmux1" | .den1 => "den1"
  | .syncDelay => "sync_delay" | .logical0 => "logical0" | .delay4 => "delay4" | .slice0 => "slice0"
  | .butterfly => "butterfly_direct" | .logical1 => "logical1" | .out1 => "out1" | .out2 => "out2"
  | .ofOut => "of" | .syncOut => "sync_out" | .dvalid => "dvalid"

def fftStageNBinPt (p : FftStageNP) : ℤ :=
  if p.binPtIn = -1 then (p.inputBitWidth : ℤ) - 1 else p.binPtIn

def fftStageNDistance (p : FftStageNP) : ℕ := p.FFTSize - p.FFTStage
def fftStageNDepth (p : FftStageNP) : ℕ := 2^fftStageNDistance p

/-- The source forces distributed delays if their requested depth is below BRAM latency. -/
def fftStageNUsesBram (p : FftStageNP) : Bool :=
  p.delaysBram && !(fftStageNDepth p < p.bramLatency)

def fftStageNWordSize (p : FftStageNP) : ℕ :=
  let r := fftStageNDistance p
  if r≥14 then 1 else if r≥13 then 2 else if r≥12 then 4 else
    if r≥11 then 9 else if r≥10 then 18 else 36

/-- Source's `ceil` count of BRAMs, computed with floating-point operations. -/
def fftStageNBramCount (p : FftStageNP) : ℕ :=
  (((p.nInputs.toFloat * p.inputBitWidth.toFloat * 2.0) /
    (fftStageNWordSize p).toFloat).ceil.toUInt64.toNat)

/-- Literal log2/ceil/max fanout rule from the source (within the stated Float boundary). -/
def fftStageNFanLatency (p : FftStageNP) : ℕ :=
  let minLatency : Float := if p.maxFanout≤1 then 1.0 else 0.0
  let count := if fftStageNUsesBram p then fftStageNBramCount p else p.nInputs
  let logFan := Float.log2 p.maxFanout.toFloat
  let divisor : Float := if logFan < 1.0 then 1.0 else logFan
  let request := (Float.log2 count.toFloat / divisor).ceil - 1.0
  (if request < minLatency then minLatency else request).toUInt64.toNat

def fftStageNMuxLatency (p : FftStageNP) : ℕ :=
  if p.inputBitWidth*p.nInputs*2≤200 then 1 else 2

def fftStageNCoeffs (p : FftStageNP) : List ℤ :=
  if p.FFTStage=1 then [0] else (List.range (2^(p.FFTStage-1))).map Int.ofNat

def fftStageNButterfly (p : FftStageNP) : ButterflyP :=
  { nInputs:=p.nInputs, biplex:=true, FFTSize:=p.FFTSize,
    coeffs:=fftStageNCoeffs p, coeffsStr:=mat2str (fftStageNCoeffs p),
    stepPeriod:=fftStageNDistance p, coeffBitWidth:=p.coeffBitWidth,
    inputBitWidth:=p.inputBitWidth, binPtIn:=fftStageNBinPt p,
    bitgrowth:=p.bitgrowth, downshift:=p.downshift, async:=p.async,
    addLatency:=p.addLatency, multLatency:=p.multLatency, bramLatency:=p.bramLatency,
    convLatency:=p.convLatency, addPipeLatency:=p.addPipeLatency, multPipeLatency:=p.multPipeLatency,
    quantization:=p.quantization, overflow:=p.overflow, coeffsBitLimit:=p.coeffsBitLimit,
    coeffSharing:=p.coeffSharing, coeffDecimation:=p.coeffDecimation, coeffGeneration:=false,
    calBits:=1, nBitsRotation:=25, maxFanout:=p.maxFanout, useHdl:=p.useHdl,
    useEmbedded:=p.useEmbedded, hardcodeShifts:=p.hardcodeShifts, dsp48Adders:=p.dsp48Adders }

/-- The source-written butterfly mask values, retaining parameter expressions. -/
def fftStageNButterflyMask (p : FftStageNP) : List (String × String) :=
  let on := Prim.onOff
  [("n_inputs",toString p.nInputs),("biplex","on"),("Coeffs",mat2str (fftStageNCoeffs p)),
   ("StepPeriod",toString (fftStageNDistance p)),("FFTSize","FFTSize"),
   ("coeff_bit_width","coeff_bit_width"),("input_bit_width","input_bit_width"),("bin_pt_in","bin_pt_in"),
   ("bitgrowth",on p.bitgrowth),("downshift",on p.downshift),("floating_point",on p.floatingPoint),
   ("float_type",if p.customFloat then "custom" else "single"),
   ("exp_width",toString p.expWidth),("frac_width",toString p.fracWidth),("async",on p.async),
   ("add_latency","add_latency"),("mult_latency","mult_latency"),("bram_latency","bram_latency"),
   ("conv_latency","conv_latency"),("add_pipe_latency",toString p.addPipeLatency),
   ("mult_pipe_latency",toString p.multPipeLatency),("quantization",p.quantization),("overflow",p.overflow),
   ("coeffs_bit_limit","coeffs_bit_limit"),("coeff_sharing",on p.coeffSharing),
   ("coeff_decimation",on p.coeffDecimation),("coeff_generation","off"),("cal_bits","1"),
   ("n_bits_rotation","25"),("max_fanout","max_fanout"),("use_hdl",on p.useHdl),
   ("use_embedded",on p.useEmbedded),("hardcode_shifts",on p.hardcodeShifts),
   ("dsp48_adders",on p.dsp48Adders)]

def fftStageNBramParams (p : FftStageNP) : BusSinglePortRamZeroP :=
  { lanes:=List.replicate (2*p.nInputs) (p.inputBitWidth,fftStageNBinPt p),
    depth:=fftStageNDepth p, maxFanout:=p.maxFanout, memType:="Block RAM", optimization:="Speed",
    async:=false, misc:=false, bramLatency:=p.bramLatency, fanLatency:=fftStageNFanLatency p,
    addrRegister:=true, addrImplementation:="core", enRegister:=false, enImplementation:="behavioral",
    weRegister:=true, weImplementation:=if p.async then "core" else "behavioral",
    dinRegister:=true, dinImplementation:="behavioral" }

def fftStageNBramMask (p : FftStageNP) : List (String × String) :=
  [("n_bits",mat2str (List.replicate (2*p.nInputs) p.inputBitWidth)),
   ("bin_pts",mat2str (List.replicate (2*p.nInputs) (fftStageNBinPt p))),
   ("init_vector",s!"zeros(2^{fftStageNDistance p}, {2*p.nInputs})"),
   ("max_fanout",toString p.maxFanout),("mem_type","Block RAM"),("bram_optimization","Speed"),
   ("async","off"),("misc","off"),("bram_latency",toString p.bramLatency),
   ("fan_latency",toString (fftStageNFanLatency p)),("addr_register","on"),("addr_implementation","core"),
   ("en_register","off"),("en_implementation","behavioral"),("we_register","on"),
   ("we_implementation",if p.async then "core" else "behavioral"),
   ("din_register","on"),("din_implementation","behavioral")]

def fftStageNDelayParams (p : FftStageNP) : BusDelayP :=
  ⟨List.replicate p.nInputs p.inputBitWidth,true,p.async,fftStageNDepth p,false,true⟩

def fftStageNDelayMask (p : FftStageNP) : List (String × String) :=
  [("n_bits",mat2str (List.replicate p.nInputs p.inputBitWidth)),("cmplx","on"),("misc","off"),
   ("csp_latency","2^(FFTSize-FFTStage)"),("enable",Prim.onOff p.async),("reg_retiming","on")]

def fftStageNReplicate (n L : ℕ) (coreSpecified : Bool) : Prim :=
  .lib "casper_library_bus/bus_replicate"
    ([("replication",toString n),("csp_latency",toString L),("misc","off")] ++
      if coreSpecified then [("implementation","core")] else []) 1 1
    (Netlist.sem 64 (busReplicate ⟨n,L,false,false⟩))

def fftStageNEnableExpand (n : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode","divisions of equal size"),("outputNum",toString n),
     ("outputWidth","1"),("outputBinaryPt","0"),("outputArithmeticType","2")]
    1 n (Netlist.sem 64 (busExpand ⟨true,n,[1],[0],[2]⟩))

abbrev FftStageSem := Array (Array (Option TV)) → ℕ → Array (Array (Option TV))

/-- Nodes in source creation order, with the distributed/BRAM branch intact. -/
def fftStageNNodes (p : FftStageNP) (delaySem ramSem syncSem butterflySem : FftStageSem) : List (FSN × Prim) :=
  let b := fftStageNUsesBram p
  let fan := fftStageNFanLatency p
  let bm := if b then p.bramLatency else 0
  let mux := fftStageNMuxLatency p
  let splitCount := if b then 4 else 3
  let sdLatency := if p.async then mux else mux+fan+bm
  let ram : Prim := .lib "casper_library_bus/bus_single_port_ram" (fftStageNBramMask p) 3 1 ramSem
  let delay : Prim := .lib "casper_library_bus/bus_delay" (fftStageNDelayMask p)
    (if p.async then 2 else 1) 1 delaySem
  let syncName := if p.async then "casper_library_delays/sync_delay_en" else "casper_library_delays/sync_delay"
  let front : List (FSN × Prim) := [(.in1,.inport 1),(.in2,.inport 2),(.ofIn,.inport 3),
    (.sync,.inport 4),(.shift,.inport 5),(.din0,.delay fan true),(.dsync0,.delay fan true)]
  let enFront : List (FSN × Prim) := if p.async then
    [(.en,.inport 6),(.enRep0,fftStageNReplicate 2 (fan+bm) false),(.expand0,fftStageNEnableExpand 2)] else []
  let comm : List (FSN × Prim) := [(.counter,.counter {w:=fftStageNDistance p+1,rst:=true,en:=p.async}),
    (.slice1,.sliceU 1 0 false),(.mux1,.mux 2 mux),(.mux0,.mux 2 mux),
    (.dmux0,.delay (fan+bm) true),(.dsync1,.delay sdLatency true)]
  let enComm : List (FSN × Prim) := if p.async then
    [(.enRep1,fftStageNReplicate splitCount mux false),(.expand1,fftStageNEnableExpand splitCount)] else []
  let bramFront : List (FSN × Prim) := [(.dsync2,.delay bm true),(.din1,.delay bm true),
    (.addr0,.counter {w:=fftStageNDistance p,en:=p.async}),(.delay0,ram)]
  let bramConst0 : List (FSN × Prim) := if p.async then [] else [(.we0,.constant {w:=1,bool:=true} 1 "1")]
  let bramBack : List (FSN × Prim) := [(.addr1,.counter {w:=fftStageNDistance p,en:=p.async}),(.delay1,ram)]
  let bramConst1 : List (FSN × Prim) := if p.async then [] else [(.we1,.constant {w:=1,bool:=true} 1 "1")]
  let sliceFront : List (FSN × Prim) := [(.delay0,delay),(.din2,.delay fan true)]
  let sliceEn0 : List (FSN × Prim) := if p.async then [(.den0,fftStageNReplicate p.nInputs fan true)] else []
  let sliceBack : List (FSN × Prim) := [(.delay1,delay),(.dmux1,.delay fan true)]
  let sliceEn1 : List (FSN × Prim) := if p.async then [(.den1,fftStageNReplicate p.nInputs fan true)] else []
  let memory := if b then bramFront ++ bramConst0 ++ bramBack ++ bramConst1
    else sliceFront ++ sliceEn0 ++ sliceBack ++ sliceEn1
  let syncNode : List (FSN × Prim) := [(.syncDelay,.lib syncName [("DelayLen","2^(FFTSize - FFTStage)")]
    (if p.async then 2 else 1) 1 syncSem)]
  let enLast : List (FSN × Prim) := if p.async then
    [(.logical0,.logical .and 2 (fan+bm)),(.delay4,.delay (fan+bm) true)] else []
  let last : List (FSN × Prim) := [(.slice0,.sliceL 1 (p.FFTStage-1) true),
    (.butterfly,.lib "casper_library_ffts/butterfly_direct" (fftStageNButterflyMask p)
      (if p.async then 5 else 4) (if p.async then 5 else 4) butterflySem),
    (.logical1,.logical .or 2 1),(.out1,.outport 1),(.out2,.outport 2),(.ofOut,.outport 3),(.syncOut,.outport 4)]
  let valid : List (FSN × Prim) := if p.async then [(.dvalid,.outport 5)] else []
  front ++ enFront ++ comm ++ enComm ++ memory ++ syncNode ++ enLast ++ last ++ valid

/-- Original source wire order. -/
def fftStageNWires (p : FftStageNP) : List (Wire FSN) :=
  let front : List (Wire FSN) := [⟨.in1,1,.din0,1⟩,⟨.sync,1,.dsync0,1⟩]
  let enFront : List (Wire FSN) := if p.async then
    [⟨.en,1,.enRep0,1⟩,⟨.enRep0,1,.expand0,1⟩,⟨.expand0,1,.counter,2⟩] else []
  let comm : List (Wire FSN) := [⟨.counter,1,.slice1,1⟩,⟨.slice1,1,.mux1,1⟩,
    ⟨.slice1,1,.mux0,1⟩,⟨.mux0,1,.dmux0,1⟩]
  let enComm : List (Wire FSN) := if p.async then [⟨.expand0,2,.enRep1,1⟩,⟨.enRep1,1,.expand1,1⟩] else []
  let bramFront : List (Wire FSN) := [⟨.dsync0,1,.dsync2,1⟩,⟨.dsync2,1,.dsync1,1⟩,⟨.dsync2,1,.counter,1⟩,
    ⟨.din0,1,.din1,1⟩,⟨.din1,1,.mux1,2⟩,⟨.din1,1,.mux0,3⟩,⟨.addr0,1,.delay0,1⟩]
  let bramConst0 : List (Wire FSN) := if p.async then [] else [⟨.we0,1,.delay0,3⟩]
  let bramAddr1 : List (Wire FSN) := [⟨.addr1,1,.delay1,1⟩]
  let bramControl : List (Wire FSN) := if p.async then
    [⟨.en,1,.addr0,1⟩,⟨.expand1,4,.addr1,1⟩,⟨.en,1,.delay0,3⟩,⟨.expand1,1,.delay1,3⟩]
    else [⟨.we1,1,.delay1,3⟩]
  let bramData : List (Wire FSN) := [⟨.in2,1,.delay0,2⟩,⟨.mux1,1,.delay1,2⟩]
  let sliceFront : List (Wire FSN) := [⟨.din0,1,.mux1,2⟩,⟨.din0,1,.mux0,3⟩,
    ⟨.dsync0,1,.dsync1,1⟩,⟨.dsync0,1,.counter,1⟩,⟨.in2,1,.din2,1⟩,⟨.din2,1,.delay0,1⟩]
  let sliceEn0 : List (Wire FSN) := if p.async then [⟨.en,1,.den0,1⟩,⟨.den0,1,.delay0,2⟩] else []
  let sliceBack : List (Wire FSN) := [⟨.mux1,1,.dmux1,1⟩,⟨.dmux1,1,.delay1,1⟩]
  let sliceEn1 : List (Wire FSN) := if p.async then [⟨.expand1,1,.den1,1⟩,⟨.den1,1,.delay1,2⟩] else []
  let memory := if fftStageNUsesBram p then bramFront ++ bramConst0 ++ bramAddr1 ++ bramControl ++ bramData
    else sliceFront ++ sliceEn0 ++ sliceBack ++ sliceEn1
  let syncPath : List (Wire FSN) := [⟨.delay0,1,.mux1,3⟩,⟨.delay0,1,.mux0,2⟩,⟨.dsync1,1,.syncDelay,1⟩]
  let enLast : List (Wire FSN) := if p.async then [⟨.syncDelay,1,.logical0,1⟩,⟨.expand1,3,.logical0,2⟩,
    ⟨.expand1,3,.delay4,1⟩,⟨.expand1,2,.syncDelay,2⟩] else []
  let bfData : List (Wire FSN) := [⟨.shift,1,.slice0,1⟩,⟨.dmux0,1,.butterfly,2⟩,
    ⟨.slice0,1,.butterfly,4⟩,⟨.delay1,1,.butterfly,1⟩]
  let bfSync : List (Wire FSN) := if p.async then
    [⟨.delay4,1,.butterfly,5⟩,⟨.logical0,1,.butterfly,3⟩] else [⟨.syncDelay,1,.butterfly,3⟩]
  let outs : List (Wire FSN) := [⟨.ofIn,1,.logical1,2⟩,⟨.butterfly,3,.logical1,1⟩,⟨.butterfly,1,.out1,1⟩,
    ⟨.butterfly,2,.out2,1⟩,⟨.logical1,1,.ofOut,1⟩,⟨.butterfly,4,.syncOut,1⟩]
  let valid : List (Wire FSN) := if p.async then [⟨.butterfly,5,.dvalid,1⟩] else []
  front ++ enFront ++ comm ++ enComm ++ memory ++ syncPath ++ enLast ++ bfData ++ bfSync ++ outs ++ valid

/-- Original stage graph with resolved child streams. Child-stream arguments are a
structural boundary; arbitrary streams do not imply correctness of any child. -/
def fftStageNRaw (p : FftStageNP) (delaySem ramSem syncSem butterflySem : FftStageSem) : Netlist FSN :=
  (Netlist.mk (fftStageNNodes p delaySem ramSem syncSem butterflySem) (fftStageNWires p) fftStageNName).clean

/-- Bind the existing generated children. Errors prefixed `model domain:` are
limitations of this transcription, not errors asserted of the MATLAB source. -/
def fftStageN (p : FftStageNP) : Except String (Netlist FSN) := do
  if p.FFTSize=0 ∨ p.nInputs=0 then return Netlist.mk [] [] fftStageNName
  if p.FFTStage=0 ∨ p.FFTSize<p.FFTStage then throw "model domain: expected 1 <= FFTStage <= FFTSize"
  let noop : FftStageSem := fun _ _ => #[]
  let ramSem ← if fftStageNUsesBram p then
      match busSinglePortRamZero (fftStageNBramParams p) with
      | .ok nl => pure (fun ins T => nl.run ins T)
      | .error e => throw s!"model domain: zero RAM: {e}"
    else pure noop
  let delaySem ← if fftStageNUsesBram p then pure noop else
      match busDelay (fftStageNDelayParams p) with
      | .ok nl => pure (fun ins T => nl.run ins T)
      | .error e => throw e
  let syncSem ← match syncDelay (if p.async then "sync_delay_en" else "sync_delay") (fftStageNDepth p) with
    | .ok nl => pure (fun ins T => nl.run ins T)
    | .error e => throw e
  if p.floatingPoint then throw "model domain: floating-point butterfly not modelled"
  if p.async then throw "model domain: asynchronous butterfly not modelled"
  let butterflySem ← match butterfly (fftStageNButterfly p) with
    | .ok nl => pure (fun ins T => nl.run ins T)
    | .error e => throw e
  return fftStageNRaw p delaySem ramSem syncSem butterflySem

end Casper.Blocks
