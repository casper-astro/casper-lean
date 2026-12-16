/-
  Source graph for `biplex_core_init.m` at
  0b8150e7eac330f9a32a30974579a92c6bc01218.

  `bramLatencyText` is the literal character array returned by MATLAB
  `num2str(bram_latency)`. The source compares the numeric depth to that
  character array on the right of `&&`, which requires a scalar result when
  evaluated. The generator reports the source's multi-character error only
  for stages where the left operand is true. Supplying the actual `num2str`
  result keeps this unusual source behavior explicit.

  The source's multiplier helper accepts codes 0, 1, 2. Unsupported codes and
  short hardcoded shift schedules are reported as model-domain errors here.
  Child stages use the actual `fftStageN` generated runner, including its
  separately stated fixed-point/synchronous model limitations.
-/
import CasperLean.Blocks.FftStageN

namespace Casper.Blocks
open Casper.HW

structure BiplexCoreP where
  nInputs : ℕ := 1
  FFTSize : ℕ := 3
  inputBitWidth : ℕ := 18
  binPtIn : ℤ := 17
  coeffBitWidth : ℕ := 18
  /-- Truth of the source's numeric `floating_point == 1` test, not its mask text. -/
  floatingPoint : Bool := false
  /-- Truth of the source's numeric `float_type == 2` test. -/
  customFloat : Bool := false
  expWidth : ℕ := 8
  fracWidth : ℕ := 24
  async : Bool := false
  addLatency : ℕ := 1
  multLatency : ℕ := 2
  bramLatency : ℕ := 2
  /-- The actual MATLAB `num2str(bram_latency)` result, defaulting to `"2"`. -/
  bramLatencyText : String := "2"
  convLatency : ℕ := 1
  addPipeLatency : ℕ := 0
  multPipeLatency : ℕ := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : ℕ := 8
  coeffsBitLimit : ℕ := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : ℕ := 4
  multSpec : List ℕ := [2,2]
  bitgrowth : Bool := true
  maxBits : ℕ := 20
  hardcodeShifts : Bool := false
  shiftSchedule : List ℕ := [1,1]
  dsp48Adders : Bool := false
  deriving Repr

inductive BiplexNode
  | sync | shift | pol1 | pol2 | en | constant | stage (k : ℕ)
  | out1 | out2 | ofOut | syncOut | dvalid
  deriving DecidableEq, Repr

def biplexCoreName : BiplexNode → String
  | .sync => "sync" | .shift => "shift" | .pol1 => "pol1" | .pol2 => "pol2"
  | .en => "en" | .constant => "Constant"
  | .stage k => s!"fft_stage_{k}"
  | .out1 => "out1" | .out2 => "out2" | .ofOut => "of"
  | .syncOut => "sync_out" | .dvalid => "dvalid"

/-- The parent normalizes `-1` once using its input width, before stage growth. -/
def biplexCoreBinPt (p : BiplexCoreP) : ℤ :=
  if p.binPtIn = -1 then (p.inputBitWidth : ℤ)-1 else p.binPtIn

/-- Source `multiplier_specification`: singleton replication, otherwise code 2 fills a short list. -/
def biplexCoreMultCode (p : BiplexCoreP) (stage : ℕ) : ℕ :=
  if p.multSpec.length = 1 then p.multSpec.getD 0 2
  else p.multSpec.getD (stage-1) 2

def biplexCoreUseHdl (code : ℕ) : Bool := code = 2
def biplexCoreUseEmbedded (code : ℕ) : Bool := code = 1

def biplexCoreStageWidth (p : BiplexCoreP) (stage : ℕ) : ℕ :=
  if p.bitgrowth then min p.maxBits (p.inputBitWidth+stage-1) else p.inputBitWidth

def biplexCoreStageGrowth (p : BiplexCoreP) (stage : ℕ) : Bool :=
  p.bitgrowth && biplexCoreStageWidth p stage + 1 ≤ p.maxBits

def biplexCoreStageDownshift (p : BiplexCoreP) (stage : ℕ) : Bool :=
  p.hardcodeShifts && p.shiftSchedule.getD (stage-1) 0 = 1

/-- The scalar character-code comparison reached on the right of source `&&`.
Other text lengths are invalid when this comparison is evaluated. -/
def biplexCoreCharDepthGt (depth : ℕ) (chars : String) : Bool :=
  match chars.toList with
  | [c] => c.toNat < depth
  | _ => false

/-- Source `&&` short-circuits whenever the delay-limit test is false. -/
def biplexCoreBramTextValid (p : BiplexCoreP) : Bool :=
  (List.range p.FFTSize).all fun j =>
    p.FFTSize-(j+1) ≤ p.delaysBitLimit || p.bramLatencyText.toList.length = 1

/-- The literal source choice, with no numerical replacement for `num2str`. -/
def biplexCoreStageBram (p : BiplexCoreP) (stage : ℕ) : Bool :=
  p.FFTSize-stage > p.delaysBitLimit &&
    biplexCoreCharDepthGt (2^(p.FFTSize-stage)) p.bramLatencyText

def biplexCoreStageParams (p : BiplexCoreP) (stage : ℕ) : FftStageNP :=
  { nInputs:=p.nInputs, FFTSize:=p.FFTSize, FFTStage:=stage,
    inputBitWidth:=biplexCoreStageWidth p stage, binPtIn:=biplexCoreBinPt p,
    coeffBitWidth:=p.coeffBitWidth, floatingPoint:=p.floatingPoint,
    customFloat:=p.customFloat, expWidth:=p.expWidth, fracWidth:=p.fracWidth,
    bitgrowth:=biplexCoreStageGrowth p stage,
    downshift:=biplexCoreStageDownshift p stage, async:=p.async,
    addLatency:=p.addLatency, multLatency:=p.multLatency,
    bramLatency:=p.bramLatency, convLatency:=p.convLatency,
    addPipeLatency:=p.addPipeLatency, multPipeLatency:=p.multPipeLatency,
    quantization:=p.quantization, overflow:=p.overflow,
    delaysBram:=biplexCoreStageBram p stage,
    coeffsBitLimit:=p.coeffsBitLimit, coeffSharing:=p.coeffSharing,
    coeffDecimation:=p.coeffDecimation, maxFanout:=p.maxFanout,
    useHdl:=biplexCoreUseHdl (biplexCoreMultCode p stage),
    useEmbedded:=biplexCoreUseEmbedded (biplexCoreMultCode p stage),
    hardcodeShifts:=p.hardcodeShifts, dsp48Adders:=p.dsp48Adders }

/-- The source-written stage mask, including its normalized per-stage choices. -/
def biplexCoreStageMask (p : BiplexCoreP) (stage : ℕ) : List (String × String) :=
  let s := biplexCoreStageParams p stage
  [("n_inputs",toString p.nInputs),("FFTSize",toString p.FFTSize),
   ("FFTStage",toString stage),("input_bit_width",toString s.inputBitWidth),
   ("bin_pt_in",toString s.binPtIn),("coeff_bit_width",toString p.coeffBitWidth),
   ("floating_point",Prim.onOff p.floatingPoint),
   ("float_type",if p.customFloat then "custom" else "single"),
   ("exp_width",toString p.expWidth),("frac_width",toString p.fracWidth),
   ("async",Prim.onOff p.async),("downshift",Prim.onOff s.downshift),
   ("add_latency",toString p.addLatency),("mult_latency",toString p.multLatency),
   ("bram_latency",toString p.bramLatency),("conv_latency",toString p.convLatency),
   ("add_pipe_latency",toString p.addPipeLatency),
   ("mult_pipe_latency",toString p.multPipeLatency),
   ("quantization",p.quantization),("overflow",p.overflow),
   ("delays_bram",Prim.onOff s.delaysBram),
   ("coeffs_bit_limit",toString p.coeffsBitLimit),
   ("coeff_sharing",Prim.onOff p.coeffSharing),
   ("coeff_decimation",Prim.onOff p.coeffDecimation),
   ("max_fanout",toString p.maxFanout),("use_hdl",Prim.onOff s.useHdl),
   ("use_embedded",Prim.onOff s.useEmbedded),
   ("bitgrowth",Prim.onOff s.bitgrowth),
   ("hardcode_shifts",Prim.onOff p.hardcodeShifts),
   ("dsp48_adders",Prim.onOff p.dsp48Adders)]

/-- Edges emitted within the stage-creation loop, for one-based `stage`. -/
def biplexCoreStageWires (p : BiplexCoreP) (stage : ℕ) : List (Wire BiplexNode) :=
  if stage ≤ 1 then [] else
  [⟨.stage (stage-1),1,.stage stage,1⟩,
   ⟨.stage (stage-1),2,.stage stage,2⟩,
   ⟨.stage (stage-1),3,.stage stage,3⟩,
   ⟨.stage (stage-1),4,.stage stage,4⟩,
   ⟨.shift,1,.stage stage,5⟩] ++
  if p.async then [⟨.stage (stage-1),5,.stage stage,6⟩] else []

def biplexCoreWires (p : BiplexCoreP) : List (Wire BiplexNode) :=
  ((List.range p.FFTSize).flatMap (fun j => biplexCoreStageWires p (j+1))) ++
  [⟨.pol1,1,.stage 1,1⟩,⟨.pol2,1,.stage 1,2⟩,
   ⟨.constant,1,.stage 1,3⟩,⟨.sync,1,.stage 1,4⟩,
   ⟨.shift,1,.stage 1,5⟩] ++
  [⟨.stage p.FFTSize,1,.out1,1⟩,
   ⟨.stage p.FFTSize,2,.out2,1⟩,
   ⟨.stage p.FFTSize,3,.ofOut,1⟩,
   ⟨.stage p.FFTSize,4,.syncOut,1⟩] ++
  if p.async then [⟨.en,1,.stage 1,6⟩,
    ⟨.stage p.FFTSize,5,.dvalid,1⟩] else []

/-- Source node creation order. Stage primitives are already bound to generated child runners. -/
def biplexCoreNodes (p : BiplexCoreP) (stages : List (BiplexNode × Prim)) : List (BiplexNode × Prim) :=
  [(.sync,.inport 1),(.shift,.inport 2),(.pol1,.inport 3),(.pol2,.inport 4)] ++
  (if p.async then [(.en,.inport 5)] else []) ++
  [(.constant,.constant {w:=p.nInputs} 0 "0")] ++ stages ++
  [(.out1,.outport 2),(.out2,.outport 3),(.ofOut,.outport 4),(.syncOut,.outport 1)] ++
  if p.async then [(.dvalid,.outport 5)] else []

def biplexCoreRaw (p : BiplexCoreP) (stages : List (BiplexNode × Prim)) : Netlist BiplexNode :=
  Netlist.mk (biplexCoreNodes p stages) (biplexCoreWires p) biplexCoreName

def biplexCore (p : BiplexCoreP) : Except String (Netlist BiplexNode) := do
  if p.FFTSize=0 ∨ p.nInputs=0 then return Netlist.mk [] [] biplexCoreName
  if p.FFTSize<2 then throw "biplex_core_init: FFTSize must be at least 2"
  if p.hardcodeShifts && p.shiftSchedule.length < p.FFTSize then
    throw "model domain: short hardcoded shift schedule"
  if !((List.range p.FFTSize).all (fun j => biplexCoreMultCode p (j+1) ≤ 2)) then
    throw "model domain: unsupported multiplier specification"
  if !biplexCoreBramTextValid p then
    throw "model domain: non-scalar BRAM latency character comparison"
  let stages ← (List.range p.FFTSize).mapM fun j => do
    let k := j+1
    let child ← fftStageN (biplexCoreStageParams p k)
    let prim := Prim.lib "casper_library_ffts/fft_stage_n" (biplexCoreStageMask p k)
      (if p.async then 6 else 5) (if p.async then 5 else 4)
      (fun ins T => child.run ins T)
    pure (BiplexNode.stage k, prim)
  return (biplexCoreRaw p stages).clean

end Casper.Blocks
