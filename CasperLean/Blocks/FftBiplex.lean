/- Source graph of `fft_biplex_init.m` at casper-astro/mlib_devel
0b8150e7eac330f9a32a30974579a92c6bc01218, SHA-256
caa0a6a3c55658be89372823cfb9d1bf2140be3bc54b22487034e760cb14ef15.

The parent executes the actual generated biplex_core, biplex_cplx_unscrambler,
bus_create and bus_expand child drawings. The source leaves several child
mask fields unspecified; `coreImplicit` and `syncEnableDefault` record the
effective reused/library values instead of assigning source values to them.
`bramLatencyText` must be MATLAB's actual num2str(bram_latency), as required by
the existing biplex_core transcription. The reorder children's existing nested
semantic and numerical-initialization boundaries remain in force. No new
Simulink validation or ideal FFT/reorder equivalence is claimed here.
-/
import CasperLean.Blocks.BiplexCplxUnscrambler
import CasperLean.Blocks.BiplexCore
import CasperLean.Blocks.Bus

namespace Casper.Blocks
open Casper.HW

/-- Explicit source masks and the effective values of child masks left unset. -/
structure FftBiplexP where
  nStreams : ℕ := 1
  nInputs : ℕ := 1
  FFTSize : ℕ := 2
  inputBitWidth : ℕ := 18
  binPtIn : ℤ := 17
  coeffBitWidth : ℕ := 18
  async : Bool := false
  addLatency : ℕ := 1
  multLatency : ℕ := 2
  bramLatency : ℕ := 2
  /-- Must be the actual MATLAB num2str result. -/
  bramLatencyText : String := "2"
  convLatency : ℕ := 1
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : ℕ := 8
  coeffsBitLimit : ℕ := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : ℕ := 4
  multSpec : List ℕ := [2]
  bitgrowth : Bool := false
  maxBits : ℕ := 18
  hardcodeShifts : Bool := false
  shiftSchedule : List ℕ := [1,1]
  dsp48Adders : Bool := false
  /-- Effective child parameters that the parent script leaves unspecified. -/
  coreImplicit : BiplexCoreP := {}
  /-- Effective default/reused synchronous Constant mask in the unscrambler. -/
  syncEnableDefault : Bool := true
  deriving Repr

inductive FftBiplexV
  | evenBus | oddBus | evenSplit | oddSplit | sync | shift | syncOut | overflow
  | en | valid | dataIn (stream lane : ℕ) | dataOut (stream lane : ℕ)
  | core | unscrambler
  deriving DecidableEq, Repr

def fftBiplexName : FftBiplexV → String
  | .evenBus => "even_bussify" | .oddBus => "odd_bussify"
  | .evenSplit => "pol0_debus" | .oddSplit => "pol1_debus"
  | .sync => "sync" | .shift => "shift" | .syncOut => "sync_out" | .overflow => "of"
  | .en => "en" | .valid => "dvalid"
  | .dataIn s i => s!"pol{s}{i}_in" | .dataOut s i => s!"pol{s}{i}_out"
  | .core => "biplex_core" | .unscrambler => "biplex_cplx_unscrambler"

def fftBiplexBusNum (p : FftBiplexP) : ℕ := p.nInputs*p.nStreams

def fftBiplexBinPt (p : FftBiplexP) : ℤ :=
  if p.binPtIn= -1 then (p.inputBitWidth : ℤ)-1 else p.binPtIn

def fftBiplexOutputBits (p : FftBiplexP) : ℕ :=
  if p.bitgrowth then min (p.inputBitWidth+p.FFTSize) p.maxBits else p.inputBitWidth

/-- multiplier_specification's scalar expansion, short-list fill and truncation. -/
def fftBiplexMultSpec (p : FftBiplexP) : List ℕ :=
  if p.multSpec.length=1 then List.replicate p.FFTSize (p.multSpec.getD 0 2)
  else (List.range p.FFTSize).map fun i => p.multSpec.getD i 2

/-- Actual core mask: only fields written by fft_biplex overwrite coreImplicit. -/
def fftBiplexCoreParams (p : FftBiplexP) : BiplexCoreP :=
  {p.coreImplicit with
    nInputs:=fftBiplexBusNum p, FFTSize:=p.FFTSize, inputBitWidth:=p.inputBitWidth,
    binPtIn:=fftBiplexBinPt p, coeffBitWidth:=p.coeffBitWidth, async:=p.async,
    addLatency:=p.addLatency, multLatency:=p.multLatency, bramLatency:=p.bramLatency,
    bramLatencyText:=p.bramLatencyText, convLatency:=p.convLatency,
    quantization:=p.quantization, overflow:=p.overflow, delaysBitLimit:=p.delaysBitLimit,
    coeffsBitLimit:=p.coeffsBitLimit, coeffSharing:=p.coeffSharing,
    coeffDecimation:=p.coeffDecimation, maxFanout:=p.maxFanout,
    multSpec:=fftBiplexMultSpec p, bitgrowth:=p.bitgrowth, maxBits:=p.maxBits,
    hardcodeShifts:=p.hardcodeShifts, shiftSchedule:=p.shiftSchedule,
    dsp48Adders:=p.dsp48Adders}

def fftBiplexUnscramblerParams (p : FftBiplexP) : BiplexCplxUnscramblerP :=
  {FFTSize:=p.FFTSize, bramLatency:=p.bramLatency, coeffsBitLimit:=p.coeffsBitLimit,
   async:=p.async, syncEnableDefault:=p.syncEnableDefault}

def fftBiplexCoreMask (p : FftBiplexP) : List (String × String) :=
  [("n_inputs",toString (fftBiplexBusNum p)),("FFTSize",toString p.FFTSize),
   ("input_bit_width",toString p.inputBitWidth),("bin_pt_in",toString (fftBiplexBinPt p)),
   ("coeff_bit_width",toString p.coeffBitWidth),("async",Prim.onOff p.async),
   ("add_latency",toString p.addLatency),("mult_latency",toString p.multLatency),
   ("bram_latency",p.bramLatencyText),("conv_latency",toString p.convLatency),
   ("quantization",p.quantization),("overflow",p.overflow),
   ("delays_bit_limit",toString p.delaysBitLimit),("coeffs_bit_limit",toString p.coeffsBitLimit),
   ("coeff_sharing",Prim.onOff p.coeffSharing),("coeff_decimation",Prim.onOff p.coeffDecimation),
   ("max_fanout",toString p.maxFanout),
   ("mult_spec",mat2str ((fftBiplexMultSpec p).map Int.ofNat)),
   ("bitgrowth",Prim.onOff p.bitgrowth),("max_bits",toString p.maxBits),
   ("hardcode_shifts",Prim.onOff p.hardcodeShifts),
   ("shift_schedule",mat2str (p.shiftSchedule.map Int.ofNat)),
   ("dsp48_adders",Prim.onOff p.dsp48Adders)]

def fftBiplexCorePrim (p : FftBiplexP) : Prim :=
  .lib "casper_library_ffts/biplex_core" (fftBiplexCoreMask p)
    (if p.async then 5 else 4) (if p.async then 5 else 4)
    (Netlist.sem 64 (biplexCore (fftBiplexCoreParams p)))

def fftBiplexUnscramblerPrim (p : FftBiplexP) : Prim :=
  .lib "casper_library_ffts_internal/biplex_cplx_unscrambler"
    [("FFTSize",toString p.FFTSize),("bram_latency",p.bramLatencyText),
     ("coeffs_bit_limit",toString p.coeffsBitLimit),("async",Prim.onOff p.async)]
    (if p.async then 4 else 3) (if p.async then 4 else 3)
    (Netlist.sem 64 (biplexCplxUnscrambler (fftBiplexUnscramblerParams p)))

def fftBiplexBus (p : FftBiplexP) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum",toString (fftBiplexBusNum p))]
    (fftBiplexBusNum p) 1 (Netlist.sem 64 (busCreate (fftBiplexBusNum p)))

def fftBiplexSplit (p : FftBiplexP) : Prim :=
  .lib "casper_library_flow_control/bus_expand"
    [("mode","divisions of equal size"),("outputNum",toString (fftBiplexBusNum p)),
     ("outputWidth",toString (2*fftBiplexOutputBits p)),("outputBinaryPt","0"),
     ("outputArithmeticType","0")]
    1 (fftBiplexBusNum p) (Netlist.sem 64
      (busExpand ⟨true,fftBiplexBusNum p,[2*fftBiplexOutputBits p],[0],[0]⟩))

def fftBiplexDataNodes (p : FftBiplexP) : List (FftBiplexV × Prim) :=
  (List.range p.nStreams).flatMap fun s => (List.range (2*p.nInputs)).flatMap fun n =>
    let base := s*(2*p.nInputs)
    [(.dataIn s n,.inport (3+base+n)),(.dataOut s n,.outport (2+base+n))]

/-- The source concatenates decimal stream/lane numbers without a separator.
If two generated names coincide, MATLAB reuses one block instead of creating
the two distinct keys in this drawing. Such layouts are outside this model. -/
def fftBiplexDataNamesUnique (p : FftBiplexP) : Bool :=
  decide (((fftBiplexDataNodes p).map fun node => fftBiplexName node.1).Nodup)

def fftBiplexDataWires (p : FftBiplexP) : List (Wire FftBiplexV) :=
  (List.range p.nStreams).flatMap fun s => (List.range (2*p.nInputs)).flatMap fun n =>
    let base := s*(2*p.nInputs)
    [⟨.dataIn s n,1,(if n%2=0 then .evenBus else .oddBus),(base+n)/2+1⟩,
     ⟨(if (base+n)%2=0 then .evenSplit else .oddSplit),(base+n)/2+1,.dataOut s n,1⟩]

/-- Source creation order and physical port routing, before cleanup. -/
def fftBiplexRaw (p : FftBiplexP) : Netlist FftBiplexV :=
  ⟨[(.evenBus,fftBiplexBus p),(.oddBus,fftBiplexBus p),
    (.evenSplit,fftBiplexSplit p),(.oddSplit,fftBiplexSplit p),
    (.sync,.inport 1),(.shift,.inport 2),(.syncOut,.outport 1),
    (.overflow,.outport (2+2*fftBiplexBusNum p))] ++
    (if p.async then [(.en,.inport (3+2*fftBiplexBusNum p)),
      (.valid,.outport (3+2*fftBiplexBusNum p))] else []) ++
    fftBiplexDataNodes p ++ [(.core,fftBiplexCorePrim p),(.unscrambler,fftBiplexUnscramblerPrim p)],
   fftBiplexDataWires p ++
    [⟨.sync,1,.core,1⟩,⟨.shift,1,.core,2⟩,⟨.evenBus,1,.core,3⟩,⟨.oddBus,1,.core,4⟩,
     ⟨.core,1,.unscrambler,3⟩,⟨.core,2,.unscrambler,1⟩,⟨.core,3,.unscrambler,2⟩,
     ⟨.core,4,.overflow,1⟩] ++
    (if p.async then [⟨.en,1,.core,5⟩,⟨.core,5,.unscrambler,4⟩,⟨.unscrambler,4,.valid,1⟩] else []) ++
    [⟨.unscrambler,3,.syncOut,1⟩,⟨.unscrambler,1,.evenSplit,1⟩,⟨.unscrambler,2,.oddSplit,1⟩],
   fftBiplexName⟩

/-- The source checks FFTSize then n_inputs before drawing. Child-generator
errors are retained; user-data/unchanged-state UI effects are outside this model. -/
def fftBiplex (p : FftBiplexP) : Except String (Netlist FftBiplexV) := do
  if p.FFTSize=0 then throw "FFTSize cannot be zero"
  if p.nInputs=0 then throw "n_inputs cannot be zero"
  if !fftBiplexDataNamesUnique p then throw "model domain: colliding source data block names"
  let _ ← biplexCore (fftBiplexCoreParams p)
  let _ ← biplexCplxUnscrambler (fftBiplexUnscramblerParams p)
  pure (fftBiplexRaw p).clean

end Casper.Blocks
