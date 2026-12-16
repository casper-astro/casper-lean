/- Actual optional streams of the literal source wrapper, parameterized by
its real core initializer. Every child remains its original generated runner. -/
import CasperLean.Blocks.FftBiplexCoreSource
import CasperLean.Blocks.FftBiplexRunOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def fbsCore (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ) : FbrOutputs :=
  runBlockStreams ins T (fftBiplexCoreSourcePrim p core)
    ([fbrAt (fbrInput ins T 1) T 0,fbrAt (fbrInput ins T 2) T 0,
      fbrAt (fbrBus p ins T false) T 0,fbrAt (fbrBus p ins T true) T 0] ++
      if p.async then [fbrAt (fbrInput ins T (3+2*fftBiplexBusNum p)) T 0] else [])

def fbsUnscrambler (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ) : FbrOutputs :=
  let c := fbsCore p core ins T
  runBlockStreams ins T (fftBiplexUnscramblerPrim p)
    ([fbrAt c T 1,fbrAt c T 2,fbrAt c T 0] ++ if p.async then [fbrAt c T 4] else [])

def fbsSplit (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ) (odd : Bool) : FbrOutputs :=
  runBlockStreams ins T (fftBiplexSplit p) [fbrAt (fbsUnscrambler p core ins T) T (if odd then 1 else 0)]

def fbsValue (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ) : FftBiplexV → FbrOutputs
  | .evenBus => fbrBus p ins T false | .oddBus => fbrBus p ins T true
  | .evenSplit => fbsSplit p core ins T false | .oddSplit => fbsSplit p core ins T true
  | .sync => fbrInput ins T 1 | .shift => fbrInput ins T 2
  | .syncOut => fbrPort ins T 1 (fbsUnscrambler p core ins T) 2
  | .overflow => fbrPort ins T (2+2*fftBiplexBusNum p) (fbsCore p core ins T) 3
  | .en => fbrInput ins T (3+2*fftBiplexBusNum p)
  | .valid => fbrPort ins T (3+2*fftBiplexBusNum p) (fbsUnscrambler p core ins T) 3
  | .dataIn s n => fbrInput ins T (fbrDataPort p s n)
  | .dataOut s n =>
      let k := s*(2*p.nInputs)+n
      fbrPort ins T (2+k) (fbsSplit p core ins T (k%2≠0)) (k/2)
  | .core => fbsCore p core ins T | .unscrambler => fbsUnscrambler p core ins T

def fbsValues (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) (ins : Array FbrStream) (T : ℕ) : Array FbrOutputs :=
  (fftBiplexCoreSourceRaw p core).blocks.toArray.map fun v => fbsValue p core ins T v.1


end Casper.Blocks
