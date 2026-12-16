/- Candidate streams of the source fft_biplex wrapper. Every nested value is
computed using the original generated library primitive. -/
import CasperLean.Blocks.FftBiplexClean
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev FbrStream := Array (Option TV)
abbrev FbrOutputs := Array FbrStream

def fbrAt (outs : FbrOutputs) (T q : ℕ) : FbrStream :=
  outs[q]?.getD (Array.replicate (T+1) none)

def fbrInput (ins : Array FbrStream) (T port : ℕ) : FbrOutputs :=
  runBlockStreams ins T (.inport port) []

/-- Original source stream/lane coordinates at one bus-creator input slot. -/
def fbrBusSource (p : FftBiplexP) (j : ℕ) (odd : Bool) : ℕ × ℕ :=
  (j/p.nInputs,2*(j%p.nInputs)+(if odd then 1 else 0))

def fbrDataPort (p : FftBiplexP) (s n : ℕ) : ℕ := 3+s*(2*p.nInputs)+n

def fbrBus (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) (odd : Bool) : FbrOutputs :=
  runBlockStreams ins T (fftBiplexBus p) ((List.range (fftBiplexBusNum p)).map fun j =>
    let v := fbrBusSource p j odd
    fbrAt (fbrInput ins T (fbrDataPort p v.1 v.2)) T 0)

def fbrCore (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) : FbrOutputs :=
  runBlockStreams ins T (fftBiplexCorePrim p)
    ([fbrAt (fbrInput ins T 1) T 0,fbrAt (fbrInput ins T 2) T 0,
      fbrAt (fbrBus p ins T false) T 0,fbrAt (fbrBus p ins T true) T 0] ++
      if p.async then [fbrAt (fbrInput ins T (3+2*fftBiplexBusNum p)) T 0] else [])

def fbrUnscrambler (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) : FbrOutputs :=
  let c := fbrCore p ins T
  runBlockStreams ins T (fftBiplexUnscramblerPrim p)
    ([fbrAt c T 1,fbrAt c T 2,fbrAt c T 0] ++ if p.async then [fbrAt c T 4] else [])

def fbrSplit (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) (odd : Bool) : FbrOutputs :=
  runBlockStreams ins T (fftBiplexSplit p) [fbrAt (fbrUnscrambler p ins T) T (if odd then 1 else 0)]

def fbrPort (ins : Array FbrStream) (T port : ℕ) (out : FbrOutputs) (q : ℕ) : FbrOutputs :=
  runBlockStreams ins T (.outport port) [fbrAt out T q]

def fbrValue (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) : FftBiplexV → FbrOutputs
  | .evenBus => fbrBus p ins T false | .oddBus => fbrBus p ins T true
  | .evenSplit => fbrSplit p ins T false | .oddSplit => fbrSplit p ins T true
  | .sync => fbrInput ins T 1 | .shift => fbrInput ins T 2
  | .syncOut => fbrPort ins T 1 (fbrUnscrambler p ins T) 2
  | .overflow => fbrPort ins T (2+2*fftBiplexBusNum p) (fbrCore p ins T) 3
  | .en => fbrInput ins T (3+2*fftBiplexBusNum p)
  | .valid => fbrPort ins T (3+2*fftBiplexBusNum p) (fbrUnscrambler p ins T) 3
  | .dataIn s n => fbrInput ins T (fbrDataPort p s n)
  | .dataOut s n =>
      let k := s*(2*p.nInputs)+n
      fbrPort ins T (2+k) (fbrSplit p ins T (k%2≠0)) (k/2)
  | .core => fbrCore p ins T | .unscrambler => fbrUnscrambler p ins T

def fbrValues (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) : Array FbrOutputs :=
  (fftBiplexRaw p).blocks.toArray.map fun v => fbrValue p ins T v.1

end Casper.Blocks
