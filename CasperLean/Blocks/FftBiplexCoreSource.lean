/- Literal source fft_biplex context with its actual core initializer exposed.
The original checks, child error order, masks, wires and cleanup are retained. -/
import CasperLean.Blocks.FftBiplexRunInit
import CasperLean.Blocks.BiplexCoreInitSourceGenerator

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fftBiplexCoreSourcePrim (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) : Prim :=
  .lib "casper_library_ffts/biplex_core" (fftBiplexCoreMask p)
    (if p.async then 5 else 4) (if p.async then 5 else 4)
    (Netlist.sem 64 core)

def fftBiplexCoreSourceRaw (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) : Netlist FftBiplexV :=
  ⟨[(.evenBus,fftBiplexBus p),(.oddBus,fftBiplexBus p),
    (.evenSplit,fftBiplexSplit p),(.oddSplit,fftBiplexSplit p),
    (.sync,.inport 1),(.shift,.inport 2),(.syncOut,.outport 1),
    (.overflow,.outport (2+2*fftBiplexBusNum p))] ++
    (if p.async then [(.en,.inport (3+2*fftBiplexBusNum p)),
      (.valid,.outport (3+2*fftBiplexBusNum p))] else []) ++
    fftBiplexDataNodes p ++ [(.core,fftBiplexCoreSourcePrim p core),(.unscrambler,fftBiplexUnscramblerPrim p)],
   fftBiplexDataWires p ++
    [⟨.sync,1,.core,1⟩,⟨.shift,1,.core,2⟩,⟨.evenBus,1,.core,3⟩,⟨.oddBus,1,.core,4⟩,
     ⟨.core,1,.unscrambler,3⟩,⟨.core,2,.unscrambler,1⟩,⟨.core,3,.unscrambler,2⟩,
     ⟨.core,4,.overflow,1⟩] ++
    (if p.async then [⟨.en,1,.core,5⟩,⟨.core,5,.unscrambler,4⟩,⟨.unscrambler,4,.valid,1⟩] else []) ++
    [⟨.unscrambler,3,.syncOut,1⟩,⟨.unscrambler,1,.evenSplit,1⟩,⟨.unscrambler,2,.oddSplit,1⟩],
   fftBiplexName⟩

def fftBiplexCoreSource (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) : Except String (Netlist FftBiplexV) := do
  if p.FFTSize=0 then throw "FFTSize cannot be zero"
  if p.nInputs=0 then throw "n_inputs cannot be zero"
  if !fftBiplexDataNamesUnique p then throw "model domain: colliding source data block names"
  let _ ← core
  let _ ← biplexCplxUnscrambler (fftBiplexUnscramblerParams p)
  pure (fftBiplexCoreSourceRaw p core).clean

/-- Substituting the original core result recovers the unchanged initializer
definitionally, including empty/error cases and the actual library closure. -/
theorem fftBiplexCoreSource_original (p : FftBiplexP) :
    fftBiplexCoreSource p (biplexCore (fftBiplexCoreParams p)) = fftBiplex p := rfl

/-- Only the core library interpretation is exposed; every original physical
wire is retained for either source-generated core. -/
theorem fftBiplexCoreSourceRaw_wires (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) :
    (fftBiplexCoreSourceRaw p core).wires = (fftBiplexRaw p).wires := rfl

/-- Successful actual children and the original wrapper guards produce this
same cleaned source context. Child failures still occur in their source order. -/
theorem fftBiplexCoreSource_generate (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode))
    (hf : 0 < p.FFTSize) (hi : 0 < p.nInputs)
    (hn : fftBiplexDataNamesUnique p = true)
    (nl : Netlist BiplexNode) (hc : core = .ok nl)
    (unscr : Netlist BiplexCplxUnscramblerV)
    (hu : biplexCplxUnscrambler (fftBiplexUnscramblerParams p) = .ok unscr) :
    fftBiplexCoreSource p core = .ok (fftBiplexCoreSourceRaw p core).clean := by
  simp [fftBiplexCoreSource, Nat.ne_of_gt hf, Nat.ne_of_gt hi, hn, hc, hu,
    bind, Except.bind, pure, Except.pure]

/-- The original outer source initializer, invoking the complete source-bound
core with its actual resolved bank matrices. The unscrambler is unchanged. -/
def fftBiplexInitSource (p : FftBiplexP)
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) :
    Except String (Netlist FftBiplexV) :=
  fftBiplexCoreSource p (biplexCoreInitSource (fftBiplexCoreParams p) plan)

/-- The source-bound complete FFT initializer equals the original one when
the accepted bank images are zero. Source packing/callback theorems discharge
this precise image condition; no ideal FFT or child behavior is assumed. -/
theorem fftBiplexInitSource_zero (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (hz : ∀ k (hk : BciSourceIndex (fftBiplexCoreParams p) k), ∀ r i,
      (busSpramSourceFinalOutput (plan.stage k hk).final).words r i = 0) :
    fftBiplexInitSource p plan = fftBiplex p := by
  unfold fftBiplexInitSource
  rw [biplexCoreInitSource_zero (fftBiplexCoreParams p) d plan q o hq ho hz]
  exact fftBiplexCoreSource_original p

/-- The equality covers every physical output, all startup cycles, missing
samples and changing input types. It does not require a warmup or legal sync history. -/
theorem fftBiplexInitSource_zero_sem (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization = twiddleGeneralQuantString q)
    (ho : p.overflow = twiddleGeneralOverflowString o)
    (hz : ∀ k (hk : BciSourceIndex (fftBiplexCoreParams p) k), ∀ r i,
      (busSpramSourceFinalOutput (plan.stage k hk).final).words r i = 0)
    (fuel T : ℕ) (ins : Array FbrStream) :
    Netlist.sem fuel (fftBiplexInitSource p plan) ins T =
      Netlist.sem fuel (fftBiplex p) ins T := by
  rw [fftBiplexInitSource_zero p d plan q o hq ho hz]

end Casper.Blocks
