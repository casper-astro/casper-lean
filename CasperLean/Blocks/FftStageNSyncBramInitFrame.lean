/- Frame inputs for the alternate initialized BRAM stage graph. These are
execution theorems for its real scheduler and child runners; the original FFT
initializer's numeric bank-image binding remains separate. -/
import CasperLean.Blocks.FftStageNSyncBramInitInputs
import CasperLean.Blocks.FftStageNSyncBramFrameData

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Conservative common point at which both commutator paths have washed out. -/
def fsbInitCutoff (p : FftStageNP) : ℕ :=
  2*(fftStageNDepth p+fftStageNFanLatency p+p.bramLatency)+fftStageNMuxLatency p

/-- This alternate graph has the original ordered stage nodes and wires, but
binds the two RAM libraries to explicit initialized bank contents. -/
def fftStageNSyncBramInitGraph (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ) :
    Netlist FSN := fsbRaw (fftStageNSyncBramInitialized p word init)

/-- Original source-form raw graph, with the exact alternate RAM semantics. -/
theorem fftStageNSyncBramInitGraph_source (p : FftStageNP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ha : p.async=false) (hb : fftStageNUsesBram p=true)
    (delay : FftStageSem) :
    fftStageNRaw p delay (fftStageNSyncBramInitialized p word init).ram
      (fftStageNSyncBramInitialized p word init).sync
      (fftStageNSyncBramInitialized p word init).butterfly =
      fftStageNSyncBramInitGraph p word init := by
  exact fftStageNRaw_sync_bram (fftStageNSyncBramInitialized p word init) ha hb delay

/-- Original scheduler on the alternate graph, with real child semantics. -/
theorem fftStageNSyncBramInitGraph_sem (p : FftStageNP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (fuel : ℕ) (ins : Array FSBStream) (T : ℕ) :
    Netlist.sem fuel (.ok (fftStageNSyncBramInitGraph p word init).clean) ins T =
      fftStageNSyncBramStreams (fftStageNSyncBramInitialized p word init) ins T := by
  rw [fftStageNSyncBramInitGraph,fsbRaw_clean]
  exact fsbRaw_run _ ins T

/-- The two real butterfly data input streams of the alternate graph. -/
def fsbInitButterflyInputs (p : FftStageNP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) : Array FSBStream :=
  let c := fftStageNSyncBramInitialized p word init
  #[fsbAt (fsbDelay1 c ins T) T 0,fsbAt (fsbDmux0 c ins T) T 0,
    fsbAt (fsbSyncDelay c ins T) T 0,fsbAt (fsbSlice0 c ins T) T 0]

/-- After both RAM tours, the actual alternate graph's butterfly inputs equal
the zero-translated graph's exact commutated words. No early words are equated. -/
theorem fsbInitButterflyInputs_after (p : FftStageNP) (word : ℕ)
    (h : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) (hsettled : fsbInitCutoff p≤t) :
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=fsdPackedWidth p},fsbDataA p x y rst t⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨{w:=fsdPackedWidth p},fsbDataB p x y rst t⟩ := by
  constructor
  · simpa [fsbInitButterflyInputs] using
      fsbInitDelay1_after p word h init ins T x y rst hx hy hr t ht hsettled
  · simpa [fsbInitButterflyInputs] using
      fsbInitDmux0_after p word h init ins T x y rst hx hy hr t ht hsettled

/-- Complete A/A pairing window at the real alternate butterfly input, once
its time is past the explicit two-RAM washout cutoff. -/
theorem fsbInitFrame_inputs_A (p : FftStageNP) (word : ℕ)
    (h : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t0 : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsbFrameStart p t0+2*fftStageNDepth p*b+j≤T)
    (hsettled : fsbInitCutoff p≤fsbFrameStart p t0+2*fftStageNDepth p*b+j) :
    let t := fsbFrameStart p t0+2*fftStageNDepth p*b+j
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},x (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},x (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)⟩ := by
  have hv := fsbFrame_pair_A p t0 b j hj x y
  have hs := fsbInitButterflyInputs_after p word h init ins T x y (syncImpulse t0) hx hy hr _ ht hsettled
  simpa [hv.1,hv.2] using hs

/-- Complete B/B pairing window at the alternate butterfly input after washout. -/
theorem fsbInitFrame_inputs_B (p : FftStageNP) (word : ℕ)
    (h : FftStageNSyncBramDataDomain p word) (init : ℕ → Ty → List ℕ)
    (ins : Array FSBStream) (T t0 : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (syncImpulse t0 s)))
    (b j : ℕ) (hj : j<fftStageNDepth p)
    (ht : fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j≤T)
    (hsettled : fsbInitCutoff p≤fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j) :
    let t := fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j
    ((fsbInitButterflyInputs p word init ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},y (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p)⟩ ∧
    ((fsbInitButterflyInputs p word init ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},y (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)%2^(fsdPackedWidth p)⟩ := by
  have hv := fsbFrame_pair_B p t0 b j hj x y
  have hs := fsbInitButterflyInputs_after p word h init ins T x y (syncImpulse t0) hx hy hr _ ht hsettled
  simpa [hv.1,hv.2] using hs

end Casper.Blocks
