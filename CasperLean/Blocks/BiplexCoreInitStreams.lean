/- Exact parent wires and actual child calls for the initialized stage cascade. -/
import CasperLean.Blocks.BiplexCoreInitGraph

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual finite-prefix inputs wired to successive initialized source stages. -/
def bciInputs (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) : ℕ → Array BcsStream
  | 0 => biplexCoreSyncInitialInputs p ins T
  | k+1 => fsnCascadeInputs
      (Netlist.sem 64 (fsnInitStage (biplexCoreStageParams p (k+1)) (words (k+1)) (inits (k+1)))
        (bciInputs p words inits ins T k) T)
      T (fsdInput ins T 1)

def bciStageOutputs (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T k : ℕ) : Array BcsStream :=
  Netlist.sem 64 (fsnInitStage (biplexCoreStageParams p k) (words k) (inits k))
    (bciInputs p words inits ins T (k-1)) T

/-- Every actual initialized stage has exactly the source's four physical
output streams, including absent or varying-type samples. -/
theorem fsnInit_sem_size (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array BcsStream) :
    (Netlist.sem fuel (fsnInitStage p word init) ins T).size=4 := by
  cases hb : fftStageNUsesBram p
  · simpa [fsnInitStage,hb] using fftStageN_sync_sem_size p (fsnInitDomain_sync p word d) q o hq ho fuel T ins
  · rw [show fsnInitStage p word init=.ok (fftStageNSyncBramInitGraph p word init).clean by simp [fsnInitStage,hb],
      fftStageNSyncBramInitGraph_sem]
    rfl

private theorem bci_four_ports {α : Type} (outs : Array α) (z : α) (hs : outs.size=4) :
    (List.range 4).toArray.map (fun k => outs[k]?.getD z)=outs := by
  apply Array.ext
  · simp [hs]
  · intro i hi hi'
    simp [hi']

private theorem bci_stage_call (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize)
    (ins : Array BcsStream) (T : ℕ) (srcs : List BcsStream) :
    runBlockStreams ins T (bcsPrim p (bciChild p words inits) (.stage k)) srcs=
      Netlist.sem 64 (fsnInitStage (biplexCoreStageParams p k) (words k) (inits k)) srcs.toArray T := by
  have hs := fsnInit_sem_size (biplexCoreStageParams p k) (words k) (d.stage k hk hN)
    (inits k) q o hq ho 64 T srcs.toArray
  rw [bciChild_success p words inits d q o hq ho k hk hN] at hs ⊢
  exact bci_four_ports ((bciChild p words inits k).run srcs.toArray T) (Array.replicate (T+1) none) hs

private theorem bci_front_pol1 (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p (bciChild p words inits) ins T .pol1=fsdInput ins T 2 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]
private theorem bci_front_pol2 (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p (bciChild p words inits) ins T .pol2=fsdInput ins T 3 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]
private theorem bci_front_sync (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p (bciChild p words inits) ins T .sync=fsdInput ins T 0 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]
private theorem bci_front_shift (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p (bciChild p words inits) ins T .shift=fsdInput ins T 1 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]
private theorem bci_front_zero (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p (bciChild p words inits) ins T .constant=biplexCoreSyncZero p T := by
  have hp : (1:ℤ)≤2^p.nInputs := by
    have : (0:ℤ)<2^p.nInputs := pow_pos (by omega) _
    omega
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,biplexCoreSyncZero,
    Prim.evalComb,Prim.stateful,Prim.latency,fit,lo,hi,toBits,hp]

/-- The original parent's bound-library recurrence equals the actual mixed
initialized source-stage cascade, for arbitrary optional input streams. -/
theorem bcsStageOutputs_eq_init (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    bcsStageOutputs p (bciChild p words inits) ins T k=bciStageOutputs p words inits ins T k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bcsStageOutputs]
    rw [bci_stage_call p words inits d q o hq ho (k+1) hk hN]
    cases k with
    | zero =>
      simp only [↓reduceIte,bci_front_pol1,bci_front_pol2,bci_front_zero,
        bci_front_sync,bci_front_shift]
      rfl
    | succ k =>
      simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte]
      rw [ih (by omega) (by omega),bci_front_shift]
      rfl

/-- Exact physical output streams of the actual initialized parent scheduler. -/
theorem biplexCoreInitRaw_sem (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) :
    Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T =
      #[fsdAt (bciStageOutputs p words inits ins T p.FFTSize) T 3,
        fsdAt (bciStageOutputs p words inits ins T p.FFTSize) T 0,
        fsdAt (bciStageOutputs p words inits ins T p.FFTSize) T 1,
        fsdAt (bciStageOutputs p words inits ins T p.FFTSize) T 2] := by
  rw [biplexCoreInitRaw_clean p words inits d.source.synchronous]
  change (biplexCoreInitRaw p words inits).run ins T=_
  rw [biplexCoreInitRaw_run p words inits d.source.synchronous (by have := d.source.fft_min; omega),
    bcsStageOutputs_eq_init p words inits d q o hq ho ins T p.FFTSize (by have := d.source.fft_min; omega) (Nat.le_refl _)]
  rfl

end Casper.Blocks
