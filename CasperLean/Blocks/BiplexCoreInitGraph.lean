/- Source biplex graph with actual initialized BRAM-stage children. -/
import CasperLean.Blocks.FftStageNSyncInitPresence
import CasperLean.Blocks.BiplexCoreSyncRunBridge

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source parent domain and an explicit successful bank-word domain at each
stage. This contains no child-semantic or numerical-initializer assumption. -/
structure BiplexCoreInitDomain (p : BiplexCoreP) (words : ℕ → ℕ) : Prop where
  source : BiplexCoreSyncDomain p
  stage : ∀ k, 1≤k → k≤p.FFTSize →
    FftStageNSyncInitDomain (biplexCoreStageParams p k) (words k)

/-- The actual generated stage graph, with the explicit initialized BRAM
branch. The fallback is used only outside the proved source stage domain. -/
def bciChild (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ) (k : ℕ) : Netlist FSN :=
  match fsnInitStage (biplexCoreStageParams p k) (words k) (inits k) with
  | .ok nl => nl
  | .error _ => fsdRaw (fftStageNSyncDistResolved (biplexCoreStageParams p k))

/-- The parent retains every original source node, mask and wire while each
BRAM child binds the specified actual initialized-bank stage graph. -/
def biplexCoreInitRaw (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ) : Netlist BiplexNode :=
  bcsRaw p (bciChild p words inits)

theorem bciChild_success (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    fsnInitStage (biplexCoreStageParams p k) (words k) (inits k)=.ok (bciChild p words inits k) := by
  obtain ⟨nl,h⟩ := fsnInitStage_success (biplexCoreStageParams p k) (words k) (d.stage k hk hN)
    (inits k) q o hq ho
  simp [bciChild,h]

/-- Exact source parent graph and cleanup with the genuinely bound stage children. -/
theorem biplexCoreInitRaw_source (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ha : p.async=false) :
    biplexCoreInitRaw p words inits=
      biplexCoreRaw p (biplexCoreBoundStages p (bciChild p words inits)) :=
  bcsRaw_eq p (bciChild p words inits) ha

theorem biplexCoreInitRaw_clean (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ha : p.async=false) : (biplexCoreInitRaw p words inits).clean=biplexCoreInitRaw p words inits := by
  rw [biplexCoreInitRaw_source p words inits ha,biplexCore_bound_clean]

/-- Original scheduler on the source parent graph, for arbitrary optional and
varying-type inputs. No initialized-value or eval/run assumption occurs. -/
theorem biplexCoreInitRaw_run (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ha : p.async=false) (hf : 1≤p.FFTSize) (ins : Array BcsStream) (T : ℕ) :
    (biplexCoreInitRaw p words inits).run ins T=
      #[bcsAt (bcsStageOutputs p (bciChild p words inits) ins T p.FFTSize) T 3,
        bcsAt (bcsStageOutputs p (bciChild p words inits) ins T p.FFTSize) T 0,
        bcsAt (bcsStageOutputs p (bciChild p words inits) ins T p.FFTSize) T 1,
        bcsAt (bcsStageOutputs p (bciChild p words inits) ins T p.FFTSize) T 2] :=
  bcsRaw_run p (bciChild p words inits) ha hf ins T

end Casper.Blocks
