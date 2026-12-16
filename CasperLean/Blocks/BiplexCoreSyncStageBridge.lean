/- Actual bound library calls coincide with the proved generated-stage cascade. -/
import CasperLean.Blocks.BiplexCoreRunStreams
import CasperLean.Blocks.BiplexCoreSyncValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Every supported synchronous source stage has exactly four physical outputs,
even when its data samples are absent or change type. -/
theorem fftStageN_sync_sem_size (p : FftStageNP) (d : FftStageNSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    (Netlist.sem fuel (fftStageN p) ins T).size=4 := by
  cases d with
  | distPass h => rw [fftStageN_sync_dist_pass_sem p h q o hq ho]; rfl
  | bramPass w h => rw [fftStageN_sync_bram_pass_sem p w h q o hq ho]; rfl
  | distTwo h => rw [fftStageN_sync_dist_two_sem p h q o hq ho]; rfl
  | bramTwo w h => rw [fftStageN_sync_bram_two_sem p w h q o hq ho]; rfl
  | distTable h => rw [fftStageN_sync_dist_table_sem p h q o hq ho]; rfl
  | bramTable w h => rw [fftStageN_sync_bram_table_sem p w h q o hq ho]; rfl

private theorem four_ports {α : Type} (outs : Array α) (z : α) (hs : outs.size=4) :
    (List.range 4).toArray.map (fun k => outs[k]?.getD z)=outs := by
  apply Array.ext
  · simp [hs]
  · intro i hi hi'
    simp [hi']

private theorem bcs_stage_call (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (children : ℕ → Netlist FSN) (k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize)
    (hg : fftStageN (biplexCoreStageParams p k)=.ok (children k))
    (ins : Array BcsStream) (T : ℕ) (srcs : List BcsStream) :
    runBlockStreams ins T (bcsPrim p children (.stage k)) srcs=
      Netlist.sem 64 (fftStageN (biplexCoreStageParams p k)) srcs.toArray T := by
  have hs := fftStageN_sync_sem_size (biplexCoreStageParams p k)
    (biplexCore_sync_stage_domain p d k hk hN) q o hq ho 64 T srcs.toArray
  rw [hg] at hs ⊢
  exact four_ports ((children k).run srcs.toArray T) (Array.replicate (T+1) none) hs

private theorem bcs_front_pol1 (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p children ins T .pol1=fsdInput ins T 2 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]

private theorem bcs_front_pol2 (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p children ins T .pol2=fsdInput ins T 3 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]

private theorem bcs_front_sync (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p children ins T .sync=fsdInput ins T 0 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]

private theorem bcs_front_shift (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p children ins T .shift=fsdInput ins T 1 := by
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,fsdInput]

private theorem bcs_front_zero (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) :
    bcsFrontStream p children ins T .constant=biplexCoreSyncZero p T := by
  have hp : (1:ℤ)≤2^p.nInputs := by
    have : (0:ℤ)<2^p.nInputs := pow_pos (by omega) _
    omega
  simp [bcsFrontStream,bcsAt,bcsPrim,runBlockStreams,biplexCoreSyncZero,
    Prim.evalComb,Prim.stateful,Prim.latency,fit,lo,hi,toBits,hp]

/-- The parent's exact bound-library recurrence is the actual generated-child
cascade. The four-port library wrapper is proved harmless using source output shape. -/
theorem bcsStageOutputs_eq_sync (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (children : ℕ → Netlist FSN)
    (hchild : ∀ j<p.FFTSize, fftStageN (biplexCoreStageParams p (j+1))=.ok (children (j+1)))
    (ins : Array BcsStream) (T k : ℕ) (hk : 1≤k) (hN : k≤p.FFTSize) :
    bcsStageOutputs p children ins T k=biplexCoreSyncStageOutputs p ins T k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bcsStageOutputs]
    rw [bcs_stage_call p d q o hq ho children (k+1) hk hN (hchild k (by omega))]
    cases k with
    | zero =>
      simp only [↓reduceIte,bcs_front_pol1,bcs_front_pol2,bcs_front_zero,
        bcs_front_sync,bcs_front_shift]
      rfl
    | succ k =>
      simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte]
      rw [ih (by omega) (by omega),bcs_front_shift]
      rfl

/-- Parent-mask conditions produce all actual child graphs at once. -/
theorem biplexCore_sync_children (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    ∃ children : ℕ → Netlist FSN,
      ∀ j<p.FFTSize, fftStageN (biplexCoreStageParams p (j+1))=.ok (children (j+1)) := by
  have hs : ∀ k, ∃ nl : Netlist FSN,
      (1≤k ∧ k≤p.FFTSize) → fftStageN (biplexCoreStageParams p k)=.ok nl := by
    intro k
    by_cases hk : 1≤k ∧ k≤p.FFTSize
    · obtain ⟨nl,hg⟩ := biplexCore_sync_child_success p d q o hq ho k hk.1 hk.2
      exact ⟨nl,fun _ => hg⟩
    · exact ⟨fsdRaw (fftStageNSyncDistResolved (biplexCoreStageParams p k)),fun h => False.elim (hk h)⟩
  choose children hc using hs
  exact ⟨children,fun j hj => hc (j+1) ⟨by omega,by omega⟩⟩

end Casper.Blocks
