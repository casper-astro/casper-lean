/- Actual initialized core converges after a late isolated physical marker. -/
import CasperLean.Blocks.BiplexCoreInitInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- All actual source-selected initialized stages have completed their own
finite memory warmup before the chosen incoming marker. -/
structure BiplexCoreInitWarm (p : BiplexCoreP) (t0 : ℕ) : Prop where
  cutoff : ∀ k, 1≤k → k≤p.FFTSize → fsnInitCutoff (biplexCoreStageParams p k)≤t0

/-- A later real marker aligns the entire actual initialized child cascade
with the original bit-accurate trace. Arbitrary data-derived/spurious sync
pulses before the marker are retained; no intermediate equality is assumed. -/
theorem bciSignals_reference_after (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) (t0 : ℕ) (W : BiplexCoreInitWarm p t0)
    (hr : ∀ t, t0 ≤ t → t≤T → rst t=syncImpulse t0 t) (k : ℕ) (hk : k≤p.FFTSize) :
    let actual := bciSignals p words inits ins T x y rst k
    let ref := biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k
    (∀ t, t0+biplexCoreSyncLatency p k+1 ≤ t → t≤T → actual.a t=ref.a t ∧ actual.b t=ref.b t) ∧
    (∀ t, t0+biplexCoreSyncLatency p k ≤ t → t≤T →
      actual.sync t=syncImpulse (t0+biplexCoreSyncLatency p k) t) := by
  induction k with
  | zero =>
    constructor
    · intro t h _; exact ⟨rfl,rfl⟩
    · intro t h ht; simpa [bciSignals,biplexCoreSyncLatency] using hr t (by simpa [biplexCoreSyncLatency] using h) ht
  | succ k ih =>
    have hi := ih (by omega)
    let sp := biplexCoreStageParams p (k+1)
    let actual := bciSignals p words inits ins T x y rst k
    let ref := biplexCoreSyncTrace p q o x y shift (syncImpulse t0) k
    let marker := t0+biplexCoreSyncLatency p k
    let ins' := bciInputs p words inits ins T k
    have hn : 1≤k+1 := by omega
    have hd := d.stage (k+1) hn hk
    have H' : FftStageNSyncPrefix sp ins' T actual.a actual.b actual.sync :=
      bciInputs_prefix p words inits d q o hq ho ins T tyShift x y shift rst H G k (by omega)
    have hs : sp.bitgrowth=false → sp.hardcodeShifts=false → ∀ u≤T,
        (ins'[4]?.bind (·[u]?)).getD none=some ⟨tyShift,shift u⟩ := by
      intro hg hh u hu
      rw [bciInputs_shift p words inits ins T k u hu]
      exact H.shiftPresent (k+1) hn hk hg hh u hu
    have hmark : t0+biplexCoreSyncLatency p (k+1)=marker+fsnStageLatency sp := by
      simp [marker,sp,biplexCoreSyncLatency,Nat.add_assoc]
    have hreset : ∀ u, marker ≤ u → u≤T → actual.sync u=syncImpulse marker u := hi.2
    have ha : ∀ u, marker+1 ≤ u → u≤T → actual.a u=ref.a u := by
      intro u hu hut; exact (hi.1 u hu hut).1
    have hb : ∀ u, marker+1 ≤ u → u≤T → actual.b u=ref.b u := by
      intro u hu hut; exact (hi.1 u hu hut).2
    have href : ref.sync=syncImpulse marker := by
      exact biplexCore_sync_trace_impulse p q o x y shift t0 k
    constructor
    · intro t hm ht
      have hm' : marker+fsnStageLatency sp+1≤t := by rw [←hmark]; exact hm
      have hcut : fsnInitCutoff sp≤t := by
        have hw := W.cutoff (k+1) hn hk
        dsimp [sp,marker] at *
        omega
      have hdval : ∀ port<2,
          ((bciStageOutputs p words inits ins T (k+1))[port]?.bind (·[t]?)).getD none=
            some ⟨{w:=fsnOutputWidth sp},(fsnOutput sp q o ref.a ref.b shift (syncImpulse marker) t port).bits⟩ := by
        intro port hp
        have hv := fsnInit_sem_data_history sp (words (k+1)) hd (inits (k+1)) q o hq ho
          64 T t port ins' actual.a actual.b ref.a ref.b shift actual.sync H' tyShift
          (G.width (k+1) hn hk) hs (G.tree (k+1) hn hk)
          (marker+1) marker marker ha hb hreset (by omega) (by omega) ht hp hcut hm'
        rw [fsnOutput_eq] at hv
        simpa [bciStageOutputs,ins',sp] using hv
      constructor
      · change bciWord (bciStageOutputs p words inits ins T (k+1)) 0 t =
          (fsnOutput sp q o ref.a ref.b shift ref.sync t 0).bits
        rw [href]
        exact bciWord_sample _ 0 t {w:=fsnOutputWidth sp} _ (hdval 0 (by omega))
      · change bciWord (bciStageOutputs p words inits ins T (k+1)) 1 t =
          (fsnOutput sp q o ref.a ref.b shift ref.sync t 1).bits
        rw [href]
        exact bciWord_sample _ 1 t {w:=fsnOutputWidth sp} _ (hdval 1 (by omega))
    · intro t hm ht
      have hm' : marker+fsnStageLatency sp≤t := by rw [←hmark]; exact hm
      have hcut : fsnInitCutoff sp≤t := by
        have hw := W.cutoff (k+1) hn hk
        dsimp [sp,marker] at *
        omega
      have hv := fsnInit_sem_sync_history sp (words (k+1)) hd (inits (k+1)) q o hq ho
        64 T t ins' actual.a actual.b actual.sync H' marker marker hreset (by omega) ht hcut hm'
      have hv' : ((bciStageOutputs p words inits ins T (k+1))[3]?.bind (·[t]?)).getD none=
          some (syncTV (syncImpulse (marker+fsnStageLatency sp) t)) := by
        simpa [bciStageOutputs,ins',sp] using hv
      change bciSync (bciStageOutputs p words inits ins T (k+1)) t = _
      rw [hmark]
      exact bciSync_sample _ t _ hv'

end Casper.Blocks
