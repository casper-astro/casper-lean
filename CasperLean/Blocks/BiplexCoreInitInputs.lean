/- All-cycle typed inputs for the actual initialized source-stage cascade. -/
import CasperLean.Blocks.BiplexCoreInitStreams
import CasperLean.Blocks.FftStageNSyncInitSyncPresence

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Extract actual present words and Boolean sync from child output streams;
missing samples remain meaningful in the underlying parent runner. -/
def bciWord (outs : Array BcsStream) (port t : ℕ) : ℕ :=
  (((outs[port]?.bind (·[t]?)).getD none).map TV.bits).getD 0

def bciSync (outs : Array BcsStream) (t : ℕ) : Bool :=
  decide (bciWord outs 3 t≠0)

structure BiplexCoreInitSignals where
  a : ℕ → ℕ
  b : ℕ → ℕ
  sync : ℕ → Bool

/-- The actual parent child outputs, not an idealized numerical recurrence. -/
def bciSignals (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → BiplexCoreInitSignals
  | 0 => ⟨x,y,rst⟩
  | k+1 =>
    let outs := bciStageOutputs p words inits ins T (k+1)
    ⟨bciWord outs 0,bciWord outs 1,bciSync outs⟩

theorem bciWord_sample (outs : Array BcsStream) (q t : ℕ) (ty : Ty) (v : ℕ)
    (h : ((outs[q]?.bind (·[t]?)).getD none)=some ⟨ty,v⟩) : bciWord outs q t=v := by
  simp [bciWord,h]

theorem bciSync_sample (outs : Array BcsStream) (t : ℕ) (v : Bool)
    (h : ((outs[3]?.bind (·[t]?)).getD none)=some (syncTV v)) : bciSync outs t=v := by
  have hw := bciWord_sample outs 3 t {w:=1,bool:=true} (if v then 1 else 0) h
  cases v <;> simp [bciSync,hw]

/-- Each actual stage output supplies fitted packed data and the corresponding
extracted word, including the arbitrary initialized startup. -/
theorem bciStage_data (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T t port : ℕ) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (tyShift : Ty)
    (hsw : p.bitgrowth=false → p.hardcodeShifts=false → p.FFTStage ≤ tyShift.w)
    (hshift : p.bitgrowth=false → p.hardcodeShifts=false → ∀ s≤T,
      (ins[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩)
    (hv : p.bitgrowth=false → p.hardcodeShifts=false →
      (butterflyDynamicReplicate (fftStageNButterfly p)).TreeValid)
    (ht : t≤T) (hp : port<2) :
    let outs := Netlist.sem 64 (fsnInitStage p word init) ins T
    ((outs[port]?.bind (·[t]?)).getD none=some ⟨{w:=fsnOutputWidth p},bciWord outs port t⟩) ∧
      bciWord outs port t<2^(fsnOutputWidth p) := by
  obtain ⟨v,hfit,hs⟩ := fsnInit_sem_data_present p word d init q o hq ho 64 T t port
    ins x y shift rst H tyShift hsw hshift hv ht hp
  have he := bciWord_sample _ port t {w:=fsnOutputWidth p} v hs
  dsimp only
  rw [he]
  exact ⟨hs,hfit⟩

/-- The physical sync sample is always present with its genuine Boolean tag;
its possibly data-dependent early value is extracted exactly. -/
theorem bciStage_sync (p : FftStageNP) (word : ℕ) (d : FftStageNSyncInitDomain p word)
    (init : ℕ → Ty → List ℕ) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T t : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncPrefix p ins T x y rst) (ht : t≤T) :
    let outs := Netlist.sem 64 (fsnInitStage p word init) ins T
    (outs[3]?.bind (·[t]?)).getD none=some (syncTV (bciSync outs t)) := by
  obtain ⟨v,hs⟩ := fsnInit_sem_sync_present p word d init q o hq ho 64 T t ins x y rst H ht
  dsimp only
  rw [bciSync_sample _ t v hs]
  exact hs

/-- The parent's shared shift wire reaches each real stage unchanged. -/
theorem bciInputs_shift (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (ins : Array BcsStream) (T k t : ℕ) (ht : t≤T) :
    ((bciInputs p words inits ins T k)[4]?.bind (·[t]?)).getD none=
      (ins[1]?.bind (·[t]?)).getD none := by
  cases k
  · simpa [bciInputs,biplexCoreSyncInitialInputs] using fsdInput_sample ins T 1 t ht
  · rw [bciInputs,fsnCascade_shift,fsdInput_sample ins T 1 t ht]

/-- No intermediate startup, memory-value, or fit premise is assumed: actual
physical data/sync outputs close the next stage's finite prefix themselves. -/
theorem bciInputs_prefix (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array BcsStream) (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst)
    (G : BiplexCoreSyncShiftDomain p tyShift) (k : ℕ) (hk : k≤p.FFTSize) :
    FftStageNSyncPrefix (biplexCoreStageParams p (k+1)) (bciInputs p words inits ins T k) T
      (bciSignals p words inits ins T x y rst k).a (bciSignals p words inits ins T x y rst k).b
      (bciSignals p words inits ins T x y rst k).sync := by
  induction k with
  | zero =>
    simpa [bciInputs,bciSignals,biplexCoreSyncInputs] using biplexCore_sync_initial_prefix p ins T tyShift x y shift rst H
  | succ k ih =>
    have HI := ih (by omega)
    let sp := biplexCoreStageParams p (k+1)
    let out := Netlist.sem 64 (fsnInitStage sp (words (k+1)) (inits (k+1)))
      (bciInputs p words inits ins T k) T
    have hd := d.stage (k+1) (by omega) hk
    have hshift' : sp.bitgrowth=false → sp.hardcodeShifts=false → ∀ s≤T,
        ((bciInputs p words inits ins T k)[4]?.bind (·[s]?)).getD none=some ⟨tyShift,shift s⟩ := by
      intro hg hh s hs
      rw [bciInputs_shift p words inits ins T k s hs]
      exact H.shiftPresent (k+1) (by omega) hk hg hh s hs
    have hwidth := biplexCore_sync_output_width p (k+1) (by omega)
    have hdval : ∀ port<2, ∀ s≤T,
        ((out[port]?.bind (·[s]?)).getD none=some ⟨{w:=fsnOutputWidth sp},bciWord out port s⟩) ∧
          bciWord out port s<2^(fsnOutputWidth sp) := by
      intro port hp s hs
      exact bciStage_data sp (words (k+1)) hd (inits (k+1)) q o hq ho _ T s port
        (bciSignals p words inits ins T x y rst k).a (bciSignals p words inits ins T x y rst k).b shift
        (bciSignals p words inits ins T x y rst k).sync HI tyShift
        (G.width (k+1) (by omega) hk) hshift' (G.tree (k+1) (by omega) hk) hs hp
    have hsval : ∀ s≤T, (out[3]?.bind (·[s]?)).getD none=some (syncTV (bciSync out s)) := by
      intro s hs
      exact bciStage_sync sp (words (k+1)) hd (inits (k+1)) q o hq ho _ T s
        (bciSignals p words inits ins T x y rst k).a (bciSignals p words inits ins T x y rst k).b
        (bciSignals p words inits ins T x y rst k).sync HI hs
    constructor
    · intro s hs
      have h := (hdval 0 (by omega) s hs).1
      simpa [bciInputs,bciSignals,bciStageOutputs,fsnCascade_sample,out,sp,hwidth] using h
    · intro s hs
      have h := (hdval 1 (by omega) s hs).1
      simpa [bciInputs,bciSignals,bciStageOutputs,fsnCascade_sample,out,sp,hwidth] using h
    · intro s hs
      have h := hsval s hs
      simpa [bciInputs,bciSignals,bciStageOutputs,fsnCascade_sample,out,sp] using h
    · intro _ s hs
      have h := (hdval 0 (by omega) s hs).2
      simpa [bciSignals,bciStageOutputs,out,sp,hwidth] using h

end Casper.Blocks
