/- Typed primitive steps of the actual synchronous distributed FFT-stage commutator. -/
import CasperLean.Blocks.FftStageNSyncDistOutput
import CasperLean.Blocks.TwiddleStageTwoCounter
import CasperLean.Blocks.CosinRunDirectValues
import CasperLean.Blocks.BusDelayRunProofs
import CasperLean.Blocks.SyncDelayProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdPackedWidth (p : FftStageNP) : ℕ := 2*p.nInputs*p.inputBitWidth

def fsdReset (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool := delayed (fftStageNFanLatency p) false rst

def fsdPhase (p : FftStageNP) (rst : ℕ → Bool) : ℕ → ℕ :=
  twiddleStageTwoPhase (fftStageNDistance p+1) false (fsdReset p rst) (fun _ => false)

def fsdSelect (p : FftStageNP) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  fsdPhase p rst t / 2^(fftStageNDistance p) % 2

@[simp] theorem fsdInput_sample (ins : Array FSDStream) (T k t : ℕ) (ht : t ≤ T) :
    (fsdInput ins T k)[t]?.getD none=(ins[k]?.bind (·[t]?)).getD none := by
  simp [fsdInput,show t<T+1 by omega]

@[simp] theorem fsdAt_sample (outs : FSDOutputs) (T q t : ℕ) :
    (fsdAt outs T q)[t]?.getD none=(outs[q]?.bind (·[t]?)).getD none :=
  run_sample_default outs q T t

/-- Counter reset is tested through raw bits, independently of the control tag.
This preserves actual state-fold semantics instead of identifying Boolean and unsigned TVs. -/
theorem fsdCounter_trace_value (w : ℕ) (ty : Ty) (rst : ℕ → Bool)
    (xs : ℕ → List (Option TV)) (t : ℕ)
    (hx : ∀ s<t, xs s=[some ⟨ty,if rst s then 1 else 0⟩]) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true,en:=false} xs t=
      some ⟨{w:=w},twiddleStageTwoPhase w false rst (fun _ => false) t⟩ := by
  induction t with
  | zero => simp [twiddleStageTwoCounterTrace,Prim.initState,twiddleStageTwoPhase]
  | succ t ih =>
    have hprev := ih (fun s hs => hx s (by omega))
    rw [twiddleStageTwoCounterTrace,hprev,hx t (by omega)]
    cases hr : rst t <;> simp [Prim.stepState,twiddleStageTwoPhase,hr]

theorem fsdDin0_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t ≤ T) :
    ((fsdDin0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (fftStageNFanLatency c.p) 0 x t⟩ := by
  exact cosinRunDelay_value ins T _ true _ ty x
    (fun s hs => by simpa only [fsdInput_sample _ _ _ _ hs] using hx s hs) t ht

theorem fsdDin2_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t ≤ T) :
    ((fsdDin2 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (fftStageNFanLatency c.p) 0 x t⟩ := by
  exact cosinRunDelay_value ins T _ true _ ty x
    (fun s hs => by simpa only [fsdInput_sample _ _ _ _ hs] using hx s hs) t ht

/-- Sync's register keeps its actual Boolean type and ordinary zero fill. -/
theorem fsdDsync0_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t ≤ T) :
    ((fsdDsync0 c ins T)[0]?.bind (·[t]?)).getD none=some (syncTV (fsdReset c.p rst t)) := by
  have h := cosinRunDelay_value ins T (fftStageNFanLatency c.p) true (fsdInput ins T 3)
    {w:=1,bool:=true} (fun s => if rst s then 1 else 0)
    (fun s hs => by simpa only [fsdInput_sample _ _ _ _ hs,syncTV] using hx s hs) t ht
  change ((fsdDsync0 c ins T)[0]?.bind (·[t]?)).getD none=_ at h
  by_cases hl : fftStageNFanLatency c.p ≤ t <;> simpa [syncTV,fsdReset,delayed,hl] using h

/-- Actual pre-update resettable counter, after the source fanout delay. -/
theorem fsdCounter_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t ≤ T) :
    ((fsdCounter c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fftStageNDistance c.p+1},fsdPhase c.p rst t⟩ := by
  unfold fsdCounter fsdStep
  rw [show fsdPrim c .counter=.counter {w:=fftStageNDistance c.p+1,rst:=true,en:=false} from rfl,
    twiddleStageTwoCounter_sample _ _ _ _ ht]
  apply fsdCounter_trace_value _ {w:=1,bool:=true} (fsdReset c.p rst)
  intro s hs
  simp only [List.map_cons,List.map_nil,fsdAt_sample]
  rw [fsdDsync0_value c ins T rst hx s (by omega)]
  rfl

/-- The selector is the actual counter MSB, including reset/startup behavior. -/
theorem fsdSlice1_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t ≤ T) :
    ((fsdSlice1 c ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1},fsdSelect c.p rst t⟩ := by
  have h := fsdCounter_value c ins T rst hx t ht
  unfold fsdSlice1 fsdStep
  simp [fsdPrim,runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
    fsdAt_sample,h,Prim.evalComb,Prim.sliceTy,fsdSelect]

theorem fsdSelect_lt (p : FftStageNP) (rst : ℕ → Bool) (t : ℕ) : fsdSelect p rst t<2 :=
  Nat.mod_lt _ (by omega)

/-- Equal packed tags take the original mux's exact-type path. Requiring this
explicitly avoids silently discarding its full-precision promotion of mixed tags. -/
theorem fsdMux_sameTy (L : ℕ) (ty : Ty) (sel x y : ℕ) (hs : sel<2) :
    Prim.evalComb (.mux 2 L) [⟨{w:=1},sel⟩,⟨ty,x⟩,⟨ty,y⟩]=
      some ⟨ty,if sel=0 then x else y⟩ := by
  interval_cases sel <;> simp [Prim.evalComb]

end Casper.Blocks
