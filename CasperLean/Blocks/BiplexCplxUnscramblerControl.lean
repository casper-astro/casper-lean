/- Actual counter, threshold and Boolean-to-selector path in the complex unscrambler.
The counter is sampled before its current reset/enable transition. -/
import CasperLean.Blocks.BiplexCplxUnscramblerChildren
import CasperLean.Blocks.FftStageNSyncDistFramePhase
import CasperLean.Blocks.BiplexBarrelRunOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact counter recurrence, including asynchronous enable and reset priority. -/
def bcuPhase (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool) : ℕ → ℕ :=
  twiddleStageTwoPhase p.FFTSize p.async rst en

/-- The source comparator tests threshold <= counter, then converts to unsigned bit. -/
def bcuSelect (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  if 2^(p.FFTSize-1) ≤ bcuPhase p rst en t then 1 else 0

@[simp] theorem bcurAt_sample (outs : BcuOutputs) (T q t : ℕ) :
    (bcurAt outs T q)[t]?.getD none=(outs[q]?.bind (·[t]?)).getD none :=
  run_sample_default outs q T t

@[simp] theorem bcurInput_sample (ins : Array BcuStream) (T k t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurInput ins T k) T 0)[t]?.getD none=(ins[k]?.bind (·[t]?)).getD none := by
  simp [bcurInput,runBlockStreams,show t < T+1 by omega]

private theorem counter_trace (w : ℕ) (async : Bool) (tyR tyE : Ty) (rst en : ℕ → Bool)
    (xs : ℕ → List (Option TV)) (t : ℕ)
    (hx : ∀ s < t, xs s=[some ⟨tyR,if rst s then 1 else 0⟩] ++
      if async then [some ⟨tyE,if en s then 1 else 0⟩] else []) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true,en:=async} xs t=
      some ⟨{w:=w},twiddleStageTwoPhase w async rst en t⟩ := by
  induction t with
  | zero => simp [twiddleStageTwoCounterTrace,Prim.initState,twiddleStageTwoPhase]
  | succ t ih =>
    have hp := ih (fun s hs => hx s (by omega))
    rw [twiddleStageTwoCounterTrace,hp,hx t (by omega)]
    cases async <;> cases hr : rst t <;> cases he : en t <;>
      simp [Prim.stepState,twiddleStageTwoPhase,hr,he]

/-- The actual primitive observes Boolean raw bits independently of the input tags. -/
theorem bcuCounter_run_value (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (r e : BcuStream) (tyR tyE : Ty) (rst en : ℕ → Bool)
    (hr : ∀ s ≤ T, r[s]?.getD none=some ⟨tyR,if rst s then 1 else 0⟩)
    (he : p.async=true → ∀ s ≤ T, e[s]?.getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((runBlockStreams ins T (bcuCounter p) ([r] ++ if p.async then [e] else []))[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.FFTSize},bcuPhase p rst en t⟩ := by
  rw [bcuCounter,twiddleStageTwoCounter_sample _ ins T t ht]
  apply counter_trace _ _ tyR tyE rst en
  intro s hs
  cases ha : p.async
  · simp [hr s (by omega)]
  · simp [hr s (by omega),he ha s (by omega)]

/-- The first phase counter reads the physical sync and optional enable inputs. -/
theorem bcurCounter0_value (p : BiplexCplxUnscramblerP) (ins : Array BcuStream)
    (T : ℕ) (tyR tyE : Ty) (rst en : ℕ → Bool)
    (hr : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨tyR,if rst s then 1 else 0⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurCounter0 p ins T) T 0)[t]?.getD none=some ⟨{w:=p.FFTSize},bcuPhase p rst en t⟩ := by
  rw [bcurAt_sample]
  apply bcuCounter_run_value p ins T _ _ tyR tyE rst en
  · intro s hs
    rw [bcurInput_sample ins T 2 s hs]
    exact hr s hs
  · intro ha s hs
    rw [bcurInput_sample ins T 3 s hs]
    exact he ha s hs
  · exact ht

private theorem threshold_comb (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) :
    (bcuThreshold p).evalComb []=some ⟨{w:=p.FFTSize},2^(p.FFTSize-1)⟩ := by
  have hpow : (2:ℤ)^p.FFTSize=2^(p.FFTSize-1)*2 := by
    calc
      (2:ℤ)^p.FFTSize=2^(p.FFTSize-1+1) := by congr 1; omega
      _=2^(p.FFTSize-1)*2 := pow_succ _ _
  have hp : (0:ℤ) < 2^(p.FFTSize-1) := by positivity
  simp [bcuThreshold,Prim.evalComb,fit,lo,hi,toBits,
    min_eq_right (by omega : (2:ℤ)^(p.FFTSize-1) ≤ 2^p.FFTSize-1),
    Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ 2^(p.FFTSize-1)) (by omega : (2:ℤ)^(p.FFTSize-1) < 2^p.FFTSize)]
  norm_cast

theorem bcurConstant_value (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ins : Array BcuStream) (T t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurConstant p ins T) T 0)[t]?.getD none=some ⟨{w:=p.FFTSize},2^(p.FFTSize-1)⟩ := by
  simpa [bcurConstant,bcurAt,runBlockStreams,bcuThreshold,Prim.stateful,Prim.latency,
    show t < T+1 by omega] using threshold_comb p hn

private theorem rel_comb (w a b : ℕ) :
    (Prim.relational "a<=b" 0).evalComb [⟨{w:=w},a⟩,⟨{w:=w},b⟩]=
      some (syncTV (decide (a ≤ b))) := by
  simp [Prim.evalComb,TV.val,ofBits,syncTV]

/-- The comparison uses the real threshold on port one and counter on port two. -/
theorem bcurRel_value (ins : Array BcuStream) (T : ℕ) (a b : BcuOutputs) (w : ℕ)
    (x y : ℕ → ℕ)
    (hx : ∀ s ≤ T, (bcurAt a T 0)[s]?.getD none=some ⟨{w:=w},x s⟩)
    (hy : ∀ s ≤ T, (bcurAt b T 0)[s]?.getD none=some ⟨{w:=w},y s⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurRel ins T a b) T 0)[t]?.getD none=some (syncTV (decide (x t ≤ y t))) := by
  rw [bcurAt_sample]
  unfold bcurRel
  have h := run_binary_delayed ins T (.relational "a<=b" 0) (bcurAt a T 0) (bcurAt b T 0)
    rfl rfl (by intro n hn; cases hn) (fun s => ⟨{w:=w},x s⟩) (fun s => ⟨{w:=w},y s⟩)
    {w:=1,bool:=true} (fun s => if x s ≤ y s then 1 else 0) hx hy
    (fun s _ => by simpa [syncTV] using rel_comb w (x s) (y s)) t ht
  simpa [Prim.latency,delayed,syncTV] using h

private theorem convert_comb (b : Bool) :
    bcuConvert.evalComb [syncTV b]=some ⟨{w:=1},if b then 1 else 0⟩ := by
  cases b <;> norm_num [bcuConvert,Prim.evalComb,syncTV,TV.val,ofBits,requant,fit,toBits]

/-- The actual converter changes the Boolean tag to the one-bit unsigned selector. -/
theorem bcurConv_value (ins : Array BcuStream) (T : ℕ) (a : BcuOutputs) (b : ℕ → Bool)
    (hb : ∀ s ≤ T, (bcurAt a T 0)[s]?.getD none=some (syncTV (b s)))
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurConv ins T a) T 0)[t]?.getD none=some ⟨{w:=1},if b t then 1 else 0⟩ := by
  rw [bcurAt_sample]
  unfold bcurConv
  have h := run_unary_delayed ins T bcuConvert (bcurAt a T 0)
    rfl rfl (by intro n hn; cases hn) (fun s => syncTV (b s)) {w:=1}
    (fun s => if b s then 1 else 0) hb (fun s _ => convert_comb (b s)) t ht
  simpa [bcuConvert,Prim.latency,delayed] using h

/-- Complete first-counter threshold/convert path, retaining optional async enable. -/
theorem bcurSelector0_value (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ins : Array BcuStream) (T : ℕ) (tyR tyE : Ty) (rst en : ℕ → Bool)
    (hr : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨tyR,if rst s then 1 else 0⟩)
    (he : p.async=true → ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some ⟨tyE,if en s then 1 else 0⟩)
    (t : ℕ) (ht : t ≤ T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T))) T 0)[t]?.getD none=
      some ⟨{w:=1},bcuSelect p rst en t⟩ := by
  have h := bcurConv_value ins T _ (fun s => decide (2^(p.FFTSize-1) ≤ bcuPhase p rst en s))
    (fun s hs => bcurRel_value ins T _ _ _ _ _
      (fun u hu => bcurConstant_value p hn ins T u hu)
      (fun u hu => bcurCounter0_value p ins T tyR tyE rst en hr he u hu) s hs) t ht
  simpa [bcuSelect] using h

end Casper.Blocks
