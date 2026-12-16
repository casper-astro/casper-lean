/- Independent arithmetic contract for every optional programmable-sync history. -/
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.SyncDelayProgRunCorrectness

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The exact metadata required by the source Boolean OR input. -/
def sdpSpecSyncTy : Ty := {w := 1, bool := true}

/-- Integer decoding followed by unsigned counter-width reduction. -/
def sdpSpecLoad (w : ℕ) (v : TV) : ℕ := (v.val % (2^w : ℤ)).toNat

/-- Independent next-count arithmetic. All inputs must be present. Full sync
metadata is checked even while idle; a fractional program is rejected only
when its sync bit is asserted. Missing state is absorbing. -/
def sdpSpecStep (w : ℕ) (q : Option ℕ) (x d : Option TV) : Option ℕ :=
  match q, x, d with
  | some c, some b, some v =>
      if b.ty = sdpSpecSyncTy then
        if b.bits % 2 = 1 then
          if v.ty.bp = 0 then some (sdpSpecLoad w v) else none
        else some (c-1)
      else none
  | _, _, _ => none

/-- The exact per-clock condition that preserves a present counter state. -/
def sdpSpecInputValid (x d : Option TV) : Prop :=
  match x, d with
  | some b, some v => b.ty = sdpSpecSyncTy ∧ (b.bits % 2 = 1 → v.ty.bp = 0)
  | _, _ => False

/-- Count before the current input is sampled. -/
def sdpSpecCount (w : ℕ) (x d : ℕ → Option TV) : ℕ → Option ℕ
  | 0 => some 0
  | t+1 => sdpSpecStep w (sdpSpecCount w x d t) (x t) (d t)

/-- The source constant one saturates to zero at the modeled width zero. -/
def sdpSpecOne (w : ℕ) : ℕ := if w = 0 then 0 else 1

/-- One Boolean output, using the pre-update count and the saved constant. -/
def sdpSpecOutput (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) : Option TV :=
  (sdpSpecCount w x d t).map fun c => syncTV (decide (c = sdpSpecOne w))

/-- Missing ports and missing stream entries both denote absent inputs. -/
def sdpSpecInput (ins : Array SDRStream) (k t : ℕ) : Option TV :=
  (ins[k]?.bind (·[t]?)).getD none

/-- Independent finite-prefix specification, inclusive of the final clock. -/
def sdpSpecStream (w : ℕ) (ins : Array SDRStream) (T : ℕ) : SDRStream :=
  (List.range (T+1)).toArray.map fun t =>
    sdpSpecOutput w (sdpSpecInput ins 0) (sdpSpecInput ins 1) t

theorem sdpSpecStream_size (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (sdpSpecStream w ins T).size = T+1 := by simp [sdpSpecStream]

/-- Presence carries canonical Boolean metadata and a canonical bit value. -/
theorem sdpSpecOutput_isBoolean (w : ℕ) (x d : ℕ → Option TV) (t : ℕ)
    (v : TV) (h : sdpSpecOutput w x d t = some v) :
    ∃ b : Bool, v = syncTV b := by
  cases hc : sdpSpecCount w x d t with
  | none => simp [sdpSpecOutput,hc] at h
  | some c =>
    simp only [sdpSpecOutput,hc,Option.map_some,Option.some.injEq] at h
    exact ⟨decide (c = sdpSpecOne w),h.symm⟩

theorem sdpSpecLoad_eq (w : ℕ) (v : TV) :
    sdpSpecLoad w v = syncProgLoad w v := rfl

theorem sdpSpecLoad_lt (w : ℕ) (v : TV) : sdpSpecLoad w v < 2^w :=
  toBits_lt w v.val

theorem sdpSpecStep_isSome (w : ℕ) (q : Option ℕ) (x d : Option TV) :
    (sdpSpecStep w q x d).isSome = true ↔
      q.isSome = true ∧ sdpSpecInputValid x d := by
  cases q with
  | none => simp [sdpSpecStep]
  | some c =>
    cases x with
    | none => simp [sdpSpecStep,sdpSpecInputValid]
    | some b =>
      cases d with
      | none => simp [sdpSpecStep,sdpSpecInputValid]
      | some v =>
        by_cases ht : b.ty = sdpSpecSyncTy <;>
          by_cases hb : b.bits % 2 = 1 <;>
          by_cases hp : v.ty.bp = 0 <;>
          simp [sdpSpecStep,sdpSpecInputValid,ht,hb,hp]

/-- A sample is present exactly when every strictly earlier input is valid. -/
theorem sdpSpecCount_isSome (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) :
    (sdpSpecCount w x d t).isSome = true ↔
      ∀ u < t, sdpSpecInputValid (x u) (d u) := by
  induction t with
  | zero => simp [sdpSpecCount]
  | succ t ih =>
    rw [sdpSpecCount,sdpSpecStep_isSome,ih]
    constructor
    · rintro ⟨hprev,hnow⟩ u hu
      by_cases he : u = t
      · simpa [he] using hnow
      · exact hprev u (by omega)
    · intro h
      exact ⟨fun u hu => h u (by omega),h t (by omega)⟩

theorem sdpSpecOutput_isSome (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) :
    (sdpSpecOutput w x d t).isSome = true ↔
      ∀ u < t, sdpSpecInputValid (x u) (d u) := by
  simpa [sdpSpecOutput] using sdpSpecCount_isSome w x d t

theorem sdpSpecCount_lt (w : ℕ) (x d : ℕ → Option TV) (t c : ℕ)
    (h : sdpSpecCount w x d t = some c) : c < 2^w := by
  induction t generalizing c with
  | zero =>
    simp only [sdpSpecCount,Option.some.injEq] at h
    subst c
    positivity
  | succ t ih =>
    cases hq : sdpSpecCount w x d t with
    | none => simp [sdpSpecCount,hq,sdpSpecStep] at h
    | some q =>
      have hbound := ih q hq
      cases hx : x t with
      | none => simp [sdpSpecCount,hq,hx,sdpSpecStep] at h
      | some b =>
        cases hd : d t with
        | none => simp [sdpSpecCount,hq,hx,hd,sdpSpecStep] at h
        | some v =>
          simp only [sdpSpecCount,hq,hx,hd,sdpSpecStep] at h
          by_cases hty : b.ty = sdpSpecSyncTy
          · by_cases hb : b.bits % 2 = 1
            · by_cases hbp : v.ty.bp = 0
              · simp only [hty, hb, hbp, ↓reduceIte, Option.some.injEq] at h
                subst h; exact sdpSpecLoad_lt w v
              · simp [hty, hb, hbp] at h
            · simp only [hty, hb, ↓reduceIte, Option.some.injEq] at h
              subst h; omega
          · simp [hty] at h

/-- Once any input poisons the state, later reloads cannot restore it. -/
theorem sdpSpecCount_poison (w : ℕ) (x d : ℕ → Option TV) (t : ℕ)
    (h : sdpSpecCount w x d t = none) (k : ℕ) :
    sdpSpecCount w x d (t+k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih => simp [sdpSpecCount,ih,sdpSpecStep]

theorem sdpSpecCount_prefix (w t : ℕ) (x₁ d₁ x₂ d₂ : ℕ → Option TV)
    (hx : ∀ u < t, x₁ u = x₂ u) (hd : ∀ u < t, d₁ u = d₂ u) :
    sdpSpecCount w x₁ d₁ t = sdpSpecCount w x₂ d₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sdpSpecCount,sdpSpecCount,
      ih (fun u hu => hx u (by omega)) (fun u hu => hd u (by omega)),
      hx t (by omega),hd t (by omega)]

theorem sdpSpecOutput_prefix (w t : ℕ) (x₁ d₁ x₂ d₂ : ℕ → Option TV)
    (hx : ∀ u < t, x₁ u = x₂ u) (hd : ∀ u < t, d₁ u = d₂ u) :
    sdpSpecOutput w x₁ d₁ t = sdpSpecOutput w x₂ d₂ t := by
  rw [sdpSpecOutput,sdpSpecOutput,sdpSpecCount_prefix w t x₁ d₁ x₂ d₂ hx hd]

theorem sdpSpecOutput_startup (w : ℕ) (x d : ℕ → Option TV) :
    sdpSpecOutput w x d 0 = some (syncTV (decide (w = 0))) := by
  by_cases hw : w = 0 <;> simp [sdpSpecOutput,sdpSpecCount,sdpSpecOne,hw]

theorem sdpSpecOutput_width_zero (x d : ℕ → Option TV) (t : ℕ) :
    sdpSpecOutput 0 x d t = (sdpSpecCount 0 x d t).map (fun _ => syncTV true) := by
  cases hc : sdpSpecCount 0 x d t with
  | none => simp [sdpSpecOutput,hc]
  | some c =>
    have hlt := sdpSpecCount_lt 0 x d t c hc
    have he : c = 0 := by simpa using hlt
    simp [sdpSpecOutput,hc,he,sdpSpecOne]

/-- The optional contract specializes to the usual programmed countdown without
excluding width zero or requiring the current clock's inputs. -/
theorem sdpSpecCount_present (w t : ℕ) (x d : ℕ → Option TV)
    (s : ℕ → Bool) (v : ℕ → TV)
    (hx : ∀ u < t, x u = some (syncTV (s u)))
    (hd : ∀ u < t, d u = some (v u))
    (hbp : ∀ u < t, (v u).ty.bp = 0) :
    sdpSpecCount w x d t = some (syncProgCount w s v t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sdpSpecCount,ih (fun u hu => hx u (by omega))
      (fun u hu => hd u (by omega)) (fun u hu => hbp u (by omega)),
      hx t (by omega),hd t (by omega)]
    cases hs : s t
    · rw [syncProgCount_decrement w s v t hs]
      simp [sdpSpecStep,syncTV,sdpSpecSyncTy]
    · rw [syncProgCount_load w s v t hs]
      simp [sdpSpecStep,syncTV,sdpSpecSyncTy,hbp t (by omega),sdpSpecLoad_eq]

private theorem sdpComplete_logical (b : TV) (c : ℕ) :
    (Prim.logical .or 2 0).evalComb [b,syncTV (decide (c ≠ 0))] =
      if b.ty = sdpSpecSyncTy then
        some (syncTV (decide (b.bits % 2 = 1) || decide (c ≠ 0))) else none := by
  rcases b with ⟨ty,bits⟩
  by_cases ht : ty = sdpSpecSyncTy
  · subst ty
    by_cases hb : bits % 2 = 1 <;> by_cases hc : c = 0 <;>
      simp [Prim.evalComb,syncTV,sdpSpecSyncTy,List.range_succ,hb,hc,Bool.or]
  · simp [Prim.evalComb,syncTV,sdpSpecSyncTy] at ht ⊢
    simp [Ne.symm ht,ht]

private theorem sdpComplete_feedback (w c : ℕ) (b : TV) :
    sdpFeedbackLogical w (some b) (some ⟨{w := w},c⟩) =
      if b.ty = sdpSpecSyncTy then
        some (syncTV (decide (b.bits % 2 = 1) || decide (c ≠ 0))) else none := by
  simp [sdpFeedbackLogical,sdpRelation,sdpConst_zero,sdpRun_ne_zero]
  exact sdpComplete_logical b c

private theorem sdpComplete_decrement (w c : ℕ) (hc : c < 2^w) (hnz : c ≠ 0) :
    (c + 2^w - 1 % 2^w) % 2^w = c-1 := by
  have hp : 1 < 2^w := by omega
  have hcm : c-1 < 2^w := by omega
  rw [Nat.mod_eq_of_lt hp]
  have he : c + 2^w - 1 = (c-1) + 2^w := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hcm]

/-- One genuine primitive step is the independent arithmetic step, including
every absent-input, invalid-metadata, fractional-load and zero-width branch. -/
theorem sdpSpecStep_refines (w : ℕ) (q : Option ℕ) (x d : Option TV)
    (hbound : ∀ c, q = some c → c < 2^w) :
    (sdpCounterPrim w).stepState (q.map fun c => (⟨{w := w},c⟩ : TV))
      [x,d,sdpFeedbackLogical w x (q.map fun c => (⟨{w := w},c⟩ : TV))] =
      (sdpSpecStep w q x d).map (fun c => (⟨{w := w},c⟩ : TV)) := by
  cases q with
  | none => simp [sdpCounterPrim,Prim.stepState,sdpSpecStep]
  | some c =>
    have hc := hbound c rfl
    cases x with
    | none => simp [sdpCounterPrim,Prim.stepState,sdpSpecStep]
    | some b =>
      cases d with
      | none => simp [sdpCounterPrim,Prim.stepState,sdpSpecStep]
      | some v =>
        simp only [Option.map_some,sdpComplete_feedback]
        by_cases ht : b.ty = sdpSpecSyncTy <;>
          by_cases hb : b.bits % 2 = 1 <;>
          by_cases hz : c = 0 <;>
          by_cases hp : v.ty.bp = 0 <;>
          simp [sdpCounterPrim,Prim.stepState,sdpSpecStep,ht,hb,hz,hp,syncTV,
            sdpSpecLoad_eq,syncProgLoad,sdpComplete_decrement w c hc]

/-- The original feedback trace is proved to refine the independent count. -/
theorem sdpCountTrace_eq_spec (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) :
    sdpCountTrace w x d t =
      (sdpSpecCount w x d t).map (fun c => (⟨{w := w},c⟩ : TV)) := by
  induction t with
  | zero => simp [sdpCountTrace,sdpSpecCount,sdpCounterPrim,Prim.initState]
  | succ t ih =>
    rw [sdpCountTrace,ih,sdpSpecCount]
    exact sdpSpecStep_refines w _ _ _ (fun c hc => sdpSpecCount_lt w x d t c hc)

private theorem sdpComplete_one (w : ℕ) :
    sdpConst w 2 = some ⟨{w := w},sdpSpecOne w⟩ := by
  by_cases hw : w = 0
  · subst w
    simp [sdpConst,sdpPrims,Prim.evalComb,fit,lo,hi,toBits,sdpSpecOne]
  · simpa [sdpSpecOne,hw] using sdpConst_one w (by omega)

private theorem sdpComplete_compare (w k c : ℕ) :
    (Prim.relational "a=b" 0).evalComb [⟨{w := w},k⟩,⟨{w := w},c⟩] =
      some (syncTV (decide (c = k))) := by
  simp [Prim.evalComb,syncTV,TV.val,ofBits]
  simp [eq_comm]

theorem sdpRelTrace_eq_spec (w : ℕ) (x d : ℕ → Option TV) (t : ℕ) :
    sdpRelTrace w x d t = sdpSpecOutput w x d t := by
  rw [sdpRelTrace,sdpCountTrace_eq_spec,sdpComplete_one]
  cases hc : sdpSpecCount w x d t with
  | none => simp [sdpSpecOutput,hc,sdpRelation]
  | some c =>
    simpa [sdpSpecOutput,hc,sdpRelation] using sdpComplete_compare w (sdpSpecOne w) c

theorem sdpSpec_stage_prefix (w : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    sdpSpecOutput w (sdpStageSync ins T) (sdpStageDelay ins T) t =
      sdpSpecOutput w (sdpSpecInput ins 0) (sdpSpecInput ins 1) t := by
  apply sdpSpecOutput_prefix
  · intro u hu
    simp [sdpStageSync,sdpInput,sdpSpecInput,show u < T+1 by omega]
  · intro u hu
    simp [sdpStageDelay,sdpInput,sdpSpecInput,show u < T+1 by omega]

/-- Complete finite-prefix contract on the actual generated source drawing,
for every natural width and every optional, type-varying input array. -/
theorem syncDelayProgDrawing_run_complete (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (syncDelayProgDrawing w).run ins T = #[sdpSpecStream w ins T] := by
  rw [syncDelayProgDrawing_run]
  apply congrArg (fun a : SDRStream => #[a])
  apply Array.ext
  · simp [sdrComputed,sdrPast,sdpSpecStream]
  · intro t ht ht'
    have h : t < T+1 := by simpa [sdrComputed,sdrPast] using ht
    have hle : t ≤ T := by omega
    simpa [sdrComputed,sdrPast,sdpSpecStream,h,hle] using
      (sdpRelTrace_eq_spec w (sdpStageSync ins T) (sdpStageDelay ins T) t).trans
        (sdpSpec_stage_prefix w ins T t (by omega))

theorem syncDelayProg_sem_complete (w fuel : ℕ) (ins : Array SDRStream) (T : ℕ) :
    Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T = #[sdpSpecStream w ins T] := by
  rw [syncDelayProg_eq]
  exact syncDelayProgDrawing_run_complete w ins T

theorem syncDelayProg_sem_shape (w fuel : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T).size = 1 ∧
    ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.getD #[]).size = T+1 := by
  simp [syncDelayProg_sem_complete,sdpSpecStream_size]

theorem syncDelayProg_sem_sample_complete (w fuel T t : ℕ) (ins : Array SDRStream)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind (·[t]?)).getD none =
      sdpSpecOutput w (sdpSpecInput ins 0) (sdpSpecInput ins 1) t := by
  rw [syncDelayProg_sem_complete]
  simp [sdpSpecStream,show t < T+1 by omega]

/-- Finite-prefix consistency is strict-past causality, independent of fuel or
the requested horizon. Changes to current and future inputs cannot affect it. -/
theorem syncDelayProg_sem_prefix (w : ℕ) (ins₁ ins₂ : Array SDRStream)
    (fuel₁ fuel₂ T₁ T₂ t : ℕ) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂)
    (hx : ∀ u < t, sdpSpecInput ins₁ 0 u = sdpSpecInput ins₂ 0 u)
    (hd : ∀ u < t, sdpSpecInput ins₁ 1 u = sdpSpecInput ins₂ 1 u) :
    ((Netlist.sem fuel₁ (syncDelay "sync_delay_prog" w) ins₁ T₁)[0]?.bind (·[t]?)).getD none =
      ((Netlist.sem fuel₂ (syncDelay "sync_delay_prog" w) ins₂ T₂)[0]?.bind (·[t]?)).getD none := by
  rw [syncDelayProg_sem_sample_complete w fuel₁ T₁ t ins₁ ht₁,
    syncDelayProg_sem_sample_complete w fuel₂ T₂ t ins₂ ht₂]
  exact sdpSpecOutput_prefix w t _ _ _ _ hx hd

theorem syncDelayProg_sem_isBoolean (w fuel T t : ℕ) (ins : Array SDRStream)
    (ht : t ≤ T) (v : TV)
    (h : ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind
      (·[t]?)).getD none = some v) : ∃ b : Bool, v = syncTV b := by
  rw [syncDelayProg_sem_sample_complete w fuel T t ins ht] at h
  exact sdpSpecOutput_isBoolean w _ _ t v h

theorem syncDelayProg_sem_present_iff (w fuel T t : ℕ) (ins : Array SDRStream)
    (ht : t ≤ T) :
    (((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind
      (·[t]?)).getD none).isSome = true ↔
      ∀ u < t, sdpSpecInputValid (sdpSpecInput ins 0 u) (sdpSpecInput ins 1 u) := by
  rw [syncDelayProg_sem_sample_complete w fuel T t ins ht]
  exact sdpSpecOutput_isSome w _ _ t

/-- Public physical output of the successfully generated graph, with no
evaluator/runner identification assumed and no positive-width restriction. -/
theorem syncDelayProg_out_complete (w : ℕ) (inp : ℕ → ℕ → Option TV) (fuel t : ℕ)
    (nl : Netlist SyncV) (hg : syncDelay "sync_delay_prog" w = .ok nl) :
    nl.out inp fuel 1 t = sdpSpecOutput w (inp 1) (inp 2) t := by
  rw [syncDelayProg_eq] at hg
  cases Except.ok.inj hg
  rw [syncDelayProgDrawing_out_eq_sem,
    syncDelayProg_sem_sample_complete w fuel t t _ (Nat.le_refl t)]
  apply sdpSpecOutput_prefix
  · intro u hu
    exact syncDelayProgOutInputs_sample inp t 0 u (by omega) (by omega)
  · intro u hu
    exact syncDelayProgOutInputs_sample inp t 1 u (by omega) (by omega)

end Casper.Blocks

namespace Casper.Blocks.SyncDelayProg
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (w : Nat) : Ports := single (unsignedTy w)
def outputs : Ports := syncOnly

variable (w : Nat)

/-- Netlist.out uses one-based pin numbers. -/
def encode (x : Stream (inputs w)) (pin t : Nat) : Option TV :=
  match pin with
  | 1 => some ⟨flagTy, (x t).sync.toNat⟩
  | 2 => some ((x t).tv ())
  | _ => none

def decode (v : Option TV) : PortFrame outputs :=
  ⟨(fun i => Empty.elim i), (Bridge.unpack flagTy v).getLsbD 0⟩

def block : SimulinkBlock (inputs w) outputs :=
  ⟨fun x t => decode ((syncDelayProgDrawing w).out (encode w x) 0 1 t)⟩

theorem spec : Spec (block w) (fun x t =>
    decode (sdpSpecOutput w (encode w x 1) (encode w x 2) t)) := by
  intro x
  funext t
  exact congrArg decode (syncDelayProg_out_complete w (encode w x) 0 t _ (syncDelayProg_eq w))

end Simulink
end Casper.Blocks.SyncDelayProg
