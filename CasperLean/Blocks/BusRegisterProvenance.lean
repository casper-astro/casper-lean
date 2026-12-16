import CasperLean.Blocks.BusRegisterHistory

namespace Casper.Blocks.BusRegisterProvenance
open Casper.HW Casper.HW.Netlist Casper.Fixed BusRegisterHistory

/-- A proof-only annotation of the actual stored value. It is not a hardware
port or a changed register implementation. -/
abbrev Annotated := TV × Origin

/-- Operational ghost instrumentation of `Prim.regRE`. The value is obtained
by calling the actual primitive. Its tag follows the same decoded ordered ports
and reset/load/hold branch; no history specification is consulted. -/
def annotatedStep (reset enable : Bool) (t : ℕ) (s : Option Annotated)
    (ports : List (Option TV)) : Option Annotated :=
  match ports with
  | [] => none
  | d :: xs => do
    let p ← s
    let ys ← xs.mapM id
    let v ← (Prim.regRE reset enable 0).stepState (some p.1) (d :: xs)
    let readBit (v : TV) : Bool := decide (v.bits % 2 = 1)
    let rst := reset && (ys.head?.map readBit |>.getD false)
    let en := !enable || ((ys[if reset then 1 else 0]?).map readBit |>.getD false)
    pure (v, if rst then .resetAt t else if en then .loadedAt t else p.2)

/-- Erasing a single annotated step gives the actual primitive step for every
optional state and every port list, including malformed lists. -/
theorem annotatedStep_erase (reset enable : Bool) (t : ℕ) (s : Option Annotated)
    (ports : List (Option TV)) :
    (annotatedStep reset enable t s ports).map Prod.fst =
      (Prim.regRE reset enable 0).stepState (s.map Prod.fst) ports := by
  cases ports with
  | nil => simp [annotatedStep, Prim.stepState]
  | cons d xs =>
    cases s with
    | none => simp [annotatedStep, Prim.stepState]
    | some p =>
      cases hd : d with
      | none =>
        cases hy : xs.mapM id <;> simp [annotatedStep, Prim.stepState, hy]
      | some dv =>
        cases hy : xs.mapM id <;>
          simp [annotatedStep, Prim.stepState, hy]

/-- The instrumented transition exposes the actual branch that captures,
resets, retains, or loses the stored event. This is proved by reducing the
primitive and the real ordered-port decoder. -/
theorem annotatedStep_rule (reset enable : Bool) (t : ℕ) (s : Option Annotated)
    (d rst en : Option TV) :
    annotatedStep reset enable t s (portInputs reset enable d rst en) =
      if s.isSome && supplied reset enable d rst en then
        if resetActive reset rst then d.map (fun v => (zero v, Origin.resetAt t))
        else if enableActive enable en then d.map (fun v => (v, Origin.loadedAt t))
        else s
      else none := by
  cases reset <;> cases enable <;> cases s <;> cases d <;> cases rst <;> cases en <;>
    simp [annotatedStep, Prim.stepState, portInputs, supplied, resetActive,
      enableActive, bit, zero, toBits] <;> split_ifs <;> rfl

/-- Execution of the annotated primitive on an arbitrary optional input
history. Initialization calls the unchanged actual primitive as well. -/
def annotatedState (reset enable : Bool) (d rst en : Stream) : ℕ → Option Annotated
  | 0 => ((Prim.regRE reset enable 0).initState
      (portInputs reset enable (d 0) (rst 0) (en 0))).map (fun v => (v, .startup))
  | t+1 => annotatedStep reset enable t (annotatedState reset enable d rst en t)
      (portInputs reset enable (d t) (rst t) (en t))

/-- Unconditional semantic preservation: removing ghost tags leaves precisely
the original executable scalar state, including all absence and type behavior. -/
theorem annotatedState_erase (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    (annotatedState reset enable d rst en t).map Prod.fst =
      registerState reset enable d rst en t := by
  induction t with
  | zero => simp [annotatedState, registerState, Function.comp_def]
  | succ t ih =>
    rw [annotatedState, annotatedStep_erase, ih]
    rfl

theorem annotatedState_isSome (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    (annotatedState reset enable d rst en t).isSome = live reset enable d rst en t := by
  have h := congrArg Option.isSome (annotatedState_erase reset enable d rst en t)
  simpa only [Option.isSome_map, registerState_isSome] using h

/-- Causal identity bridge: the tag carried through the actual operational
branches is exactly the independent latest-event search while the state is
live. Poison removes both the value and its tag. Payload equality is unused. -/
theorem annotatedState_origin (reset enable : Bool) (d rst en : Stream) (t : ℕ) :
    (annotatedState reset enable d rst en t).map Prod.snd =
      if live reset enable d rst en t then some (origin reset enable rst en t)
      else none := by
  induction t with
  | zero =>
    cases hd : d 0 <;>
      simp [annotatedState, Prim.initState, portInputs, hd]
  | succ t ih =>
    rw [annotatedState, annotatedStep_rule, annotatedState_isSome]
    simp only [live_succ, origin_succ]
    cases hl : live reset enable d rst en t <;>
      cases hs : supplied reset enable (d t) (rst t) (en t) <;>
      cases hr : resetActive reset (rst t) <;>
      cases he : enableActive enable (en t) <;>
      simp [hl, ih]
    all_goals cases hd : d t <;> simp_all [supplied]

/-- A serviced input's operational tag is its capture clock, even when its
payload equals the old value. -/
theorem annotated_load (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (hl : live reset enable d rst en t = true)
    (hs : supplied reset enable (d t) (rst t) (en t) = true)
    (hr : resetActive reset (rst t) = false)
    (he : enableActive enable (en t) = true) :
    annotatedState reset enable d rst en (t+1) =
      (d t).map (fun v => (v, Origin.loadedAt t)) := by
  rw [annotatedState, annotatedStep_rule, annotatedState_isSome]
  simp [hl, hs, hr, he]

/-- Reset creates a reset event, including when enable is false. -/
theorem annotated_reset (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (hl : live reset enable d rst en t = true)
    (hs : supplied reset enable (d t) (rst t) (en t) = true)
    (hr : resetActive reset (rst t) = true) :
    annotatedState reset enable d rst en (t+1) =
      (d t).map (fun v => (zero v, Origin.resetAt t)) := by
  rw [annotatedState, annotatedStep_rule, annotatedState_isSome]
  simp [hl, hs, hr]

/-- A stall retains both the value and the same captured event. -/
theorem annotated_hold (reset enable : Bool) (d rst en : Stream) (t : ℕ)
    (hl : live reset enable d rst en t = true)
    (hs : supplied reset enable (d t) (rst t) (en t) = true)
    (hr : resetActive reset (rst t) = false)
    (he : enableActive enable (en t) = false) :
    annotatedState reset enable d rst en (t+1) =
      annotatedState reset enable d rst en t := by
  rw [annotatedState, annotatedStep_rule, annotatedState_isSome]
  simp [hl, hs, hr, he]

/-- Optional-state poison also removes event identity permanently. -/
theorem annotated_poison (reset enable : Bool) (d rst en : Stream) (t n : ℕ)
    (h : annotatedState reset enable d rst en t = none) :
    annotatedState reset enable d rst en (t+n) = none := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.add_succ, annotatedState, annotatedStep_rule, ih]
    simp

/-- The actual imperative primitive runner is the value projection of the
instrumented execution. There is no totality or live-prefix hypothesis. -/
theorem runBlockStreams_annotated (ins : Array (Array (Option TV))) (T t : ℕ)
    (reset enable : Bool) (d rst en : Array (Option TV)) (ht : t ≤ T) :
    ((runBlockStreams ins T (.regRE reset enable 0)
        (portInputs reset enable d rst en))[0]?.bind (·[t]?)).getD none =
      (annotatedState reset enable (samples d) (samples rst) (samples en) t).map Prod.fst := by
  rw [annotatedState_erase]
  exact runBlockStreams_regRE_sample ins T t reset enable d rst en ht

/-- A productive equal-payload witness for every port mode. All output values
are identical, but the operational tags coincide exactly when capture clocks
coincide. This fails if equal payloads collapse distinct capture identities;
the exact-origin theorems separately establish the actual clock labels. -/
theorem equal_payload_distinct_origins (reset enable : Bool) (v : TV) (a b : ℕ) :
    let state := annotatedState reset enable (fun _ => some v)
      (fun _ => some (control false)) (fun _ => some (control true))
    (state (a+1)).map Prod.fst = some v ∧
      (state (b+1)).map Prod.fst = some v ∧
      ((state (a+1)).map Prod.snd = (state (b+1)).map Prod.snd ↔ a = b) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [annotatedState_erase]
    exact (always_service reset enable (fun _ => v) a).2.2
  · rw [annotatedState_erase]
    exact (always_service reset enable (fun _ => v) b).2.2
  · rw [annotatedState_origin, annotatedState_origin]
    have ha := (always_service reset enable (fun _ => v) (a+1)).1
    have hb := (always_service reset enable (fun _ => v) (b+1)).1
    rw [ha, hb]
    simp [origin_succ, resetActive, enableActive]

end Casper.Blocks.BusRegisterProvenance
