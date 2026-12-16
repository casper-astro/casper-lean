import CasperLean.Core.Ports
import CasperLean.Blocks.PartialDelayProgModel

namespace CasperLean.PartialDelayProg

universe u v

theorem previous_history (c : Config) (xs : Nat → Input α c.lanes) (t : Nat) :
    (stateAt c xs t).previous = if t = 0 then blank else (xs (t - 1)).data := by
  cases t <;> simp [stateAt, initial, step]

/-- Discharges the Delay and combinational mux composition, including absent inputs. -/
theorem selected_history (c : Config) (xs : Nat → Input α c.lanes) (t : Nat)
    (i : Fin c.lanes) :
    selected c (stateAt c xs t) (xs t) i = routedHistory xs t i := by
  cases hs : (xs t).selector with
  | none => simp [selected, routedHistory, hs]
  | some s =>
    by_cases hw : i.val + s.val < c.lanes
    · simp only [selected, hs, generate, generatedWire_previous i s hw, readWire,
        routedHistory, hw, dite_true]
      rw [previous_history]
      split <;> rfl
    · have hw' : c.lanes ≤ i.val + s.val := by omega
      simp [selected, hs, generate, generatedWire_current i s hw', readWire,
        routedHistory, hw]

/-- Every finite modeled pipeline cell is characterized for all clocks. -/
theorem pipeline_history (c : Config) (xs : Nat → Input α c.lanes) (t : Nat)
    (k : Fin c.latency) (i : Fin c.lanes) :
    (stateAt c xs t).pipeline k i =
      if k.val < t then routedHistory xs (t - 1 - k.val) i else none := by
  induction t generalizing k with
  | zero => simp [stateAt, initial, blank]
  | succ t ih =>
    change (shiftPipeline (stateAt c xs t).pipeline
      (selected c (stateAt c xs t) (xs t)) k) i = _
    by_cases hk : k.val = 0
    · simp only [shiftPipeline, hk, dite_true]
      rw [selected_history]
      simp
    · simp only [shiftPipeline, hk, dite_false]
      rw [ih]
      simp only
      by_cases hkt : k.val < t + 1
      · have hp : k.val - 1 < t := by omega
        have ht : t - 1 - (k.val - 1) = t + 1 - 1 - k.val := by omega
        simp [hkt, hp, ht]
      · have hp : ¬k.val - 1 < t := by omega
        simp [hkt, hp]

/-- Principal refinement: an actual finite-state circuit run equals an independent
    history specification, for every payload type, clock, lane, and selector history. -/
theorem run_eq_contract (c : Config) (xs : Nat → Input α c.lanes) (t : Nat)
    (i : Fin c.lanes) : run c xs t i = contract c xs t i := by
  change output c (stateAt c xs t) (xs t) i = _
  unfold output
  split
  · rename_i hl
    rw [selected_history]
    simp [contract, hl]
  · rename_i hl
    rw [pipeline_history]
    simp only
    have ht : t - 1 - (c.latency - 1) = t - c.latency := by omega
    have hi : c.latency - 1 < t ↔ c.latency ≤ t := by omega
    simp [contract, ht, hi]

/-- Unbounded operation is stated through arbitrary clock observations. -/
theorem complete_contract (c : Config) (hc : Supported c)
    (xs : Nat → Input α c.lanes) :
    (∀ t i, run c xs t i = contract c xs t i) ∧
    (∀ t, (stateAt c xs (t + 1)).previous = (xs t).data) ∧
    (∀ t k i, (stateAt c xs t).pipeline k i =
      if k.val < t then routedHistory xs (t - 1 - k.val) i else none) ∧
    (∀ i s, WireContract i s ((generate c).muxData i s)) ∧ 2 ≤ c.lanes := by
  exact ⟨run_eq_contract c xs, state_previous_succ c xs, pipeline_history c xs,
    fun i s => (generated_structure c i s).2.2.2.2, hc⟩

theorem startup_pipeline (c : Config) (xs : Nat → Input α c.lanes)
    (t : Nat) (i : Fin c.lanes) (ht : t < c.latency) :
    run c xs t i = none := by
  rw [run_eq_contract]
  simp [contract, show ¬c.latency ≤ t by omega]

theorem latency_exact (c : Config) (xs : Nat → Input α c.lanes) (t : Nat)
    (i : Fin c.lanes) :
    run c xs (t + c.latency) i = routedHistory xs t i := by
  rw [run_eq_contract]
  simp [contract]

theorem zero_latency (n : Nat) (xs : Nat → Input α n) (t : Nat) (i : Fin n) :
    run ⟨n, 0⟩ xs t i = routedHistory xs t i := by
  rw [run_eq_contract]
  simp [contract]

theorem absent_selector (c : Config) (xs : Nat → Input α c.lanes)
    (t : Nat) (i : Fin c.lanes) (hs : (xs t).selector = none) :
    run c xs (t + c.latency) i = none := by
  rw [latency_exact]
  simp [routedHistory, hs]

theorem previous_delivery (c : Config) (xs : Nat → Input α c.lanes)
    (t : Nat) (i s : Fin c.lanes) (hs : (xs (t + 1)).selector = some s)
    (hw : i.val + s.val < c.lanes) :
    run c xs (t + 1 + c.latency) i = (xs t).data ⟨i.val + s.val, hw⟩ := by
  rw [latency_exact]
  simp [routedHistory, hs, hw]

theorem current_delivery (c : Config) (xs : Nat → Input α c.lanes)
    (t : Nat) (i s : Fin c.lanes) (hs : (xs t).selector = some s)
    (hw : c.lanes ≤ i.val + s.val) :
    run c xs (t + c.latency) i =
      (xs t).data ⟨i.val + s.val - c.lanes, by omega⟩ := by
  rw [latency_exact]
  simp [routedHistory, hs, show ¬i.val + s.val < c.lanes by omega]

theorem initial_previous_absent (c : Config) (xs : Nat → Input α c.lanes)
    (i s : Fin c.lanes) (hs : (xs 0).selector = some s)
    (hw : i.val + s.val < c.lanes) : run c xs c.latency i = none := by
  have h := latency_exact c xs 0 i
  simpa [routedHistory, hs, hw] using h

/-- Finite runs and infinite histories use exactly the same transitions. -/
theorem runList_from_state (c : Config) (xs : Nat → Input α c.lanes)
    (t len : Nat) :
    runList c (stateAt c xs t) (List.ofFn (fun k : Fin len => xs (t + k.val))) =
      (stateAt c xs (t + len), List.ofFn (fun k : Fin len => run c xs (t + k.val))) := by
  induction len generalizing t with
  | zero => simp [runList]
  | succ len ih =>
    simp only [List.ofFn_succ, runList]
    have tail : (fun k : Fin len => xs (t + (k.val + 1))) =
        (fun k : Fin len => xs (t + 1 + k.val)) := by
      funext k
      congr 1
      omega
    simp only [Fin.val_succ, tail]
    change ((runList c (stateAt c xs (t + 1))
        (List.ofFn (fun k : Fin len => xs (t + 1 + k.val)))).1,
      run c xs t :: (runList c (stateAt c xs (t + 1))
        (List.ofFn (fun k : Fin len => xs (t + 1 + k.val)))).2) = _
    rw [ih]
    simp only
    congr 1
    · congr 1; omega
    · congr 1
      apply congrArg List.ofFn
      funext k
      congr 1
      omega

theorem runList_length (c : Config) (st : State α c) (xs : List (Input α c.lanes)) :
    (runList c st xs).2.length = xs.length := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [runList, ih]

/-- A history prefix determines the complete state and the next selected output. -/
theorem state_prefix (c : Config) (xs ys : Nat → Input α c.lanes) (t : Nat)
    (h : ∀ q, q < t → xs q = ys q) : stateAt c xs t = stateAt c ys t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateAt]
    rw [ih (fun q hq => h q (by omega)), h t (by omega)]

theorem run_prefix (c : Config) (xs ys : Nat → Input α c.lanes) (t : Nat)
    (h : ∀ q, q ≤ t → xs q = ys q) : run c xs t = run c ys t := by
  unfold run
  rw [state_prefix c xs ys t (fun q hq => h q (by omega)), h t (by omega)]

/-- No conversion is hidden in this circuit: every payload transformation commutes
    with the model, including bit patterns, signedness and complex metadata. -/
def mapInput (f : α → β) (x : Input α n) : Input β n :=
  ⟨x.selector, fun i => (x.data i).map f⟩

theorem payload_preservation (c : Config) (f : α → β)
    (xs : Nat → Input α c.lanes) (t : Nat) (i : Fin c.lanes) :
    run c (fun q => mapInput f (xs q)) t i = (run c xs t i).map f := by
  simp only [run_eq_contract, contract]
  by_cases hl : c.latency ≤ t
  · simp only [hl, ite_true]
    cases hs : (xs (t - c.latency)).selector with
    | none => simp [routedHistory, mapInput, hs]
    | some s =>
      simp only [routedHistory, mapInput, hs]
      by_cases hw : i.val + s.val < c.lanes
      · by_cases hz : t - c.latency = 0 <;>
          simp [hw, hz]
      · simp [hw]
  · simp [hl]

/-- An explicit input-side service assumption: legal select and present payloads. -/
def PresentHistory (xs : Nat → Input α n) : Prop :=
  (∀ t, ∃ s, (xs t).selector = some s) ∧
  (∀ t i, ∃ a, (xs t).data i = some a)

theorem productive (c : Config) (xs : Nat → Input α c.lanes)
    (hp : PresentHistory xs) (t : Nat) (i : Fin c.lanes)
    (ht : c.latency + 1 ≤ t) : ∃ a, run c xs t i = some a := by
  rw [run_eq_contract]
  unfold contract
  simp only [show c.latency ≤ t by omega, ite_true]
  obtain ⟨s, hs⟩ := hp.1 (t - c.latency)
  by_cases hw : i.val + s.val < c.lanes
  · simpa [routedHistory, hs, hw, show t - c.latency ≠ 0 by omega] using
      hp.2 (t - c.latency - 1) ⟨i.val + s.val, hw⟩
  · simpa [routedHistory, hs, hw] using
      hp.2 (t - c.latency) ⟨i.val + s.val - c.lanes, by omega⟩

end CasperLean.PartialDelayProg

namespace CasperLean.PartialDelayProg
namespace Simulink
open Casper.Simulink

def inputs (c : Config) (ty : Casper.HW.Ty) : Ports :=
  join (single (unsignedTy (if c.lanes ≤ 1 then 0 else Nat.log2 (c.lanes - 1) + 1))) (bus (Fin c.lanes) ty)

def outputs (c : Config) (ty : Casper.HW.Ty) : Ports := bus (Fin c.lanes) ty

variable (c : Config) (ty : Casper.HW.Ty)

/-- Unused selector codes are absent selections. -/
def encode (x : Stream (inputs c ty)) (t : Nat) : Input (BitVec ty.w) c.lanes :=
  let s := ((x t).data (.inl ())).toNat
  ⟨if h : s < c.lanes then some ⟨s, h⟩ else none, fun i => some ((x t).data (.inr i))⟩

/-- Sync tags the selector frame at the mux, including lanes routed from the previous frame. -/
def block : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t => ⟨fun i => (run c (encode c ty x) t i).getD 0,
    shift c.latency false (pulses x) t⟩⟩

theorem spec (hc : Supported c) : Spec (block c ty) (fun x t =>
    ⟨fun i => (contract c (encode c ty x) t i).getD 0,
      shift c.latency false (pulses x) t⟩) := by
  intro x
  funext t
  change PortFrame.mk (p := outputs c ty) (fun i => (run c (encode c ty x) t i).getD 0) _ = _
  rw [show run c (encode c ty x) t = contract c (encode c ty x) t from
    funext ((complete_contract c hc (encode c ty x)).1 t)]

theorem sync : SyncContract (block c ty) c.latency :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end CasperLean.PartialDelayProg
