import CasperLean.Blocks.Cmult4bitEmConjModel
import CasperLean.Core.Ports

/-!
Independent public event contract and its connection to the operational circuit.
All results quantify over arbitrary unbounded input histories and both natural
latencies.  A missing observation is not a source-defined hardware valid bit.
-/

namespace Casper.Cmult4bitEmConj

def referenceTrace (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t : Nat) : Option (Tagged Result) :=
  if totalLatency cfg ≤ t then
    (x (t - totalLatency cfg)).map
      (fun v => (t - totalLatency cfg, referenceValue fmt v))
  else none

theorem recursiveEval_eq_referenceTrace (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) :
    recursiveEval fmt cfg x t = referenceTrace fmt cfg x t := by
  unfold recursiveEval sumInputTrace
  rw [delay_map, delay_compose, delay_closed]
  by_cases h : cfg.mult + cfg.add ≤ t
  · simp [referenceTrace, totalLatency, h, productInputTrace, Option.map_map,
      mapTagged, graphProducts_eq_mulStage, ← circuitValue_eq_referenceValue,
      circuitValue, Function.comp_def]
  · simp [referenceTrace, totalLatency, h]

theorem run_eq_referenceTrace (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) :
    run fmt cfg x t = referenceTrace fmt cfg x t := by
  rw [run_eq_recursiveEval, recursiveEval_eq_referenceTrace]

/-- Complete value/state theorem: no behavior or child-refinement premise. -/
theorem complete_contract (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) :
    run fmt cfg x t =
      (if totalLatency cfg ≤ t then
        (x (t - totalLatency cfg)).map
          (fun v => (t - totalLatency cfg, referenceValue fmt v)) else none) ∧
    (∀ i : Fin cfg.mult,
      (stateAt fmt cfg x t).multipliers i =
        delay (i.val + 1) (productInputTrace x) t) ∧
    (∀ j : Fin cfg.add,
      (stateAt fmt cfg x t).adders j =
        delay (j.val + 1) (sumInputTrace fmt cfg x) t) := by
  constructor
  · exact run_eq_referenceTrace fmt cfg x t
  · rw [stateAt_eq_history]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem state_initial (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample) :
    stateAt fmt cfg x 0 = initialState cfg := by rfl

theorem state_transition (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (t : Nat) :
    stateAt fmt cfg x (t + 1) =
      stepState fmt cfg (stateAt fmt cfg x t) t (x t) := by rfl

theorem delivery (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (n : Nat) :
    run fmt cfg x (n + totalLatency cfg) =
      (x n).map (fun v => (n, referenceValue fmt v)) := by
  rw [run_eq_referenceTrace]
  simp [referenceTrace]

theorem startup (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t : Nat) (h : t < totalLatency cfg) : run fmt cfg x t = none := by
  rw [run_eq_referenceTrace]
  simp [referenceTrace, show ¬ totalLatency cfg ≤ t by omega]

theorem zero_latency (fmt : FormatConfig) (x : Trace Sample) (t : Nat) :
    run fmt ⟨0, 0⟩ x t = (x t).map (fun v => (t, referenceValue fmt v)) := by
  simpa [totalLatency] using delivery fmt ⟨0, 0⟩ x t

theorem default_latency (fmt : FormatConfig) (x : Trace Sample) (n : Nat) :
    run fmt defaultLatency x (n + 1) = (x n).map (fun v => (n, referenceValue fmt v)) := by
  simpa [totalLatency, defaultLatency] using delivery fmt defaultLatency x n

theorem event_iff (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t n : Nat) (r : Result) :
    run fmt cfg x t = some (n, r) ↔
    t = n + totalLatency cfg ∧ ∃ v, x n = some v ∧ r = referenceValue fmt v := by
  constructor
  · intro h
    rw [run_eq_referenceTrace] at h
    unfold referenceTrace at h
    split at h
    next ht =>
      cases hx : x (t - totalLatency cfg) with
      | none => simp [hx] at h
      | some v =>
        simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        have htime : t = n + totalLatency cfg := by omega
        refine ⟨htime, v, ?_, h.2.symm⟩
        simpa [h.1] using hx
    next ht => simp at h
  · rintro ⟨rfl, v, hx, rfl⟩
    rw [delivery]
    simp [hx]

theorem progress (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (n : Nat) (v : Sample) (h : x n = some v) :
    run fmt cfg x (n + totalLatency cfg) = some (n, referenceValue fmt v) := by
  rw [delivery, h]
  rfl

theorem no_loss (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (n : Nat) (v : Sample) (h : x n = some v) :
    ∃ t, run fmt cfg x t = some (n, referenceValue fmt v) := by
  exact ⟨n + totalLatency cfg, progress fmt cfg x n v h⟩

theorem no_duplication (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t₁ t₂ n : Nat) (r₁ r₂ : Result)
    (h₁ : run fmt cfg x t₁ = some (n, r₁))
    (h₂ : run fmt cfg x t₂ = some (n, r₂)) : t₁ = t₂ := by
  have a := ((event_iff fmt cfg x t₁ n r₁).1 h₁).1
  have b := ((event_iff fmt cfg x t₂ n r₂).1 h₂).1
  omega

theorem order_preserved (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t₁ t₂ n₁ n₂ : Nat) (r₁ r₂ : Result)
    (h₁ : run fmt cfg x t₁ = some (n₁, r₁))
    (h₂ : run fmt cfg x t₂ = some (n₂, r₂)) :
    (t₁ < t₂ ↔ n₁ < n₂) := by
  have a := ((event_iff fmt cfg x t₁ n₁ r₁).1 h₁).1
  have b := ((event_iff fmt cfg x t₂ n₂ r₂).1 h₂).1
  omega

theorem no_spurious_event (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t n : Nat) (r : Result) (h : run fmt cfg x t = some (n, r)) :
    ∃ v, x n = some v ∧ r = referenceValue fmt v := by
  exact ((event_iff fmt cfg x t n r).1 h).2

theorem prefix_consistent (fmt : FormatConfig) (cfg : LatencyConfig)
    (x y : Trace Sample) (horizon t : Nat)
    (hprefix : ∀ k, k < horizon → x k = y k)
    (ht : t < horizon + totalLatency cfg) : run fmt cfg x t = run fmt cfg y t := by
  rw [run_eq_referenceTrace, run_eq_referenceTrace]
  unfold referenceTrace
  by_cases h : totalLatency cfg ≤ t
  · simp only [h, ite_true]
    rw [hprefix (t - totalLatency cfg) (by omega)]
  · simp [h]

theorem drain (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (horizon t : Nat) (hinput : ∀ n, horizon ≤ n → x n = none)
    (ht : horizon + totalLatency cfg ≤ t) : run fmt cfg x t = none := by
  rw [run_eq_referenceTrace]
  unfold referenceTrace
  have h : totalLatency cfg ≤ t := by omega
  simp [h, hinput (t - totalLatency cfg) (by omega)]

def runPrefix (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (horizon : Nat) : List (Option (Tagged Result)) :=
  (List.range horizon).map (run fmt cfg x)

theorem runPrefix_shape (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (horizon : Nat) :
    (runPrefix fmt cfg x horizon).length = horizon := by
  simp [runPrefix]

def publicOutputs (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace Sample)
    (t : Nat) : Option Int × Option Int :=
  ((run fmt cfg x t).map (fun e => e.2.re),
   (run fmt cfg x t).map (fun e => e.2.im))

theorem output_alignment (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (n : Nat) (v : Sample) (h : x n = some v) :
    publicOutputs fmt cfg x (n + totalLatency cfg) =
      (some (referenceValue fmt v).re, some (referenceValue fmt v).im) := by
  simp [publicOutputs, progress fmt cfg x n v h]

/-- Both independent graph traversals agree with the conjugating formula and
the two public projections of the register machine at the computed tick. -/
theorem netlist_delivery (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace Sample) (n : Nat) (v : Sample) (h : x n = some v) :
    evalNetlist fmt cfg v =
      (some (cfg.mult + cfg.add, (referenceValue fmt v).re),
       some (cfg.mult + cfg.add, (referenceValue fmt v).im)) ∧
    run fmt cfg x (n + (cfg.mult + cfg.add)) = some (n, referenceValue fmt v) ∧
    publicOutputs fmt cfg x (n + (cfg.mult + cfg.add)) =
      (some (referenceValue fmt v).re, some (referenceValue fmt v).im) := by
  refine ⟨?_, progress fmt cfg x n v h, output_alignment fmt cfg x n v h⟩
  rw [netlist_refinement, graphProducts_eq_mulStage, ← circuitValue_eq_referenceValue]
  rfl

theorem productive_all_latencies (fmt : FormatConfig) (cfg : LatencyConfig) (n : Nat) :
    run fmt cfg (fun _ => some zeroSample) (n + totalLatency cfg) =
      some (n, zeroResult) := by
  simpa [referenceValue_zero] using
    progress fmt cfg (fun _ => some zeroSample) n zeroSample rfl

theorem nonzero_productive_all_latencies (cfg : LatencyConfig) (n : Nat) :
    run zeroConfig cfg (fun _ => some ⟨1, 2, 3, 4⟩) (n + totalLatency cfg) =
      some (n, ⟨11, 2⟩) := by
  have h : referenceValue zeroConfig ⟨1, 2, 3, 4⟩ = ⟨11, 2⟩ := by decide
  simpa [h] using progress zeroConfig cfg (fun _ => some ⟨1, 2, 3, 4⟩)
    n ⟨1, 2, 3, 4⟩ rfl

theorem equal_payload_distinct_origins (cfg : LatencyConfig) (n : Nat) :
    run zeroConfig cfg (fun _ => some ⟨1, 2, 3, 4⟩) (n + totalLatency cfg) =
      some (n, ⟨11, 2⟩) ∧
    run zeroConfig cfg (fun _ => some ⟨1, 2, 3, 4⟩) (n + 1 + totalLatency cfg) =
      some (n + 1, ⟨11, 2⟩) ∧ n ≠ n + 1 := by
  exact ⟨nonzero_productive_all_latencies cfg n,
    nonzero_productive_all_latencies cfg (n + 1), by omega⟩

def impulse (n : Nat) (v : Sample) : Trace Sample :=
  fun t => if t = n then some v else none

theorem impulse_delivery_with_missing_current (fmt : FormatConfig)
    (cfg : LatencyConfig) (n : Nat) (v : Sample) (h : 0 < totalLatency cfg) :
    impulse n v (n + totalLatency cfg) = none ∧
    run fmt cfg (impulse n v) (n + totalLatency cfg) = some (n, referenceValue fmt v) := by
  constructor
  · simp [impulse, Nat.ne_of_gt h]
  · exact progress fmt cfg (impulse n v) n v (by simp [impulse])

theorem latency_boundary_witness (m a : Nat) :
    run zeroConfig ⟨m + 1, a⟩ (impulse 0 ⟨1, 2, 3, 4⟩) (m + a) = none ∧
    run zeroConfig ⟨m + 1, a⟩ (impulse 0 ⟨1, 2, 3, 4⟩) (m + a + 1) =
      some (0, ⟨11, 2⟩) := by
  constructor
  · exact startup zeroConfig ⟨m + 1, a⟩ _ _ (by simp [totalLatency])
  · have h := progress zeroConfig ⟨m + 1, a⟩ (impulse 0 ⟨1, 2, 3, 4⟩)
      0 ⟨1, 2, 3, 4⟩ (by simp [impulse])
    have hv : referenceValue zeroConfig ⟨1, 2, 3, 4⟩ = ⟨11, 2⟩ := by decide
    simpa [totalLatency, hv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def runPacked (fmt : FormatConfig) (cfg : LatencyConfig) (x : Trace (RawSample fmt))
    (t : Nat) : Option (Tagged (PackedResult fmt)) :=
  (run fmt cfg (fun k => (x k).map (decodeSample fmt)) t).map
    (mapTagged (encodeResult fmt))

theorem raw_delivery (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace (RawSample fmt)) (n : Nat) (v : RawSample fmt) (h : x n = some v) :
    runPacked fmt cfg x (n + totalLatency cfg) =
      some (n, encodeResult fmt (referenceValue fmt (decodeSample fmt v))) := by
  unfold runPacked
  rw [progress fmt cfg _ n (decodeSample fmt v) (by simp [h])]
  rfl

theorem raw_delivery_decoded (fmt : FormatConfig) (cfg : LatencyConfig)
    (x : Trace (RawSample fmt)) (n : Nat) (v : RawSample fmt) (h : x n = some v) :
    (runPacked fmt cfg x (n + totalLatency cfg)).map (mapTagged (decodeResult fmt)) =
      some (n, referenceValue fmt (decodeSample fmt v)) := by
  rw [raw_delivery fmt cfg x n v h]
  simp only [Option.map_some, mapTagged]
  have hp := raw_output_packing_exact fmt v
  rw [rawCircuitValue_exact] at hp
  rw [hp]

end Casper.Cmult4bitEmConj

namespace Casper.Cmult4bitEmConj
namespace Simulink
open Casper.Simulink

def pin (f : WordFormat) : Casper.HW.Ty :=
  { w := f.width, arith := if f.signed then .signed else .unsigned, bp := f.binaryPoint }

def inputs (f : FormatConfig) : Ports :=
  join (join (single (pin f.a)) (single (pin f.b)))
    (join (single (pin f.c)) (single (pin f.d)))

def outputs (f : FormatConfig) : Ports :=
  join (single (pin (realFormat f))) (single (pin (imagFormat f)))

variable {f : FormatConfig}

def encode (x : Stream (inputs f)) : Trace Sample := fun t =>
  some (decodeSample f ⟨(x t).data (.inl (.inl ())), (x t).data (.inl (.inr ())),
    (x t).data (.inr (.inl ())), (x t).data (.inr (.inr ()))⟩)

def frame (x : Stream (inputs f)) : Option (Tagged Result) → PortFrame (outputs f)
  | none => ⟨fun _ => 0, false⟩
  | some (t, y) =>
    let z := encodeResult f y
    ⟨Casper.Simulink.sumCase (fun _ => z.re) (fun _ => z.im), (x t).sync⟩

def block (f : FormatConfig) (c : LatencyConfig) : SimulinkBlock (inputs f) (outputs f) :=
  ⟨fun x t => frame x (run f c (encode x) t)⟩

theorem spec (f : FormatConfig) (c : LatencyConfig) :
    Spec (block f c) (fun x t => frame x (if totalLatency c ≤ t then
      (encode x (t - totalLatency c)).map fun v => (t - totalLatency c, referenceValue f v)
      else none)) := by
  intro x
  funext t
  exact congrArg (frame x) (complete_contract f c (encode x) t).1

theorem sync (f : FormatConfig) (c : LatencyConfig) :
    SyncContract (block f c) (totalLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec f c x]
  funext t
  simp only [pulses, shift]
  split <;> rfl

end Simulink
end Casper.Cmult4bitEmConj
