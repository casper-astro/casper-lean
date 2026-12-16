import CasperLean.Blocks.BusAddsubFamilyHistory

/-!
# Coupling data and event identities through the `bus_addsub` pipelines

Numeric startup words and ghost absence are different values. The relation
below couples them without treating a zero payload as an absent event. A ghost
`none` imposes no numerical claim; a ghost `some s` identifies the exact source
clock whose value the data machine delivers. Both machines execute the same
register transitions under the same arbitrary enable history.
-/

namespace Casper.BusAddsubFamily.History

/-- Binary invariants propagate through two register banks driven by the same
arbitrary enable history. This is proved from simultaneous register updates. -/
theorem state_related (R : α → β → Prop) (latency : Nat) (fill₁ : α) (fill₂ : β)
    (enable : Stream Bool) (input₁ : Stream α) (input₂ : Stream β)
    (hfill : R fill₁ fill₂) (hin : ∀ t, R (input₁ t) (input₂ t))
    (t : Nat) (i : Fin latency) :
    R (state latency fill₁ enable input₁ t i) (state latency fill₂ enable input₂ t i) := by
  induction t generalizing i with
  | zero => simpa [state, initial] using hfill
  | succ t ih =>
    cases he : enable t with
    | false => simpa [state, he] using ih i
    | true =>
      simp only [state, he, ↓reduceIte, shift]
      split
      · exact hin t
      · exact ih _

/-- A binary relation holds at both enabled outputs, including latency zero. -/
theorem enabled_related (R : α → β → Prop) (latency : Nat) (fill₁ : α) (fill₂ : β)
    (enable : Stream Bool) (input₁ : Stream α) (input₂ : Stream β)
    (hfill : R fill₁ fill₂) (hin : ∀ t, R (input₁ t) (input₂ t)) (t : Nat) :
    R (enabled latency fill₁ enable input₁ t) (enabled latency fill₂ enable input₂ t) := by
  unfold enabled
  split
  · exact hin t
  · exact state_related R latency fill₁ fill₂ enable input₁ input₂ hfill hin t _

/-- Ordinary clock pipelines preserve the same binary invariant. -/
theorem clock_related (R : α → β → Prop) (latency : Nat) (fill₁ : α) (fill₂ : β)
    (input₁ : Stream α) (input₂ : Stream β) (hfill : R fill₁ fill₂)
    (hin : ∀ t, R (input₁ t) (input₂ t)) (t : Nat) :
    R (clock latency fill₁ input₁ t) (clock latency fill₂ input₂ t) := by
  exact enabled_related R latency fill₁ fill₂ (fun _ => true) input₁ input₂ hfill hin t

/-- A present ghost identifies the exact source event even when payloads repeat. -/
def Carries (samples : Stream α) (origin : Option Nat) (value : α) : Prop :=
  ∀ s, origin = some s → value = samples s

/-- The source's complete three-stage machines preserve the origin/value relation
for arbitrary stalls and arbitrary, possibly unrelated, startup fill values. -/
theorem run_compose_relation (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α) (t : Nat) :
    Carries (fun s => op (input s))
      (run pipelineLatency arithmeticLatency (none : Option Nat) enable (fun s => some s) t)
      (compose pipelineLatency arithmeticLatency inputFill outputFill op enable input t) := by
  have hfront : ∀ k,
      Carries input
        (clock pipelineLatency (none : Option Nat) (fun s => some s) k)
        (clock pipelineLatency inputFill input k) := by
    intro k
    apply clock_related (Carries input) pipelineLatency none inputFill
      (fun s => some s) input
    · intro s hs
      cases hs
    · intro j s hs
      have hjs : j = s := Option.some.inj hs
      subst s
      rfl
  have hop : ∀ k,
      Carries (fun s => op (input s))
        (clock pipelineLatency (none : Option Nat) (fun s => some s) k)
        (op (clock pipelineLatency inputFill input k)) := by
    intro k s hs
    rw [hfront k s hs]
  have hmiddle : ∀ k,
      Carries (fun s => op (input s))
        (enabled arithmeticLatency (none : Option Nat) enable
          (clock pipelineLatency none (fun s => some s)) k)
        (enabled arithmeticLatency outputFill enable
          (fun j => op (clock pipelineLatency inputFill input j)) k) := by
    intro k
    apply enabled_related (Carries (fun s => op (input s))) arithmeticLatency
      none outputFill enable _ _
    · intro s hs
      cases hs
    · exact hop
  exact clock_related (Carries (fun s => op (input s))) pipelineLatency none outputFill
    _ _ (by intro s hs; cases hs) hmiddle t

/-- A present output ghost certifies the exact data result under every enable history. -/
theorem run_compose_origin (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α) (t s : Nat)
    (horigin : run pipelineLatency arithmeticLatency (none : Option Nat) enable
      (fun j => some j) t = some s) :
    compose pipelineLatency arithmeticLatency inputFill outputFill op enable input t =
      op (input s) := by
  exact run_compose_relation pipelineLatency arithmeticLatency inputFill outputFill op
    enable input t s horigin

/-- An admitted input-pipeline result is delivered after the specified arithmetic
services and the final ordinary clock pipeline. `Service` mentions only enables. -/
theorem compose_service_delivery (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α) (s t : Nat)
    (hservice : Service enable (s + pipelineLatency) arithmeticLatency t) :
    compose pipelineLatency arithmeticLatency inputFill outputFill op enable input
      (t + pipelineLatency) = op (input s) := by
  calc
    compose pipelineLatency arithmeticLatency inputFill outputFill op enable input
        (t + pipelineLatency) =
        enabled arithmeticLatency outputFill enable
          (fun j => op (clock pipelineLatency inputFill input j)) t := by
      unfold compose
      rw [clock_correct]
      simp [clockSpec]
    _ = op (clock pipelineLatency inputFill input (s + pipelineLatency)) :=
      service_delivery arithmeticLatency outputFill enable _ (s + pipelineLatency) t hservice
    _ = op (input s) := by
      rw [clock_correct]
      simp [clockSpec]

/-- The same input-side service condition delivers the precise event identity. -/
theorem run_service_delivery (pipelineLatency arithmeticLatency : Nat)
    (enable : Stream Bool) (s t : Nat)
    (hservice : Service enable (s + pipelineLatency) arithmeticLatency t) :
    run pipelineLatency arithmeticLatency (none : Option Nat) enable (fun j => some j)
      (t + pipelineLatency) = some s := by
  exact compose_service_delivery pipelineLatency arithmeticLatency none none id enable
    (fun j => some j) s t hservice

/-- A service witness refers to an actual input-pipeline admission clock. -/
theorem service_origin_admitted (pipelineLatency arithmeticLatency : Nat)
    (enable : Stream Bool) (s t : Nat)
    (hservice : Service enable (s + pipelineLatency) arithmeticLatency t) :
    s + pipelineLatency < t ∧ enable (s + pipelineLatency) = true := by
  exact service_admitted enable (s + pipelineLatency) arithmeticLatency t hservice

/-- With zero arithmetic registers, enable has no effect and every source event
is delivered through the two clock pipelines, for arbitrary enable histories. -/
theorem compose_zero_arithmetic_delivery (pipelineLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α) (s : Nat) :
    compose pipelineLatency 0 inputFill outputFill op enable input
      (s + 2 * pipelineLatency) = op (input s) := by
  have h₁ : pipelineLatency ≤ s + 2 * pipelineLatency := by omega
  have h₂ : pipelineLatency ≤ s + 2 * pipelineLatency - pipelineLatency := by omega
  have hsub : s + 2 * pipelineLatency - pipelineLatency - pipelineLatency = s := by omega
  unfold compose
  rw [clock_correct]
  simp only [clockSpec, h₁, ↓reduceIte]
  rw [enabled_zero, clock_correct]
  simp only [clockSpec, h₂, ↓reduceIte, hsub]

/-- Zero arithmetic latency also preserves every event's identity, regardless of CE. -/
theorem run_zero_arithmetic_delivery (pipelineLatency : Nat)
    (enable : Stream Bool) (s : Nat) :
    run pipelineLatency 0 (none : Option Nat) enable (fun j => some j)
      (s + 2 * pipelineLatency) = some s := by
  exact compose_zero_arithmetic_delivery pipelineLatency none none id enable
    (fun j => some j) s

/-- Complete zero/positive-latency progress partition. Only a positive arithmetic
pipeline needs an enabled-service premise; the zero case delivers unconditionally. -/
theorem eventual_origin_delivery (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α) (s : Nat)
    (hservice : 0 < arithmeticLatency →
      ∃ t, Service enable (s + pipelineLatency) arithmeticLatency t) :
    ∃ outTime,
      run pipelineLatency arithmeticLatency (none : Option Nat) enable (fun j => some j)
        outTime = some s ∧
      compose pipelineLatency arithmeticLatency inputFill outputFill op enable input
        outTime = op (input s) := by
  by_cases hl : arithmeticLatency = 0
  · subst arithmeticLatency
    exact ⟨s + 2 * pipelineLatency,
      run_zero_arithmetic_delivery pipelineLatency enable s,
      compose_zero_arithmetic_delivery pipelineLatency inputFill outputFill op enable input s⟩
  · obtain ⟨t, ht⟩ := hservice (by omega)
    exact ⟨t + pipelineLatency,
      run_service_delivery pipelineLatency arithmeticLatency enable s t ht,
      compose_service_delivery pipelineLatency arithmeticLatency inputFill outputFill op
        enable input s t ht⟩

/-- No admitted event is lost when the input-side service condition promises enough
later enables. The guarantee jointly identifies the output event and its value;
there is no hypothesis about the data machine, its state, or its outputs. -/
theorem eventual_admitted_delivery (pipelineLatency arithmeticLatency : Nat)
    (inputFill : α) (outputFill : β) (op : α → β) (enable : Stream Bool)
    (input : Stream α)
    (hservice : ∀ s, enable (s + pipelineLatency) = true →
      ∃ t, Service enable (s + pipelineLatency) arithmeticLatency t)
    (s : Nat) (hadmitted : enable (s + pipelineLatency) = true) :
    ∃ outTime,
      run pipelineLatency arithmeticLatency (none : Option Nat) enable (fun j => some j)
        outTime = some s ∧
      compose pipelineLatency arithmeticLatency inputFill outputFill op enable input
        outTime = op (input s) := by
  obtain ⟨t, ht⟩ := hservice s hadmitted
  exact ⟨t + pipelineLatency,
    run_service_delivery pipelineLatency arithmeticLatency enable s t ht,
    compose_service_delivery pipelineLatency arithmeticLatency inputFill outputFill op
      enable input s t ht⟩

end Casper.BusAddsubFamily.History
