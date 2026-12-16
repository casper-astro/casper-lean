/- Event identity, timing, progress, and distinguishing witnesses for posedge.
   All execution claims use the public Netlist.run-backed out API. -/
import CasperLean.Blocks.PosedgeValues

namespace Casper.Blocks
open Casper.HW

/-- The documented Boolean input domain, supplied on physical input port 1.
Other port indices are immaterial because the graph has just that input. -/
def posedgeInput (x : ℕ → Bool) : ℕ → ℕ → Option TV :=
  fun _ t => some (edgeBit (x t))

/-- An input event is identified by its clock, including an initial high sample
against the model's virtual false predecessor. This does not inspect outputs. -/
def PosedgeRise (x : ℕ → Bool) (t : ℕ) : Prop :=
  x t = true ∧ (t = 0 ∨ x (t - 1) = false)

instance (x : ℕ → Bool) (t : ℕ) : Decidable (PosedgeRise x t) :=
  inferInstanceAs (Decidable (x t = true ∧ (t = 0 ∨ x (t - 1) = false)))

/-- Clock identities of observed pulses, computed from the executable output. -/
def posedgePulseTimes (x : ℕ → Bool) (fuel T : ℕ) : List ℕ :=
  (List.range (T + 1)).filter fun t =>
    decide (posedge.out (posedgeInput x) fuel 1 t = some (edgeBit true))

/-- Independent finite sequence of rising input-clock identities. -/
def posedgeRiseTimes (x : ℕ → Bool) (T : ℕ) : List ℕ :=
  (List.range (T + 1)).filter fun t => decide (PosedgeRise x t)

theorem posedge_bit_injective (a b : Bool) : edgeBit a = edgeBit b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem posedge_spec_event (x : ℕ → Bool) (t : ℕ) :
    posedgeSpec (x t) (posedgePrevious x t) = true ↔ PosedgeRise x t := by
  by_cases ht : t = 0
  · simp [posedgeSpec, posedgePrevious, PosedgeRise, ht]
  · simp [posedgeSpec, posedgePrevious, PosedgeRise, ht]

/-- Every clock produces a canonical Boolean result; no fairness or future
service hypothesis is needed on this always-clocked circuit. -/
theorem posedge_total_productive (x : ℕ → Bool) (fuel t : ℕ) :
    ∃ b : Bool, posedge.out (posedgeInput x) fuel 1 t = some (edgeBit b) := by
  exact ⟨_, posedge_out_boolean (posedgeInput x) x (by intro u; rfl) fuel t⟩

/-- Complete iff, including startup: each pulse is the rising event at exactly
that same clock. There is no payload-only identification or latency slack. -/
theorem posedge_event_iff (x : ℕ → Bool) (fuel t : ℕ) :
    posedge.out (posedgeInput x) fuel 1 t = some (edgeBit true) ↔ PosedgeRise x t := by
  rw [posedge_out_boolean (posedgeInput x) x (by intro u; rfl) fuel t]
  simp only [Option.some.injEq, posedge_bit_injective]
  exact posedge_spec_event x t

/-- Outside an input rising event the output is present and false. -/
theorem posedge_low_iff (x : ℕ → Bool) (fuel t : ℕ) :
    posedge.out (posedgeInput x) fuel 1 t = some (edgeBit false) ↔ ¬ PosedgeRise x t := by
  rw [posedge_out_boolean (posedgeInput x) x (by intro u; rfl) fuel t]
  rw [← posedge_spec_event x t]
  cases posedgeSpec (x t) (posedgePrevious x t) <;> decide

/-- All event identities in every finite prefix agree, as ordered lists.
Together with the absence of duplicate clocks this excludes loss, insertion,
duplication and reordering even though every pulse has the same payload. -/
theorem posedge_events_exact (x : ℕ → Bool) (fuel T : ℕ) :
    posedgePulseTimes x fuel T = posedgeRiseTimes x T := by
  simp only [posedgePulseTimes, posedgeRiseTimes, posedge_event_iff]

theorem posedge_pulse_mem (x : ℕ → Bool) (fuel T t : ℕ) :
    t ∈ posedgePulseTimes x fuel T ↔ t ≤ T ∧ PosedgeRise x t := by
  rw [posedge_events_exact]
  simp [posedgeRiseTimes, Nat.lt_succ_iff]

theorem posedge_events_nodup (x : ℕ → Bool) (fuel T : ℕ) :
    (posedgePulseTimes x fuel T).Nodup := by
  exact List.Pairwise.filter _ List.nodup_range

theorem posedge_events_ordered (x : ℕ → Bool) (fuel T : ℕ) :
    (posedgePulseTimes x fuel T).Pairwise (· < ·) := by
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- The exact number of output pulses equals the number of rising input events
in each arbitrary prefix, and a pulse cannot be deferred beyond that prefix. -/
theorem posedge_event_count (x : ℕ → Bool) (fuel T : ℕ) :
    (posedgePulseTimes x fuel T).length = (posedgeRiseTimes x T).length := by
  rw [posedge_events_exact]

/-- An input-side event condition guarantees immediate output delivery.
No output-production assumption is used in this progress result. -/
theorem posedge_immediate_delivery (x : ℕ → Bool) (fuel t : ℕ)
    (hrise : PosedgeRise x t) :
    ∃ delivered, delivered = t ∧
      posedge.out (posedgeInput x) fuel 1 delivered = some (edgeBit true) := by
  exact ⟨t, rfl, (posedge_event_iff x fuel t).2 hrise⟩

/-- Infinitely recurring input events give infinitely recurring output pulses;
the explicit input condition is satisfiable by the alternating witness below. -/
theorem posedge_unbounded_progress (x : ℕ → Bool) (fuel : ℕ)
    (hservice : ∀ N, ∃ t, N ≤ t ∧ PosedgeRise x t) :
    ∀ N, ∃ t, N ≤ t ∧
      posedge.out (posedgeInput x) fuel 1 t = some (edgeBit true) := by
  intro N
  obtain ⟨t, hN, ht⟩ := hservice N
  exact ⟨t, hN, (posedge_event_iff x fuel t).2 ht⟩

/-- An observed pulse has one-clock width on present Boolean input histories. -/
theorem posedge_no_consecutive_pulses (x : ℕ → Bool) (fuel t : ℕ)
    (h : posedge.out (posedgeInput x) fuel 1 t = some (edgeBit true)) :
    posedge.out (posedgeInput x) fuel 1 (t + 1) = some (edgeBit false) := by
  apply (posedge_low_iff x fuel (t + 1)).2
  have hx := ((posedge_event_iff x fuel t).1 h).1
  simp [PosedgeRise, hx]

/-- Public Boolean metadata and range, discharged for every clock. -/
theorem posedge_boolean_format (x : ℕ → Bool) (fuel t : ℕ) (y : TV)
    (hy : posedge.out (posedgeInput x) fuel 1 t = some y) :
    y.ty = ({ w := 1, bool := true } : Ty) ∧ y.bits < 2 := by
  rw [posedge_out_boolean (posedgeInput x) x (by intro u; rfl) fuel t] at hy
  cases hy
  cases posedgeSpec (x t) (posedgePrevious x t) <;> decide

/-- An isolated high input at any clock emits exactly that clock's event,
including clock zero. This parameterized witness distinguishes all latencies. -/
theorem posedge_isolated_witness (n fuel t : ℕ) :
    posedge.out (posedgeInput (fun u => decide (u = n))) fuel 1 t =
      some (edgeBit (decide (t = n))) := by
  rw [posedge_out_boolean (posedgeInput _) _ (by intro u; rfl) fuel t]
  by_cases ht : t = n
  · subst t
    by_cases hn : n = 0
    · simp [posedgeSpec, posedgePrevious, hn]
    · have hp : n - 1 ≠ n := by omega
      simp [posedgeSpec, posedgePrevious, hn, hp]
  · simp [posedgeSpec, ht]

/-- Sustained-high input causes just the model's startup pulse, not a pulse
every clock. Startup high is admitted; it is not removed by an initial-low axiom. -/
theorem posedge_sustained_high_witness (fuel t : ℕ) :
    posedge.out (posedgeInput (fun _ => true)) fuel 1 t =
      some (edgeBit (decide (t = 0))) := by
  rw [posedge_out_boolean (posedgeInput _) _ (by intro u; rfl) fuel t]
  by_cases ht : t = 0 <;> simp [posedgeSpec, posedgePrevious, ht]

/-- A one-clock high at zero followed by a falling edge does not create a
second pulse. This distinguishes rising from falling or both-edge detection. -/
theorem posedge_falling_witness (fuel : ℕ) :
    posedge.out (posedgeInput (fun u => decide (u = 0))) fuel 1 0 =
      some (edgeBit true) ∧
    posedge.out (posedgeInput (fun u => decide (u = 0))) fuel 1 1 =
      some (edgeBit false) := by
  constructor
  · exact posedge_isolated_witness 0 fuel 0
  · exact posedge_isolated_witness 0 fuel 1

/-- Alternating low/high input is a productive arbitrary-length legal history.
Every odd clock emits and every even clock is low, with no accumulated drift. -/
theorem posedge_alternating_witness (fuel t : ℕ) :
    posedge.out (posedgeInput (fun u => decide (u % 2 = 1))) fuel 1 t =
      some (edgeBit (decide (t % 2 = 1))) := by
  rw [posedge_out_boolean (posedgeInput _) _ (by intro u; rfl) fuel t]
  by_cases ht : t % 2 = 1
  · have hz : t ≠ 0 := by omega
    have hp : (t - 1) % 2 ≠ 1 := by omega
    simp [posedgeSpec, posedgePrevious, ht, hz, hp]
  · simp [posedgeSpec, ht]

theorem posedge_service_satisfiable :
    ∀ N, ∃ t, N ≤ t ∧ PosedgeRise (fun u => decide (u % 2 = 1)) t := by
  intro N
  refine ⟨2 * N + 1, by omega, ?_⟩
  simp [PosedgeRise]

/-- A gap is a missing clock value, not an enable that holds the last sample. -/
def posedgeGapInput : ℕ → ℕ → Option TV :=
  fun _ t => if t = 1 then none else some (edgeBit (decide (2 ≤ t)))

/-- The missing clock breaks both observations touching it. The first later
complete adjacent pair restores a present output without inventing an edge. -/
theorem posedge_optional_gap_witness (fuel : ℕ) :
    posedge.out posedgeGapInput fuel 1 1 = none ∧
    posedge.out posedgeGapInput fuel 1 2 = none ∧
    posedge.out posedgeGapInput fuel 1 3 = some (edgeBit false) := by
  simp only [posedge_out_word]
  decide

/-- Natural truncated subtraction is the precise noncanonical-word extension.
Normalizing an out-of-range predecessor before inversion would change it. -/
theorem posedge_noncanonical_witness :
    posedgeWordValue (edgeBit true) ⟨{ w := 1, bool := true }, 2⟩ = edgeBit false ∧
    posedgeWordValue (edgeBit true) ⟨{ w := 1, bool := true }, 2 % 2⟩ = edgeBit true := by
  decide

end Casper.Blocks
