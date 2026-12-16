import CasperLean.Blocks.SquareTransposerArithmetic

/-!
# Accepted-event routing under arbitrary counter phases

The counter phase can change arbitrarily from one serviced barrel event to the
next. Every front delay still emits input event `k`, lane `q`, at barrel event
`k+q`; a reflected modular rotation chooses one output lane, and that lane's
back delay determines its output event. These theorems establish exact origin
recovery, bounded required service and absence of duplicated event identities.

No no-reset assumption occurs. A reset may change frame order, but each
individual serviced barrel stage remains a permutation. The physical-clock
service theorem separately connects these event coordinates to the runner.
-/

namespace Casper.Blocks.SquareTransposer

/-- Reflection/rotation determined by the actual phase at one barrel event.
This maps input lane to output lane and, by involution, output lane to input. -/
def routeLane (N phase lane : Nat) : Nat := negResidue N (lane + phase)

theorem routeLane_bounded {N : Nat} (hN : 0 < N) (phase lane : Nat) :
    routeLane N phase lane < N := by
  exact negResidue_lt hN

/-- Arbitrary (not necessarily reduced) phase, and every valid lane. -/
theorem routeLane_involution {N : Nat} (hN : 0 < N) (phase : Nat)
    {lane : Nat} (hlane : lane < N) :
    routeLane N phase (routeLane N phase lane) = lane := by
  have hz : (((negResidue N (lane + phase) + phase) % N) + lane) % N = 0 := by
    rw [Nat.mod_add_mod]
    have he : negResidue N (lane + phase) + phase + lane =
        (lane + phase) + negResidue N (lane + phase) := by omega
    rw [he]
    exact add_negResidue_mod hN (lane + phase)
  have h := negResidue_eq_of_sum_mod_zero hN
    (Nat.mod_lt (negResidue N (lane + phase) + phase) hN) hlane hz
  simpa only [routeLane, negResidue_mod] using h

theorem routeLane_injective {N : Nat} (hN : 0 < N) (phase : Nat)
    {q r : Nat} (hq : q < N) (hr : r < N)
    (heq : routeLane N phase q = routeLane N phase r) : q = r := by
  have h := congrArg (routeLane N phase) heq
  simpa only [routeLane_involution hN phase hq, routeLane_involution hN phase hr] using h

theorem routeLane_surjective {N : Nat} (hN : 0 < N) (phase : Nat)
    {q : Nat} (hq : q < N) :
    ∃ r, r < N ∧ routeLane N phase r = q :=
  ⟨routeLane N phase q, routeLane_bounded hN phase q, routeLane_involution hN phase hq⟩

/-- Input event k at lane q emerges from the front delay at event k+q. -/
def deliveredLane (N : Nat) (phase : Nat → Nat) (k q : Nat) : Nat :=
  routeLane N (phase (k + q)) q

/-- Required output-service event: front delay q, then back delay N-1-o. -/
def deliveredEvent (N : Nat) (phase : Nat → Nat) (k q : Nat) : Nat :=
  k + q + (N - 1 - deliveredLane N phase k q)

/-- Independent backwards address calculation at an output-service coordinate.
Startup underflow is totalized; delivery theorems prove the relevant subtractions
are exact and never rely on a truncated negative event number. -/
def routedSource (N : Nat) (phase : Nat → Nat) (j o : Nat) : Nat × Nat :=
  let b := barrelEvent N o j
  let q := routeLane N (phase b) o
  (b - q, q)

theorem deliveredLane_bounded {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (k q : Nat) : deliveredLane N phase k q < N :=
  routeLane_bounded hN (phase (k + q)) q

/-- The back delay is canceled exactly, including zero-delay last-lane cases. -/
theorem delivered_barrel_event (N : Nat) (phase : Nat → Nat) (k q : Nat) :
    barrelEvent N (deliveredLane N phase k q) (deliveredEvent N phase k q) = k + q := by
  simp only [barrelEvent, deliveredEvent, Nat.add_sub_cancel]

theorem delivered_source_lane {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (k : Nat) {q : Nat} (hq : q < N) :
    routeLane N
      (phase (barrelEvent N (deliveredLane N phase k q) (deliveredEvent N phase k q)))
      (deliveredLane N phase k q) = q := by
  rw [delivered_barrel_event]
  exact routeLane_involution hN (phase (k + q)) hq

theorem delivered_source_event {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (k : Nat) {q : Nat} (hq : q < N) :
    barrelEvent N (deliveredLane N phase k q) (deliveredEvent N phase k q) -
      routeLane N
        (phase (barrelEvent N (deliveredLane N phase k q) (deliveredEvent N phase k q)))
        (deliveredLane N phase k q) = k := by
  rw [delivered_source_lane hN phase k hq, delivered_barrel_event, Nat.add_sub_cancel]

/-- Both original event identity and lane identity are recovered exactly. -/
theorem routedSource_delivery {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (k : Nat) {q : Nat} (hq : q < N) :
    routedSource N phase (deliveredEvent N phase k q) (deliveredLane N phase k q) =
      (k, q) := by
  dsimp only [routedSource]
  rw [delivered_source_lane hN phase k hq, delivered_barrel_event, Nat.add_sub_cancel]

/-- Input-side event budget, independent of the reset/phase history. -/
theorem delivered_event_bounds {N : Nat} (_hN : 0 < N)
    (phase : Nat → Nat) (k : Nat) {q : Nat} (hq : q < N) :
    k ≤ deliveredEvent N phase k q ∧
      deliveredEvent N phase k q ≤ k + 2 * (N - 1) := by
  unfold deliveredEvent
  omega

/-- No two accepted source cells can be assigned the same output event/lane,
even if the counter phase changes at every event. -/
theorem delivered_coordinates_injective {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (k k' : Nat) {q q' : Nat} (hq : q < N) (hq' : q' < N)
    (heq :
      (deliveredEvent N phase k q, deliveredLane N phase k q) =
      (deliveredEvent N phase k' q', deliveredLane N phase k' q')) :
    k = k' ∧ q = q' := by
  have h := congrArg (fun p : Nat × Nat => routedSource N phase p.1 p.2) heq
  change routedSource N phase (deliveredEvent N phase k q) (deliveredLane N phase k q) =
    routedSource N phase (deliveredEvent N phase k' q') (deliveredLane N phase k' q') at h
  rw [routedSource_delivery hN phase k hq, routedSource_delivery hN phase k' hq'] at h
  exact Prod.mk.inj h

/-- Conversely, a nonstartup output address routes back to itself after its
source event is recovered. The bounds explicitly rule out natural subtraction
underflow; none is an assumption of payload behavior. -/
theorem delivery_of_routedSource {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (j : Nat) {o : Nat} (ho : o < N)
    (hback : N - 1 - o ≤ j)
    (hfront : routeLane N (phase (barrelEvent N o j)) o ≤ barrelEvent N o j) :
    (deliveredEvent N phase (routedSource N phase j o).1 (routedSource N phase j o).2,
      deliveredLane N phase (routedSource N phase j o).1 (routedSource N phase j o).2) =
      (j, o) := by
  let b := barrelEvent N o j
  let q := routeLane N (phase b) o
  have hfront' : q ≤ b := hfront
  have hsum : b - q + q = b := Nat.sub_add_cancel hfront'
  have hlane : deliveredLane N phase (b - q) q = o := by
    simp only [deliveredLane, hsum, q]
    exact routeLane_involution hN (phase b) ho
  have hevent : deliveredEvent N phase (b - q) q = j := by
    rw [deliveredEvent, hlane, hsum]
    dsimp [b, barrelEvent]
    omega
  change (deliveredEvent N phase (b - q) q, deliveredLane N phase (b - q) q) = (j, o)
  rw [hevent, hlane]

/-- Compact all-phase accepted-event routing contract for composition with
the physical-clock service scheduler. -/
theorem delivery_routing_contract {N : Nat} (hN : 0 < N)
    (phase : Nat → Nat) (k : Nat) {q : Nat} (hq : q < N) :
    deliveredLane N phase k q < N ∧
    k ≤ deliveredEvent N phase k q ∧
    deliveredEvent N phase k q ≤ k + 2 * (N - 1) ∧
    barrelEvent N (deliveredLane N phase k q) (deliveredEvent N phase k q) = k + q ∧
    routedSource N phase (deliveredEvent N phase k q) (deliveredLane N phase k q) = (k, q) := by
  have bounds := delivered_event_bounds hN phase k hq
  exact ⟨deliveredLane_bounded hN phase k q, bounds.1, bounds.2,
    delivered_barrel_event N phase k q, routedSource_delivery hN phase k hq⟩

end Casper.Blocks.SquareTransposer
