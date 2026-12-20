import CasperLean.Blocks.SquareTransposerProgress
import CasperLean.Blocks.SquareTransposerRouting

/-!
# Delivery and event identity with arbitrary stalls and resynchronizations

The fairness condition enumerates input-side service only. Reset histories are
unrestricted. Every accepted source cell is delivered at an explicitly computed
valid output position after at most `2*(N-1)` more input-service events and the
barrel's `n` physical clocks. Frame order is a separate stronger property.
-/

namespace Casper.Blocks.SquareTransposer

def eventPhase (n : Nat) (enable reset : Nat → Bool) (clock : Nat → Nat)
    (event : Nat) : Nat :=
  negResidue (laneCount n) (epochCount enable reset (clock event))

def deliveryLane (n : Nat) (enable reset : Nat → Bool) (clock : Nat → Nat)
    (k : Nat) (q : Fin (laneCount n)) : Fin (laneCount n) :=
  ⟨deliveredLane (laneCount n) (eventPhase n enable reset clock) k q.val,
    deliveredLane_bounded (laneCount_pos n) _ k q.val⟩

def deliveryIndex (n : Nat) (enable reset : Nat → Bool) (clock : Nat → Nat)
    (k : Nat) (q : Fin (laneCount n)) : Nat :=
  deliveredEvent (laneCount n) (eventPhase n enable reset clock) k q.val

def deliveryClock (n : Nat) (enable reset : Nat → Bool) (clock : Nat → Nat)
    (k : Nat) (q : Fin (laneCount n)) : Nat :=
  clock (deliveryIndex n enable reset clock k q) + n

def controlledInput (enable reset : Nat → Bool) (data : Nat → Nat → α) : CircuitInput α :=
  { data := data, sync := reset, enable := enable }

/-- Every source identity has a real scheduled output, with arbitrary reset
phase changes. Hypotheses mention only legal input service, not output behavior. -/
theorem sourceOrigin_delivery {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (k : Nat) (q : Fin (laneCount n)) :
    sourceOrigin n true enable reset (deliveryClock n enable reset clock k q)
      (deliveryLane n enable reset clock k q).val = some (clock k, q.val) := by
  let N := laneCount n
  let phase := eventPhase n enable reset clock
  let o := deliveredLane N phase k q.val
  let j := deliveredEvent N phase k q.val
  have hback : N - 1 - o ≤ j := by
    dsimp [j, deliveredEvent, o]
    omega
  have hb : j - (N - 1 - o) = k + q.val :=
    delivered_barrel_event N phase k q.val
  have hq : negResidue N
      (o + negResidue N (epochCount enable reset (clock (k + q.val)))) = q.val := by
    change routeLane N (phase (k + q.val)) (routeLane N (phase (k + q.val)) q.val) = q.val
    exact routeLane_involution (laneCount_pos n) _ q.isLt
  have result := sourceOrigin_scheduled service reset hback hb hq (show q.val ≤ k + q.val by omega)
  simpa only [Nat.add_sub_cancel, deliveryClock, deliveryIndex, deliveryLane,
    j, o, N, phase] using result

theorem sourceOrigin_delivery_continuous (n : Nat) (async : Bool) (reset : Nat → Bool)
    (k : Nat) (q : Fin (laneCount n)) :
    sourceOrigin n async (fun _ => true) reset
      (deliveryClock n (fun _ => true) reset (fun j => j) k q)
      (deliveryLane n (fun _ => true) reset (fun j => j) k q).val = some (k, q.val) := by
  let N := laneCount n
  let phase := eventPhase n (fun _ => true) reset (fun j => j)
  let o := deliveredLane N phase k q.val
  let j := deliveredEvent N phase k q.val
  have hback : N - 1 - o ≤ j := by dsimp [j, deliveredEvent, o]; omega
  have hb : j - (N - 1 - o) = k + q.val := delivered_barrel_event N phase k q.val
  have hq : negResidue N
      (o + negResidue N (epochCount (fun _ => true) reset (k + q.val))) = q.val := by
    change routeLane N (phase (k + q.val)) (routeLane N (phase (k + q.val)) q.val) = q.val
    exact routeLane_involution (laneCount_pos n) _ q.isLt
  have result := sourceOrigin_continuous_reset async reset hback hb hq
    (show q.val ≤ k + q.val by omega)
  simpa only [Nat.add_sub_cancel, deliveryClock, deliveryIndex, deliveryLane,
    j, o, N, phase] using result

theorem delivery_service_bound (n : Nat) (enable reset : Nat → Bool)
    (clock : Nat → Nat) (k : Nat) (q : Fin (laneCount n)) :
    k ≤ deliveryIndex n enable reset clock k q ∧
      deliveryIndex n enable reset clock k q ≤ k + 2 * (laneCount n - 1) :=
  delivered_event_bounds (laneCount_pos n) _ k q.isLt

/-- Actual executable delivery: exact payload, exact lane/time and valid=true.
The source cell is tagged by its original physical clock, not only its value. -/
theorem runAt_arbitrary_delivery {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (initial : α) (data : Nat → Nat → α) (k : Nat) (q : Fin (laneCount n)) :
    let time := deliveryClock n enable reset clock k q
    let lane := deliveryLane n enable reset clock k q
    (runAt n true initial (controlledInput enable reset data) time).data lane = data (clock k) q.val ∧
    (runAt n true initial (controlledInput enable reset data) time).valid = some true ∧
    k ≤ deliveryIndex n enable reset clock k q ∧
    deliveryIndex n enable reset clock k q ≤ k + 2 * (laneCount n - 1) := by
  dsimp only
  have hd :
      (runAt n true initial (controlledInput enable reset data)
        (deliveryClock n enable reset clock k q)).data (deliveryLane n enable reset clock k q) =
        data (clock k) q.val := by
    rw [runAt_data_history]
    change ((sourceOrigin n true enable reset (deliveryClock n enable reset clock k q)
      (deliveryLane n enable reset clock k q).val).map (fun p => data p.1 p.2)).getD initial = _
    rw [sourceOrigin_delivery service reset k q]
    rfl
  have hv :
      (runAt n true initial (controlledInput enable reset data)
        (deliveryClock n enable reset clock k q)).valid = some true := by
    rw [runAt_valid_history]
    change some (outputService n enable (clock (deliveryIndex n enable reset clock k q) + n)) = some true
    simp [outputService, show ¬ clock (deliveryIndex n enable reset clock k q) + n < n by omega,
      service.active]
  exact ⟨hd, hv, delivery_service_bound n enable reset clock k q⟩

/-- Synchronous operation, and its asynchronous full-rate specialization,
also preserve and deliver every accepted event under arbitrary resync. -/
theorem runAt_continuous_arbitrary_delivery (n : Nat) (async : Bool)
    (reset : Nat → Bool) (initial : α) (data : Nat → Nat → α)
    (k : Nat) (q : Fin (laneCount n)) :
    let time := deliveryClock n (fun _ => true) reset (fun j => j) k q
    let lane := deliveryLane n (fun _ => true) reset (fun j => j) k q
    (runAt n async initial (controlledInput (fun _ => true) reset data) time).data lane = data k q.val ∧
    (runAt n async initial (controlledInput (fun _ => true) reset data) time).valid =
      (if async then some true else none) := by
  dsimp only
  constructor
  · rw [runAt_data_history]
    have he : inputService async (controlledInput (fun _ => true) reset data) = fun _ => true := by
      cases async <;> rfl
    rw [he]
    change ((sourceOrigin n async (fun _ => true) reset
      (deliveryClock n (fun _ => true) reset (fun j => j) k q)
      (deliveryLane n (fun _ => true) reset (fun j => j) k q).val).map
        (fun p => data p.1 p.2)).getD initial = _
    rw [sourceOrigin_delivery_continuous]
    rfl
  · rw [runAt_valid_history]
    cases async <;> simp [inputService, controlledInput, outputService, deliveryClock]

/-- No two accepted source cells collide at the scheduled physical output
time/lane, regardless of repeated data, arbitrary gaps or reset history. -/
theorem delivery_coordinates_unique {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (k k' : Nat) (q q' : Fin (laneCount n))
    (h : (deliveryClock n enable reset clock k q, (deliveryLane n enable reset clock k q).val) =
      (deliveryClock n enable reset clock k' q', (deliveryLane n enable reset clock k' q').val)) :
    k = k' ∧ q = q' := by
  have ht := congrArg Prod.fst h
  have ho := congrArg Prod.snd h
  have hi : deliveryIndex n enable reset clock k q = deliveryIndex n enable reset clock k' q' := by
    apply service.injective
    exact Nat.add_right_cancel ht
  have hr := delivered_coordinates_injective (laneCount_pos n)
    (eventPhase n enable reset clock) k k' q.isLt q'.isLt (Prod.ext hi ho)
  exact ⟨hr.1, Fin.ext hr.2⟩

/-- Every positive configuration has useful, unbounded stalled operation even
when reset changes arbitrarily. This supplies an explicit nonvacuity witness. -/
theorem alternating_reset_delivery (n : Nat) (_hn : 0 < n) (reset : Nat → Bool)
    (k : Nat) (q : Fin (laneCount n)) :
    let time := deliveryClock n alternatingEnable reset (fun j => 2 * j) k q
    let lane := deliveryLane n alternatingEnable reset (fun j => 2 * j) k q
    (runAt n true none (controlledInput alternatingEnable reset (fun t r => some (t, r))) time).data lane =
      some (2 * k, q.val) ∧
    (runAt n true none (controlledInput alternatingEnable reset (fun t r => some (t, r))) time).valid = some true ∧
    k ≤ deliveryIndex n alternatingEnable reset (fun j => 2 * j) k q ∧
    deliveryIndex n alternatingEnable reset (fun j => 2 * j) k q ≤ k + 2 * (laneCount n - 1) :=
  runAt_arbitrary_delivery alternating_service_enumeration reset none (fun t r => some (t, r)) k q

/-- Every sync sample on an accepted input event reaches sync_out after N-1
further service events and n physical barrel clocks, even amid other resets. -/
theorem runAt_sync_serviced {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (initial : α) (data : Nat → Nat → α) (k : Nat) :
    (runAt n true initial (controlledInput enable reset data)
      (clock (k + (laneCount n - 1)) + n)).sync = reset (clock k) := by
  rw [runAt_sync_history]
  have gate : backService n true enable (clock (k + (laneCount n - 1)) + n) = true := by
    simp [backService, outputService, service.active]
  change (backService n true enable (clock (k + (laneCount n - 1)) + n) &&
    ((previousClock (laneCount n - 1) (outputService n enable)
    (clock (k + (laneCount n - 1)) + n)).map
    (fun b => if b < n then false else reset (b - n) && enable (b - n))).getD false) = _
  rw [gate, Bool.true_and, previousClock_outputService (by omega), Nat.add_sub_cancel,
    previousClock_at_service service (by omega)]
  simp [show ¬clock k + n < n by omega, service.active]

/-- Exact full-rate sync latency for both public control modes. -/
theorem runAt_sync_continuous (n : Nat) (async : Bool) (reset : Nat → Bool)
    (initial : α) (data : Nat → Nat → α) (k : Nat) :
    (runAt n async initial (controlledInput (fun _ => true) reset data)
      (k + (laneCount n - 1) + n)).sync = reset k := by
  rw [runAt_sync_history]
  have he : inputService async (controlledInput (fun _ => true) reset data) = fun _ => true := by
    cases async <;> rfl
  rw [he]
  have gate : backService n async (fun _ => true) (k + (laneCount n - 1) + n) = true := by
    simp [backService, outputService]
  rw [contractSync, gate, Bool.true_and]
  change ((previousClock (laneCount n - 1) (backService n async (fun _ => true))
    (k + (laneCount n - 1) + n)).map
    (fun b => if b < n then false else reset (b - n) && true)).getD false = _
  rw [previousClock_back_continuous (by omega)]
  have ht : k + (laneCount n - 1) + n - (laneCount n - 1) = k + n := by omega
  rw [ht]
  simp [show ¬k + n < n by omega]

end Casper.Blocks.SquareTransposer
