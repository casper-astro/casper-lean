import CasperLean.Blocks.SquareTransposer

/-!
# Frame identity and productive operation of the executable circuit

These results bridge the independent event algebra to `runAt`. The history
refinement covers arbitrary stalls and resets; an intact frame additionally
requires the explicit no-resynchronization and input-service conditions below.
-/

namespace Casper.Blocks.SquareTransposer

theorem acceptedBefore_continuous (t : Nat) :
    acceptedBefore (fun _ => true) t = (List.range t).reverse := by
  simp [acceptedBefore]

theorem previousClock_continuous {d t : Nat} (hd : d ≤ t) :
    previousClock d (fun _ => true) t = some (t - d) := by
  by_cases hz : d = 0
  · simp [previousClock, hz]
  · have hi : d - 1 < (List.range t).length := by simp; omega
    have hj : t - 1 - (d - 1) < t := by omega
    simp only [previousClock, hz, ↓reduceIte, acceptedBefore_continuous]
    rw [List.getElem?_reverse hi, List.length_range, List.getElem?_range hj]
    congr 1
    omega

theorem acceptedBefore_outputService (n : Nat) (enable : Nat → Bool) (t : Nat) :
    acceptedBefore (outputService n enable) t =
      (acceptedBefore enable (t - n)).map (fun s => s + n) := by
  induction t with
  | zero => simp [acceptedBefore_zero]
  | succ t ih =>
    rw [acceptedBefore_succ, ih]
    by_cases ht : t < n
    · have hs : t + 1 - n = 0 := by omega
      have h0 : t - n = 0 := by omega
      simp [outputService, ht, hs, h0, acceptedBefore_zero]
    · have hs : t + 1 - n = (t - n) + 1 := by omega
      have he : t - n + n = t := by omega
      rw [hs, acceptedBefore_succ]
      cases hen : enable (t - n) <;> simp [outputService, ht, hen, he]

theorem previousClock_outputService {n t : Nat} (ht : n ≤ t)
    (enable : Nat → Bool) (d : Nat) :
    previousClock d (outputService n enable) t =
      (previousClock d enable (t - n)).map (fun s => s + n) := by
  by_cases hd : d = 0
  · simp only [previousClock, hd, ↓reduceIte, Option.map_some]
    congr 1
    omega
  · simp only [previousClock, hd, ↓reduceIte, acceptedBefore_outputService,
      List.getElem?_map]

theorem epochCount_continuous (t : Nat) :
    epochCount (fun _ => true) (fun _ => false) t = t := by
  rw [epochCount_no_reset, acceptedBefore_continuous]
  simp

theorem previousClock_back_continuous {n d t : Nat} (ht : n + d ≤ t)
    (async : Bool) :
    previousClock d (backService n async (fun _ => true)) t = some (t - d) := by
  cases async
  · exact previousClock_continuous (by omega)
  · change previousClock d (outputService n (fun _ => true)) t = _
    rw [previousClock_outputService (by omega), previousClock_continuous (by omega)]
    simp only [Option.map_some]
    congr 1
    omega

/-- Clock of output row `r` in frame `f`, under continuous service. -/
def frameClock (n f r : Nat) : Nat :=
  n + (laneCount n - 1) + f * laneCount n + r

/-- Exact input identity of each output cell, proved through both delay banks,
the clocked barrel, and the counter's independently counted input epoch. -/
theorem sourceOrigin_continuous {n o r : Nat}
    (ho : o < laneCount n) (hr : r < laneCount n) (async : Bool) (f : Nat) :
    sourceOrigin n async (fun _ => true) (fun _ => false) (frameClock n f r) o =
      some (f * laneCount n + o, r) := by
  have hN := laneCount_pos n
  have hd : n + (laneCount n - 1 - o) ≤ frameClock n f r := by
    unfold frameClock
    omega
  have hk : frameClock n f r - (laneCount n - 1 - o) =
      f * laneCount n + r + o + n := by
    unfold frameClock
    omega
  unfold sourceOrigin
  rw [previousClock_back_continuous hd]
  simp only [Option.bind_some]
  rw [hk]
  have hb : ¬ f * laneCount n + r + o + n < n := by omega
  simp only [hb, ↓reduceIte, Nat.add_sub_cancel, epochCount_continuous]
  have hl : negResidue (laneCount n)
      (o + negResidue (laneCount n) (f * laneCount n + r + o)) = r :=
    lineageLane_frame hN ho hr f
  rw [hl, previousClock_continuous (by omega)]
  simp only [Option.map_some]
  congr 2
  omega

/-- Useful continuous input, with unrestricted payloads and no resync. -/
def continuousInput (data : Nat → Nat → α) : CircuitInput α :=
  { data := data, sync := fun _ => false, enable := fun _ => true }

theorem inputService_continuous (async : Bool) (data : Nat → Nat → α) :
    inputService async (continuousInput data) = fun _ => true := by
  cases async <;> rfl

/-- Public runner matrix theorem, for all frames and all payloads. -/
theorem runAt_matrix (n : Nat) (async : Bool) (initial : α)
    (data : Nat → Nat → α) (f : Nat) (o r : Fin (laneCount n)) :
    (runAt n async initial (continuousInput data) (frameClock n f r.val)).data o =
      data (f * laneCount n + o.val) r.val := by
  rw [runAt_data_history, inputService_continuous]
  change ((sourceOrigin n async (fun _ => true) (fun _ => false)
    (frameClock n f r.val) o.val).map (fun p => data p.1 p.2)).getD initial = _
  rw [sourceOrigin_continuous o.isLt r.isLt async f]
  rfl

/-- An identity-bearing input witness for every populated size. Each cell is
tagged with its original physical clock and lane, independent of payload values. -/
theorem runAt_productive_witness (n : Nat) (_hn : 0 < n) (async : Bool)
    (f : Nat) (o r : Fin (laneCount n)) :
    (runAt n async none
      (continuousInput (fun s q => some (s, q))) (frameClock n f r.val)).data o =
      some (f * laneCount n + o.val, r.val) :=
  runAt_matrix n async none (fun s q => some (s, q)) f o r

/-- An input-side service enumeration. It identifies the actual accepted clock
of each input event and requires no output or implementation behavior. Arbitrary
finite gaps are permitted. Its infinite domain is the explicit service/fairness
condition for unbounded frame delivery. -/
structure ServiceEnumeration (enable : Nat → Bool) (clock : Nat → Nat) : Prop where
  active : ∀ k, enable (clock k) = true
  history : ∀ k, acceptedBefore enable (clock k) = ((List.range k).map clock).reverse

theorem ServiceEnumeration.count {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (k : Nat) :
    (acceptedBefore enable (clock k)).length = k := by
  rw [service.history]
  simp

theorem ServiceEnumeration.injective {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) {i j : Nat} (heq : clock i = clock j) : i = j := by
  have h := congrArg (fun t => (acceptedBefore enable t).length) heq
  simpa only [service.count] using h

theorem continuous_service_enumeration :
    ServiceEnumeration (fun _ => true) (fun k => k) := by
  constructor
  · intro k; rfl
  · intro k; simp [acceptedBefore_continuous]

/-- Any finite initial stall is compatible with a productive service history. -/
theorem initially_stalled_service_enumeration (delay : Nat) :
    ServiceEnumeration (outputService delay (fun _ => true)) (fun k => k + delay) := by
  constructor
  · intro k
    simp [outputService, show ¬ k + delay < delay by omega]
  · intro k
    rw [acceptedBefore_outputService, Nat.add_sub_cancel, acceptedBefore_continuous]
    simp only [List.map_reverse]

def alternatingEnable (t : Nat) : Bool := decide (t % 2 = 0)

/-- A nontrivial unbounded stalled witness: one accepted clock, then one stall. -/
theorem alternating_service_enumeration :
    ServiceEnumeration alternatingEnable (fun k => 2 * k) := by
  constructor
  · intro k
    simp [alternatingEnable]
  · intro k
    induction k with
    | zero => simp [acceptedBefore_zero]
    | succ k ih =>
      have hc : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hc, acceptedBefore_succ, acceptedBefore_succ, ih]
      simp [alternatingEnable, List.range_succ]

theorem previousClock_at_service {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) {d k : Nat} (hd : d ≤ k) :
    previousClock d enable (clock k) = some (clock (k - d)) := by
  by_cases hz : d = 0
  · simp [previousClock, hz]
  · have hi : d - 1 < ((List.range k).map clock).length := by simp; omega
    have hj : k - 1 - (d - 1) < k := by omega
    simp only [previousClock, hz, ↓reduceIte, service.history]
    rw [List.getElem?_reverse hi, List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some]
    congr 2
    omega

/-- Scheduled history with arbitrary resets. The hypotheses are only input
service and explicit index arithmetic: `b` is the earlier barrel event and
`q` is its selected original lane. No output-correctness hypothesis is used. -/
theorem sourceOrigin_scheduled {n o j b q : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (reset : Nat → Bool)
    (hback : laneCount n - 1 - o ≤ j)
    (hb : j - (laneCount n - 1 - o) = b)
    (hq : negResidue (laneCount n)
      (o + negResidue (laneCount n) (epochCount enable reset (clock b))) = q)
    (hfront : q ≤ b) :
    sourceOrigin n true enable reset (clock j + n) o = some (clock (b - q), q) := by
  unfold sourceOrigin
  change (previousClock (laneCount n - 1 - o) (outputService n enable) (clock j + n)).bind _ = _
  rw [previousClock_outputService (by omega), Nat.add_sub_cancel,
    previousClock_at_service service hback]
  simp only [Option.map_some, Option.bind_some]
  rw [hb]
  have hbn : ¬ clock b + n < n := by omega
  simp only [hbn, ↓reduceIte, Nat.add_sub_cancel]
  rw [hq, previousClock_at_service service hfront]
  rfl

/-- The same arbitrary-reset event equation under continuous service, for both
synchronous and asynchronous control wiring. -/
theorem sourceOrigin_continuous_reset {n o j b q : Nat}
    (async : Bool) (reset : Nat → Bool)
    (hback : laneCount n - 1 - o ≤ j)
    (hb : j - (laneCount n - 1 - o) = b)
    (hq : negResidue (laneCount n)
      (o + negResidue (laneCount n) (epochCount (fun _ => true) reset b)) = q)
    (hfront : q ≤ b) :
    sourceOrigin n async (fun _ => true) reset (j + n) o = some (b - q, q) := by
  unfold sourceOrigin
  rw [previousClock_back_continuous (by omega)]
  simp only [Option.bind_some]
  have ht : j + n - (laneCount n - 1 - o) = b + n := by omega
  rw [ht]
  have hbn : ¬ b + n < n := by omega
  simp only [hbn, ↓reduceIte, Nat.add_sub_cancel]
  rw [hq, previousClock_continuous hfront]
  rfl

/-- Exact transpose with arbitrary stalls. Input clocks are identified by
their actual service enumeration; the barrel adds `n` physical clocks, while
the two SLR banks use event counts. No resync is allowed within these frames. -/
theorem sourceOrigin_stalled {n o r : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock)
    (ho : o < laneCount n) (hr : r < laneCount n) (f : Nat) :
    sourceOrigin n true enable (fun _ => false)
      (clock (laneCount n - 1 + f * laneCount n + r) + n) o =
      some (clock (f * laneCount n + o), r) := by
  have hN := laneCount_pos n
  let j := laneCount n - 1 + f * laneCount n + r
  have hd : laneCount n - 1 - o ≤ j := by dsimp [j]; omega
  have hk : j - (laneCount n - 1 - o) = f * laneCount n + r + o :=
    barrelEvent_frame hN ho f
  unfold sourceOrigin
  change (previousClock (laneCount n - 1 - o) (outputService n enable) (clock j + n)).bind _ = _
  rw [previousClock_outputService (by omega), Nat.add_sub_cancel,
    previousClock_at_service service hd]
  simp only [Option.map_some, Option.bind_some]
  rw [hk]
  have hb : ¬ clock (f * laneCount n + r + o) + n < n := by omega
  simp only [hb, ↓reduceIte, Nat.add_sub_cancel, epochCount_no_reset, service.count]
  have hl : negResidue (laneCount n)
      (o + negResidue (laneCount n) (f * laneCount n + r + o)) = r :=
    lineageLane_frame hN ho hr f
  rw [hl, previousClock_at_service service (by omega)]
  simp only [Option.map_some]
  congr 3
  omega

def serviceInput (enable : Nat → Bool) (data : Nat → Nat → α) : CircuitInput α :=
  { data := data, sync := fun _ => false, enable := enable }

/-- Every frame is delivered, with exact original physical event identity,
under the explicit input-only service condition. -/
theorem runAt_stalled_matrix {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (initial : α)
    (data : Nat → Nat → α) (f : Nat) (o r : Fin (laneCount n)) :
    (runAt n true initial (serviceInput enable data)
      (clock (laneCount n - 1 + f * laneCount n + r.val) + n)).data o =
      data (clock (f * laneCount n + o.val)) r.val := by
  rw [runAt_data_history]
  change ((sourceOrigin n true enable (fun _ => false)
    (clock (laneCount n - 1 + f * laneCount n + r.val) + n) o.val).map
      (fun p => data p.1 p.2)).getD initial = _
  rw [sourceOrigin_stalled service o.isLt r.isLt f]
  rfl

theorem runAt_stalled_valid {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (initial : α)
    (data : Nat → Nat → α) (j : Nat) :
    (runAt n true initial (serviceInput enable data) (clock j + n)).valid = some true := by
  rw [runAt_valid_history]
  change some (outputService n enable (clock j + n)) = some true
  simp [outputService, show ¬clock j + n < n by omega, service.active]

/-- No loss: every accepted input-frame cell has a scheduled valid delivery. -/
theorem runAt_stalled_delivery {n : Nat} {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock) (initial : α)
    (data : Nat → Nat → α) (f : Nat) (o r : Fin (laneCount n)) :
    ∃ t, t = clock (laneCount n - 1 + f * laneCount n + r.val) + n ∧
      (runAt n true initial (serviceInput enable data) t).valid = some true ∧
      (runAt n true initial (serviceInput enable data) t).data o =
        data (clock (f * laneCount n + o.val)) r.val := by
  refine ⟨_, rfl, runAt_stalled_valid service initial data _, ?_⟩
  exact runAt_stalled_matrix service initial data f o r

/-- No duplication of event identities across the valid frame positions.
The premise compares source clock/lane tags, never ordinary payload equality. -/
theorem sourceOrigin_stalled_injective {n o₁ o₂ r₁ r₂ f₁ f₂ : Nat}
    {enable : Nat → Bool} {clock : Nat → Nat}
    (service : ServiceEnumeration enable clock)
    (ho₁ : o₁ < laneCount n) (ho₂ : o₂ < laneCount n)
    (hr₁ : r₁ < laneCount n) (hr₂ : r₂ < laneCount n)
    (heq :
      sourceOrigin n true enable (fun _ => false)
        (clock (laneCount n - 1 + f₁ * laneCount n + r₁) + n) o₁ =
      sourceOrigin n true enable (fun _ => false)
        (clock (laneCount n - 1 + f₂ * laneCount n + r₂) + n) o₂) :
    f₁ = f₂ ∧ o₁ = o₂ ∧ r₁ = r₂ := by
  rw [sourceOrigin_stalled service ho₁ hr₁ f₁,
    sourceOrigin_stalled service ho₂ hr₂ f₂] at heq
  have hp := Option.some.inj heq
  have hclock := congrArg Prod.fst hp
  have hr := congrArg Prod.snd hp
  have hi := service.injective hclock
  have horigin : (f₁ * laneCount n + o₁, r₁) = (f₂ * laneCount n + o₂, r₂) := by
    exact Prod.ext hi hr
  have hN := laneCount_pos n
  apply frame_origins_injective hN ho₁ ho₂ hr₁ hr₂
  rw [lineage_frame hN ho₁ hr₁ f₁, lineage_frame hN ho₂ hr₂ f₂]
  exact horigin

end Casper.Blocks.SquareTransposer
