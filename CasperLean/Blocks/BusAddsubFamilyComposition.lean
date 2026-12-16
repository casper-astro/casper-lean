import CasperLean.Blocks.BusAddsubFamilyCircuit
import CasperLean.Blocks.BusAddsubFamilyOrigin

/-!
Source-order composition of the lane register banks. The vector state is a
product of equal-latency registers with a shared free-running clock, not a packed arithmetic
operation. Projection below proves that each coordinate executes its own scalar
child. Commutation of packing with these registers is then a proved theorem.
-/
namespace Casper.BusAddsubFamily

def evalInputLane (c : Circuit) (lane : LaneNode)
    (input : Option Nat × Option Nat) : Option Nat := do
  let a ← input.1
  let b ← input.2
  evalLane c lane a b

def laneVector (c : Circuit) (input : Option Nat × Option Nat) : List (Option Nat) :=
  c.lanes.map fun lane => evalInputLane c lane input

def aggregateLanes (c : Circuit) (values : List (Option Nat)) : Option Nat :=
  (Packing.collect values).map (Packing.pack c.outWidths)

def laneZeros (c : Circuit) : List (Option Nat) := List.replicate c.lanes.length (some 0)

theorem aggregate_zero (c : Circuit) : aggregateLanes c (laneZeros c) = some 0 := by
  unfold aggregateLanes laneZeros
  rw [Packing.collect_replicate_zero]
  have hn : c.outWidths.length = c.lanes.length := by simp [Circuit.outWidths]
  rw [← hn]
  simp only [Option.map_some, Packing.pack_replicate_zero]

theorem aggregate_laneVector (c : Circuit) (input : Option Nat × Option Nat)
    (hn : c.lanes ≠ []) : aggregateLanes c (laneVector c input) = evalBus c input := by
  rcases input with ⟨a, b⟩
  cases a with
  | none =>
      cases hl : c.lanes with
      | nil => exact False.elim (hn hl)
      | cons lane rest => simp [aggregateLanes, laneVector, evalInputLane, evalBus, hl, Packing.collect]
  | some a =>
      cases b with
      | none =>
          cases hl : c.lanes with
          | nil => exact False.elim (hn hl)
          | cons lane rest => simp [aggregateLanes, laneVector, evalInputLane, evalBus, hl, Packing.collect]
      | some b =>
          change (Packing.collect (c.lanes.map fun lane => evalLane c lane a b)).map (Packing.pack c.outWidths) =
            (Packing.collect (c.lanes.map fun lane => evalLane c lane a b)).bind (fun words => some (Packing.pack c.outWidths words))
          cases Packing.collect (c.lanes.map fun lane => evalLane c lane a b) <;> rfl

/-- A and B really have independent ordinary clock pipelines. A product-valued
register is exactly their pairing, as proved by the transition-map law. -/
theorem paired_input_pipelines (c : Circuit) (i : Inputs) (t : Nat) :
    History.clock c.pipeline (some 0, some 0) (heldInput c i) t =
      (History.clock c.pipeline (some 0) (History.hold (some 0) (circuitEnable c i) i.a) t,
       History.clock c.pipeline (some 0) (History.hold (some 0) (circuitEnable c i) i.b) t) := by
  simp only [History.clock_correct, History.clockSpec]
  split
  · unfold heldInput History.hold
    split
    · rfl
    · apply Prod.ext
      · exact (History.enabled_map 1 (some 0, some 0) Prod.fst
          (circuitEnable c i) (circuitInput i) _).symm
      · exact (History.enabled_map 1 (some 0, some 0) Prod.snd
          (circuitEnable c i) (circuitInput i) _).symm
  · rfl

def laneRegisterState (c : Circuit) (i : Inputs) (t : Nat) :
    History.Registers (List (Option Nat)) c.latency :=
  History.state c.latency (laneZeros c) (fun _ => true)
    (fun s => laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t

def laneRegisterOutput (c : Circuit) (i : Inputs) (t : Nat) : List (Option Nat) :=
  History.enabled c.latency (laneZeros c) (fun _ => true)
    (fun s => laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t

theorem lane_register_state_history (c : Circuit) (i : Inputs) (t : Nat) (stage : Fin c.latency) :
    laneRegisterState c i t stage =
      ((History.eventTimes (fun _ => true) t).map fun s =>
        laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)).getD
        stage.val (laneZeros c) := History.state_history _ _ _ _ _ _

private theorem replicate_getD_at (n k : Nat) (x default : α) (h : k < n) :
    (List.replicate n x).getD k default = x := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => simpa [List.replicate_succ] using ih k (by omega)

private theorem map_getD_at (xs : List α) (f : α → β) (k : Nat) (x : α) (default : β)
    (h : xs[k]? = some x) : (xs.map f).getD k default = f x := by
  induction xs generalizing k with
  | nil => cases h
  | cons y ys ih =>
      cases k with
      | zero => cases h; rfl
      | succ k => exact ih k h

/-- Each actual vector coordinate is its own zero-initialized scalar AddSub
register bank, using the source's unconditional clock and independent operands. -/
theorem lane_register_projection (c : Circuit) (i : Inputs) (t k : Nat) (lane : LaneNode)
    (hk : k < c.lanes.length) (hl : c.lanes[k]? = some lane) :
    (laneRegisterOutput c i t).getD k none =
      History.enabled c.latency (some 0) (fun _ => true)
        (fun s => evalInputLane c lane
          (History.clock c.pipeline (some 0) (History.hold (some 0) (circuitEnable c i) i.a) s, History.clock c.pipeline (some 0) (History.hold (some 0) (circuitEnable c i) i.b) s)) t := by
  have hz : (laneZeros c).getD k none = some 0 := replicate_getD_at _ _ _ _ hk
  have hv : ∀ s, (laneVector c
      (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)).getD k none =
      evalInputLane c lane
        (History.clock c.pipeline (some 0) (History.hold (some 0) (circuitEnable c i) i.a) s, History.clock c.pipeline (some 0) (History.hold (some 0) (circuitEnable c i) i.b) s) := by
    intro s
    unfold laneVector
    rw [map_getD_at _ _ _ _ _ hl, paired_input_pipelines]
  simpa only [laneRegisterOutput, hz, hv] using
    (History.enabled_map c.latency (laneZeros c) (fun xs => xs.getD k none)
      (fun _ => true)
      (fun s => laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t).symm

theorem lane_register_count (c : Circuit) (i : Inputs) (t : Nat) :
    (laneRegisterOutput c i t).length = c.lanes.length := by
  apply History.enabled_preserves (fun xs : List (Option Nat) => xs.length = c.lanes.length)
  · simp [laneZeros]
  · intro s
    simp [laneVector]

/-- Source-order executable: input pipelines, independent scalar arithmetic,
the product of free-running lane banks, MSB-first output concatenation, output
pipeline, and the two ordinary-clock sidebands. -/
def runCircuit (c : Circuit) (i : Inputs) (t : Nat) : Outputs :=
  ⟨History.clock c.pipeline (some 0) (fun s => aggregateLanes c (laneRegisterOutput c i s)) t,
    if c.misc then History.misc (totalDelay c) (some 0) i.misc t else none,
    if c.async then some (History.dvalid (totalDelay c) i.enable t) else none⟩

/-- Packing commutes with the enabled bank because every lane has the same
enable and latency and packing the initial lane zeros gives packed zero. -/
theorem packing_commutes_registers (c : Circuit) (i : Inputs) (t : Nat) (hn : c.lanes ≠ []) :
    aggregateLanes c (laneRegisterOutput c i t) =
      History.enabled c.latency (some 0) (fun _ => true)
        (fun s => evalBus c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t := by
  simpa only [laneRegisterOutput, aggregate_zero, aggregate_laneVector c _ hn] using
    (History.enabled_map c.latency (laneZeros c) (aggregateLanes c) (fun _ => true)
      (fun s => laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t).symm

theorem runCircuit_eq_execute (c : Circuit) (i : Inputs) (t : Nat) (hn : c.lanes ≠ []) :
    runCircuit c i t = execute c i t := by
  simp only [runCircuit, execute, History.compose, packing_commutes_registers c i _ hn]

theorem runCircuit_contract (c : Circuit) (i : Inputs) (t : Nat) (hn : c.lanes ≠ []) :
    PublicContract c i t (runCircuit c i t) := by
  rw [runCircuit_eq_execute c i t hn]
  exact execute_contract c i t

theorem aggregate_bound (c : Circuit) (values : List (Option Nat)) (word : Nat)
    (h : aggregateLanes c values = some word) : word < 2 ^ c.outputWidth := by
  cases hc : Packing.collect values with
  | none => simp [aggregateLanes, hc] at h
  | some words =>
      simp [aggregateLanes, hc] at h
      subst word
      exact Packing.pack_bound _ _

/-- Every observed packed output has the declared total unsigned word width,
including startup and stalled samples. No input-range hypothesis is required. -/
theorem runCircuit_output_bound (c : Circuit) (i : Inputs) (t word : Nat)
    (h : (runCircuit c i t).data = some word) : word < 2 ^ c.outputWidth := by
  have hs : ∀ w, (runCircuit c i t).data = some w → w < 2 ^ c.outputWidth := by
    apply History.clock_preserves (fun x : Option Nat => ∀ w, x = some w → w < 2 ^ c.outputWidth)
    · intro w hw
      cases hw
      exact Nat.pow_pos (by decide)
    · intro s w hw
      exact aggregate_bound c _ w hw
  exact hs word h

theorem held_delivery (c : Circuit) (i : Inputs) (s : Nat) (hn : c.lanes ≠ []) :
    (runCircuit c i (s + (c.latency + 2*c.pipeline))).data = evalBus c (heldInput c i s) := by
  rw [runCircuit_eq_execute c i _ hn]
  exact History.compose_always_enabled_delivery _ _ _ _ _ _ _

theorem runCircuit_origin (c : Circuit) (i : Inputs) (t s : Nat) (hn : c.lanes ≠ [])
    (horigin : dataOrigin c i t = some s) :
    (runCircuit c i t).data = evalBus c (circuitInput i s) := by
  rw [dataOrigin, History.run_always_enabled, Nat.add_comm, History.clockSpec] at horigin
  split at horigin <;> try contradiction
  rename_i h
  have hd := held_delivery c i (t - (c.latency + 2*c.pipeline)) hn
  rw [Nat.sub_add_cancel h, heldInput, History.hold_origin _ _ _ _ _ horigin] at hd
  exact hd

/-- Valid pulses, misc and contributing event coincide even with arbitrary gaps. -/
theorem aligned_delivery (c : Circuit) (i : Inputs) (s : Nat) (hn : c.lanes ≠ [])
    (ha : circuitEnable c i s = true) :
    let t := s + (c.latency + 2 * c.pipeline)
    dataOrigin c i t = some s ∧
    (runCircuit c i t).data = evalBus c (circuitInput i s) ∧
    (runCircuit c i t).misc = (if c.misc then i.misc s else none) ∧
    (runCircuit c i t).valid = (if c.async then some true else none) := by
  have ho : dataOrigin c i (s + (c.latency + 2*c.pipeline)) = some s := by
    simp [data_origin_contract, ha]
  refine ⟨ho, runCircuit_origin _ _ _ _ hn ho, ?_, ?_⟩
  · simp [runCircuit, totalDelay, History.misc_correct, History.clockSpec]
  · cases he : c.async <;> simp [runCircuit, totalDelay, History.dvalid_correct, he]
    simpa [circuitEnable, he] using ha

theorem sideband_alignment (c : Circuit) (i : Inputs) (s : Nat) :
    let o := runCircuit c i (s + (c.latency + 2*c.pipeline))
    o.misc = (if c.misc then i.misc s else none) ∧
    o.valid = (if c.async then some (i.enable s) else none) := by
  simp [runCircuit, totalDelay, History.misc_correct, History.clockSpec, History.dvalid_correct]

theorem bubble_holds_data (c : Circuit) (i : Inputs) (s : Nat) (hn : c.lanes ≠ [])
    (ha : circuitEnable c i (s+1) = false) :
    (runCircuit c i (s+1 + (c.latency + 2*c.pipeline))).data =
      (runCircuit c i (s + (c.latency + 2*c.pipeline))).data := by
  rw [held_delivery _ _ _ hn, held_delivery _ _ _ hn, heldInput, History.bubble_repeats _ _ _ _ ha]

theorem runCircuit_eventual_delivery (c : Circuit) (i : Inputs) (s : Nat) (hn : c.lanes ≠ [])
    (ha : circuitEnable c i s = true) :
    ∃ t, dataOrigin c i t = some s ∧
      (runCircuit c i t).data = evalBus c (circuitInput i s) := by
  have h := aligned_delivery c i s hn ha
  exact ⟨_, h.1, h.2.1⟩

theorem runCircuit_continuous_delivery (c : Circuit) (i : Inputs) (s : Nat)
    (hn : c.lanes ≠ []) (he : circuitEnable c i = fun _ => true) :
    (runCircuit c i (s + (c.latency + 2 * c.pipeline))).data = evalBus c (circuitInput i s) :=
  (aligned_delivery c i s hn (by rw [he])).2.1

/-! Exact production equations for the resolved model. -/
theorem laneRegisterState_exact (c : Circuit) (i : Inputs) (t : Nat) :
    laneRegisterState c i t = (
      History.state c.latency (laneZeros c) (fun _ => true)
        (fun s => laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t) := rfl

theorem laneRegisterOutput_exact (c : Circuit) (i : Inputs) (t : Nat) :
    laneRegisterOutput c i t = (
      History.enabled c.latency (laneZeros c) (fun _ => true)
        (fun s => laneVector c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t) := rfl

theorem runCircuit_exact (c : Circuit) (i : Inputs) (t : Nat) :
    runCircuit c i t = (
      ⟨History.clock c.pipeline (some 0) (fun s => aggregateLanes c (laneRegisterOutput c i s)) t,
        if c.misc then History.misc (totalDelay c) (some 0) i.misc t else none,
        if c.async then some (History.dvalid (totalDelay c) i.enable t) else none⟩) := rfl


end Casper.BusAddsubFamily
