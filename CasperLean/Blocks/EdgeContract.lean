/- Complete contract for the fixed legacy edge block; pending independent acceptance. -/
import CasperLean.Blocks.Edge
import CasperLean.Blocks.EdgeWordArithmetic
import CasperLean.Blocks.EdgeDetectProofs
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The optional value on the sole public input, with missing ports or samples
represented by `none`, as in the existing public runner. -/
def edgeSample (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (ins[0]?.bind (·[t]?)).getD none

/-- Independent memory history: before the first clock, a zero carrying the
current input type; subsequently, exactly the preceding clock's input.
There is no hold-on-absence, enable or reset operation. -/
def edgeMemory (x : ℕ → Option TV) : ℕ → Option TV
  | 0 => (x 0).map fun v => {v with bits := 0}
  | t + 1 => x t

/-- Independent mathematical word contract. It uses integer XOR and a modulus,
not the logical primitive, a node stream, or either netlist interpreter.
All widths, metadata and raw natural bit representations are covered. -/
def EdgeContract (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  let past ← edgeMemory x t
  if now.ty = past.ty then
    some ⟨past.ty, (Nat.xor past.bits now.bits) % 2^past.ty.w⟩
  else none

/-- Source-interface contract: a sample differs from its adjacent predecessor.
At startup the repository delay convention supplies false. -/
def EdgeBoolContract (x : ℕ → Bool) (t : ℕ) : Bool :=
  decide (x t ≠ edgePrevious x t)

/-- Executable primitive streams, used only in the implementation proof. -/
def edgeRunInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 1) [])[0]?.getD (Array.replicate (T+1) none)

def edgeRunDelay (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.delay 1 false) [edgeRunInput ins T])[0]?.getD
    (Array.replicate (T+1) none)

def edgeRunOutput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.logical .xor 2 0)
    [edgeRunDelay ins T, edgeRunInput ins T])[0]?.getD (Array.replicate (T+1) none)

private def edgeTable (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[edgeRunInput ins T], some #[edgeRunDelay ins T],
    some #[edgeRunOutput ins T], some #[edgeRunOutput ins T]]

private theorem edge_scan (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan edge ins T (Array.replicate 4 none) = (edgeTable ins T, true) := by
  rw [runScan_eq_foldl]
  simp [edge, runStep, runInputs, runPrim, runDrivers, Netlist.driver,
    Prim.arity, List.findIdx?_cons, List.range_succ, runBlockStreams,
    Prim.stateful, Prim.latency, edgeRunInput, edgeRunDelay, edgeRunOutput, edgeTable,
    show (Array.replicate 4 none : RunState) = #[none, none, none, none] from rfl]

private theorem edge_schedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule edge ins T = edgeTable ins T := by
  let states := fun k => if k = 0 then Array.replicate 4 none else edgeTable ins T
  have h := runSchedule_of_scans edge ins T 1 states
    (by simp [edge]) (by simp [states, edge]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using edge_scan ins T)
    (by simp [states, edgeTable, edge]) (by
      intro i hi
      change i < 4 at hi
      interval_cases i <;> simp [states, edgeTable])
  simpa [states] using h

/-- Actual optimized scheduler execution, with no assumptions about inputs.
The complete table is calculated in one forward scan; no residual feedback
or externally assumed child contract is involved. -/
theorem edge_run (ins : Array (Array (Option TV))) (T : ℕ) :
    edge.run ins T = #[edgeRunOutput ins T] := by
  rw [run_eq_schedule, edge_schedule]
  simp [runCollect, edge, edgeTable, List.findIdx?_cons, List.range_succ]

theorem edge_input_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (edgeRunInput ins T)[t]?.getD none = edgeSample ins t := by
  simp [edgeRunInput, runBlockStreams, edgeSample, show t < T+1 by omega]

/-- Exact state/history bridge for every optional input. The model gates its
delay output on the current sample even after initialization. -/
theorem edge_delay_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (edgeRunDelay ins T)[t]?.getD none =
      (do let _ ← edgeSample ins t; edgeMemory (edgeSample ins) t) := by
  unfold edgeRunDelay
  rw [run_sample_default]
  cases t with
  | zero =>
    simp [runBlockStreams, edge_input_sample ins T 0 (by omega), edgeMemory]
    cases edgeSample ins 0 <;> rfl
  | succ t =>
    simp [runBlockStreams, show t+1 < T+1 by omega,
      edge_input_sample ins T (t+1) ht, edge_input_sample ins T t (by omega), edgeMemory]

theorem edge_output_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (edgeRunOutput ins T)[t]?.getD none = EdgeContract (edgeSample ins) t := by
  have hi := edge_input_sample ins T t ht
  have hd := edge_delay_sample ins T t ht
  unfold edgeRunOutput
  rw [run_sample_default]
  cases hn : edgeSample ins t with
  | none =>
    simp [runBlockStreams, Prim.stateful, Prim.latency, show t < T+1 by omega,
      hi, hd, hn, EdgeContract]
  | some now =>
    cases hp : edgeMemory (edgeSample ins) t with
    | none =>
      simp [runBlockStreams, Prim.stateful, Prim.latency, show t < T+1 by omega,
        hi, hd, hn, hp, EdgeContract]
    | some past =>
      simp [runBlockStreams, Prim.stateful, Prim.latency, show t < T+1 by omega,
        hi, hd, hn, hp, EdgeContract, edge_xor_eval]

/-- Complete family contract for the actual `Netlist.run`, including output
shape, optional absence, startup, all widths and every per-clock type change.
The only configuration is the fixed graph; `T` is an arbitrary inclusive horizon. -/
theorem edge_run_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    edge.run ins T =
      #[(List.range (T+1)).toArray.map (EdgeContract (edgeSample ins))] := by
  rw [edge_run]
  congr 2
  apply Array.ext
  · simp [edgeRunOutput, runBlockStreams, Prim.stateful, Prim.latency]
  · intro t ht ht'
    have hlt : t < T+1 := by simpa using ht'
    have h := edge_output_sample ins T t (by omega)
    rw [Array.getElem?_eq_getElem ht] at h
    simpa using h

/-- No source input is required outside the requested finite prefix. -/
theorem edge_run_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    ((edge.run ins T)[0]?.bind (·[t]?)).getD none =
      EdgeContract (edgeSample ins) t := by
  rw [edge_run_complete]
  simp [show t < T+1 by omega]

theorem edge_run_shape (ins : Array (Array (Option TV))) (T : ℕ) :
    (edge.run ins T).size = 1 ∧
      ((edge.run ins T)[0]?.getD #[]).size = T+1 := by
  simp [edge_run_complete]

/-- Exact library wrapper, for every (unused) fuel argument. -/
theorem edge_sem_complete (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (.ok edge) ins T =
      #[(List.range (T+1)).toArray.map (EdgeContract (edgeSample ins))] :=
  edge_run_complete ins T

/-- Complete contract through the public port/time API for arbitrary unbounded
optional input histories. All quantifiers are unconstrained; no StepContract
or child correctness hypothesis appears. -/
theorem edge_out_complete (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    edge.out inp fuel 1 t = EdgeContract (inp 1) t := by
  have hout : edge.out inp fuel 1 t =
      ((edge.run #[(List.range (t+1)).toArray.map (fun s => inp 1 s)] t)[0]?.bind
        (·[t]?)).getD none := by
    simp [Netlist.out, edge]
  rw [hout, edge_run_sample _ t t (Nat.le_refl t)]
  cases t with
  | zero => simp [EdgeContract, edgeMemory, edgeSample]
  | succ t =>
    simp [EdgeContract, edgeMemory, edgeSample, show t < t+1+1 by omega]

/-- Startup normalizes the current raw word to its stated width. -/
theorem edge_contract_startup (x : ℕ → Option TV) :
    EdgeContract x 0 = (x 0).map (fun v => {v with bits := v.bits % 2^v.ty.w}) := by
  cases h : x 0 <;> simp [EdgeContract, edgeMemory, h]

/-- Every later clock uses exactly its two adjacent input samples. -/
theorem edge_contract_succ (x : ℕ → Option TV) (t : ℕ) :
    EdgeContract x (t+1) = (do
      let now ← x (t+1)
      let past ← x t
      if now.ty = past.ty then
        some ⟨past.ty, Nat.xor past.bits now.bits % 2^past.ty.w⟩ else none) := rfl

/-- Presence is characterized in both directions: the exact required two
samples exist and have the same entire type. This is not an implication that
assumes an output exists. -/
theorem edge_contract_presence (x : ℕ → Option TV) (t : ℕ) :
    (EdgeContract x t).isSome = true ↔
      ∃ now past, x t = some now ∧ edgeMemory x t = some past ∧ now.ty = past.ty := by
  cases hn : x t with
  | none => simp [EdgeContract, hn]
  | some now =>
    cases hp : edgeMemory x t with
    | none => simp [EdgeContract, hn, hp]
    | some past =>
      by_cases hty : now.ty = past.ty <;> simp [EdgeContract, hn, hp, hty]

/-- Every delivered word retains the current complete metadata and fits its
width. Arbitrary signedness, binary points and Boolean flags are included. -/
theorem edge_contract_metadata (x : ℕ → Option TV) (t : ℕ) (y : TV)
    (hy : EdgeContract x t = some y) :
    ∃ now, x t = some now ∧ y.ty = now.ty ∧ y.bits < 2^y.ty.w := by
  cases hn : x t with
  | none => simp [EdgeContract, hn] at hy
  | some now =>
    cases hp : edgeMemory x t with
    | none => simp [EdgeContract, hn, hp] at hy
    | some past =>
      by_cases hty : now.ty = past.ty
      · simp [EdgeContract, hn, hp, hty] at hy
        subst y
        exact ⟨now, rfl, hty.symm, edge_xor_width _ _ _⟩
      · simp [EdgeContract, hn, hp, hty] at hy

/-- A finite history determines its output independently of every future
sample and every other port. -/
theorem edge_contract_congr (x y : ℕ → Option TV) (t : ℕ)
    (h : ∀ u ≤ t, x u = y u) : EdgeContract x t = EdgeContract y t := by
  cases t with
  | zero => simp [edge_contract_startup, h 0 (by omega)]
  | succ t => simp [edge_contract_succ, h (t+1) (by omega), h t (by omega)]

/-- Prefix consistency of the actual runner, for arbitrary horizons and
optional histories. The two executions may differ after the observed clock. -/
theorem edge_run_prefix (ins other : Array (Array (Option TV))) (T U t : ℕ)
    (ht : t ≤ T) (hu : t ≤ U)
    (hx : ∀ s ≤ t, edgeSample ins s = edgeSample other s) :
    ((edge.run ins T)[0]?.bind (·[t]?)).getD none =
      ((edge.run other U)[0]?.bind (·[t]?)).getD none := by
  rw [edge_run_sample ins T t ht, edge_run_sample other U t hu]
  exact edge_contract_congr _ _ t hx

/-- The independent word statement reduces to adjacent Boolean inequality,
including the exact startup result. -/
theorem edge_contract_bool (x : ℕ → Bool) (t : ℕ) :
    EdgeContract (fun u => some (edgeBit (x u))) t =
      some (edgeBit (EdgeBoolContract x t)) := by
  cases t with
  | zero =>
    cases h : x 0 <;>
      simp [EdgeContract, edgeMemory, EdgeBoolContract, edgePrevious, edgeBit, h]
  | succ t =>
    cases hn : x (t+1) <;> cases hp : x t <;>
      simp [EdgeContract, edgeMemory, EdgeBoolContract, edgePrevious, edgeBit, hn, hp]

/-- Complete source-interface behavior for every Boolean history at every
clock, with arbitrary finite runner horizons and no future-input premise. -/
theorem edge_bool_complete (ins : Array (Array (Option TV))) (T t : ℕ)
    (x : ℕ → Bool) (ht : t ≤ T)
    (hx : ∀ u ≤ T, edgeSample ins u = some (edgeBit (x u))) :
    ((edge.run ins T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit (EdgeBoolContract x t)) := by
  rw [edge_run_sample ins T t ht]
  rw [edge_contract_congr (edgeSample ins) (fun u => some (edgeBit (x u))) t
    (fun u hu => hx u (by omega))]
  exact edge_contract_bool x t

/-- Unbounded operation through the existing public runner. The only
environmental assumption supplies the declared Boolean input on port 1. -/
theorem edge_out_bool (inp : ℕ → ℕ → Option TV) (x : ℕ → Bool)
    (hx : ∀ t, inp 1 t = some (edgeBit (x t))) (fuel t : ℕ) :
    edge.out inp fuel 1 t = some (edgeBit (EdgeBoolContract x t)) := by
  rw [edge_out_complete]
  rw [show inp 1 = (fun u => some (edgeBit (x u))) from funext hx]
  exact edge_contract_bool x t

/-- The actual scheduled delay slot realizes the independent memory history.
This discharges state composition inside the implementation, not a hypothesis. -/
theorem edge_state_complete (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    ((runSchedule edge ins T)[1]?.join.bind (fun a => a[0]?.bind (·[t]?))).getD none =
      (do let _ ← edgeSample ins t; edgeMemory (edgeSample ins) t) := by
  rw [edge_schedule]
  simpa [edgeTable] using edge_delay_sample ins T t ht

/-- The memory before tick `t+1` is exactly tick `t`'s sample. An absence is
not a stall and does not retain an older sample. -/
theorem edge_memory_step (x : ℕ → Option TV) (t : ℕ) :
    edgeMemory x (t+1) = x t := rfl

/-- Every tick is productive on a present legal Boolean stream, even startup.
The conclusion also gives its width, metadata and canonical value. -/
theorem edge_productive (x : ℕ → Bool) (fuel t : ℕ) :
    ∃ y, edge.out (fun _ u => some (edgeBit (x u))) fuel 1 t = some y ∧
      y.ty = { w := 1, bool := true } ∧ y.bits < 2 := by
  refine ⟨edgeBit (EdgeBoolContract x t), edge_out_bool _ x (by intro; rfl) fuel t, rfl, ?_⟩
  cases EdgeBoolContract x t <;> decide

/-- Exact clock identity of each reported transition. Both rising and falling
edges are included, at the current clock without an extra output register. -/
theorem edge_event_iff (x : ℕ → Bool) (fuel t : ℕ) :
    edge.out (fun _ u => some (edgeBit (x u))) fuel 1 (t+1) = some (edgeBit true) ↔
      x (t+1) ≠ x t := by
  rw [edge_out_bool _ x (by intro; rfl)]
  cases hn : x (t+1) <;> cases hp : x t <;>
    simp [EdgeBoolContract, edgePrevious, edgeBit, hn, hp]

/-- Observable event identities are clock indices, not Boolean payloads. -/
def edgeOutputEvents (x : ℕ → Bool) (fuel N : ℕ) : List ℕ :=
  (List.range N).filter (fun t => decide
    (edge.out (fun _ u => some (edgeBit (x u))) fuel 1 t = some (edgeBit true)))

/-- Equality of event-index lists proves absence of loss, duplication and
reordering even when all event payloads equal true. Clock zero uses the modeled
false predecessor and is included exactly when its input is true. -/
theorem edge_event_indices (x : ℕ → Bool) (fuel N : ℕ) :
    edgeOutputEvents x fuel N = (List.range N).filter (EdgeBoolContract x) := by
  unfold edgeOutputEvents
  apply List.filter_congr
  intro t ht
  rw [edge_out_bool _ x (by intro; rfl)]
  cases EdgeBoolContract x t <;> decide

theorem edge_event_membership (x : ℕ → Bool) (fuel N t : ℕ) :
    t ∈ edgeOutputEvents x fuel N ↔ t < N ∧ x t ≠ edgePrevious x t := by
  rw [edge_event_indices]
  simp [EdgeBoolContract]

theorem edge_event_nodup (x : ℕ → Bool) (fuel N : ℕ) :
    (edgeOutputEvents x fuel N).Nodup := by
  rw [edge_event_indices]
  exact List.Nodup.filter _ List.nodup_range

/-- Event identities are delivered in strictly increasing source-clock order. -/
theorem edge_event_order (x : ℕ → Bool) (fuel N : ℕ) :
    (edgeOutputEvents x fuel N).Pairwise (· < ·) := by
  rw [edge_event_indices]
  exact List.Pairwise.filter _ List.pairwise_lt_range

/-- Every positive-width type has a nonzero legal productive transition;
this includes both arithmetic tags and every binary-point value. -/
theorem edge_positive_width_witness (ty : Ty) (hw : 0 < ty.w) :
    EdgeContract (fun t => some ⟨ty, if t = 0 then 0 else 1⟩) 1 = some ⟨ty, 1⟩ := by
  simp [EdgeContract, edgeMemory, Nat.one_mod_two_pow hw]

/-- A zero-width typed stream is a supported degenerate model extension. -/
theorem edge_zero_width (ty : Ty) (hw : ty.w = 0) (a b : ℕ) :
    EdgeContract (fun t => some ⟨ty, if t = 0 then a else b⟩) 1 = some ⟨ty, 0⟩ := by
  simp [EdgeContract, edgeMemory, hw, Nat.mod_one]

/-- Recursive evaluation reaches the same independent contract when its
explicit depth budget reaches the four-node drawing. Optional histories and
metadata changes are unrestricted, just as in the public runner theorem. -/
theorem edge_eval_complete (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (hf : 4 ≤ fuel) :
    edge.eval inp fuel t .out 1 = EdgeContract (inp 1) t := by
  obtain ⟨g, rfl⟩ : ∃ g, fuel = g+4 := ⟨fuel-4, by omega⟩
  have hin : ∀ f s, edge.eval inp (f+1) s .inp 1 = inp 1 s := by
    intro f s
    rw [edge.eval_inport inp (n := 1) (by simp [edge, Netlist.prim])]
  have hd : edge.eval inp (g+2) t .delay 1 =
      (do let _ ← inp 1 t; edgeMemory (inp 1) t) := by
    rw [edge.eval_delay inp (L := 1) (r := false) (s := .inp) (q := 1) (sp := 1)
      (by simp [edge, Netlist.prim]) (by simp [edge, Netlist.driver]), hin]
    cases t with
    | zero => cases h : inp 1 0 <;> simp [edgeMemory, h]
    | succ t => simp [hin, edgeMemory]
  rw [edge.eval_outport inp (n := 1) (s := .logical) (q := 1) (sp := 1)
    (by simp [edge, Netlist.prim]) (by simp [edge, Netlist.driver])]
  rw [edge.eval_binary0 inp (p := .logical .xor 2 0)
    (s₁ := .delay) (q₁ := 1) (s₂ := .inp) (q₂ := 1) (sp := 1)
    (by simp [edge, Netlist.prim]) (by simp [edge, Netlist.driver])
    (by simp [edge, Netlist.driver]) rfl rfl rfl rfl (by intro k h; cases h), hd, hin]
  cases hn : inp 1 t with
  | none => simp [EdgeContract, hn]
  | some now =>
    cases hp : edgeMemory (inp 1) t <;> simp [EdgeContract, hn, hp, edge_xor_eval]

/-- The required interpreter bridge is proved for this circuit; it is not
imported from an assumed universal runner/evaluator equivalence. -/
theorem edge_run_eq_eval (inp : ℕ → ℕ → Option TV) (fuel evalFuel t : ℕ)
    (hf : 4 ≤ evalFuel) :
    edge.out inp fuel 1 t = edge.eval inp evalFuel t .out 1 := by
  rw [edge_out_complete, edge_eval_complete inp evalFuel t hf]

/-- No public output exists beyond the sole physical outport. Port numbering
is one-based; the inherited API's `0` alias is stated separately. -/
theorem edge_out_other_port (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) (hn : 2 ≤ n) :
    edge.out inp fuel n t = none := by
  simp [Netlist.out, edge_run_complete, show ¬ n-1 < 1 by omega]

/-- The generic public API uses saturated subtraction for port indices, so
port 0 aliases port 1. This is an API convention, not an extra hardware port. -/
theorem edge_out_port_zero (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    edge.out inp fuel 0 t = edge.out inp fuel 1 t := rfl

/-- An absent input port is an arbitrary-length absent output trace. T=0 is
one modeled cycle, not an empty horizon. -/
theorem edge_empty_input (T : ℕ) :
    edge.run #[] T = #[Array.replicate (T+1) none] := by
  rw [edge_run_complete]
  have h : EdgeContract (edgeSample #[]) = (fun _ => none) := by
    funext t
    simp [EdgeContract, edgeSample]
  rw [h]
  simp [Array.map_const']

/-- On a constant input, startup equals that input and every later tick is
present and low. This distinguishes comparison from level detection. -/
theorem edge_constant_history (b : Bool) (fuel t : ℕ) :
    edge.out (fun _ _ => some (edgeBit b)) fuel 1 0 = some (edgeBit b) ∧
    edge.out (fun _ _ => some (edgeBit b)) fuel 1 (t+1) = some (edgeBit false) := by
  constructor
  · rw [edge_out_bool _ (fun _ => b) (by intro; rfl)]
    cases b <;> simp [EdgeBoolContract, edgePrevious]
  · rw [edge_out_bool _ (fun _ => b) (by intro; rfl)]
    simp [EdgeBoolContract, edgePrevious]

/-- An unbounded legal productive witness: alternating input produces one
transition in every clock after startup, for every requested finite prefix. -/
theorem edge_alternating_history (fuel t : ℕ) :
    edge.out (fun _ u => some (edgeBit (decide (u % 2 = 1)))) fuel 1 (t+1) =
      some (edgeBit true) := by
  apply (edge_event_iff (fun u => decide (u % 2 = 1)) fuel t).mpr
  have h : (t+1)%2 ≠ t%2 := by omega
  cases ht : decide (t%2=1) <;> cases hs : decide ((t+1)%2=1) <;>
    simp_all
  all_goals omega

/-- A distinguishing source-interface trace: rise, sustained high, fall.
Its two transitions have different identities despite equal true payloads. -/
theorem edge_boundary_trace :
    edge.run #[#[some (edgeBit false), some (edgeBit true),
      some (edgeBit true), some (edgeBit false)]] 3 =
    #[#[some (edgeBit false), some (edgeBit true),
      some (edgeBit false), some (edgeBit true)]] := by
  rw [edge_run_complete]
  decide +kernel

/-- A missing sample is not a stall: it affects that clock and its immediate
successor, and two subsequent present samples restore normal output. -/
theorem edge_absence_trace :
    edge.run #[#[some (edgeBit false), none, some (edgeBit true),
      some (edgeBit false)]] 3 =
    #[#[some (edgeBit false), none, none, some (edgeBit true)]] := by
  rw [edge_run_complete]
  decide +kernel

/-- Metadata changes are rejected at the crossing only, not silently coerced
or latched as permanent failure. The general theorem covers all metadata. -/
theorem edge_metadata_trace :
    edge.run #[#[some (⟨{w := 2}, 0⟩ : TV),
      some (⟨{w := 2, arith := .signed}, 1⟩ : TV),
      some (⟨{w := 2, arith := .signed}, 0⟩ : TV)]] 2 =
    #[#[some (⟨{w := 2}, 0⟩ : TV), none,
      some (⟨{w := 2, arith := .signed}, 1⟩ : TV)]] := by
  rw [edge_run_complete]
  decide +kernel

/-- Fuel-zero recursive eval is deliberately not interchangeable with run. -/
theorem edge_fuel_boundary :
    edge.eval (fun _ _ => some (edgeBit true)) 0 0 .out 1 = none ∧
    edge.out (fun _ _ => some (edgeBit true)) 0 1 0 = some (edgeBit true) := by
  constructor
  · rfl
  · exact (edge_constant_history true 0 0).1

end Casper.Blocks

namespace Casper.Blocks.Edge.Simulink
open Casper.Simulink Casper.HW

def inputs (ty : Ty) : Ports := noSync (single ty)
def outputs (ty : Ty) : Ports := noSync (single ty)

def encode (ty : Ty) (x : Stream (inputs ty)) (port t : Nat) : Option TV :=
  if port = 1 then some ((x t).tv ()) else none

def decode (ty : Ty) (v : Option TV) : PortFrame (outputs ty) :=
  ⟨fun _ => Bridge.unpack ty v, false⟩

/-- The whole word is compared with its previous value, including at startup. -/
def block (ty : Ty) : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t => decode ty (edge.out (encode ty x) 0 1 t)⟩

theorem spec (ty : Ty) :
    Casper.Simulink.Spec (block ty) (fun x t =>
      decode ty (EdgeContract (fun k => some ((x k).tv ())) t)) := by
  intro x
  funext t
  exact congrArg (decode ty) (edge_out_complete (encode ty x) 0 t)

end Casper.Blocks.Edge.Simulink
