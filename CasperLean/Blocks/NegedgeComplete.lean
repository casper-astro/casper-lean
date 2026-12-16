/- Complete contract for the fixed m2025a negedge drawing, pending independent acceptance. -/
import CasperLean.Blocks.NegedgeModel
import CasperLean.Blocks.NegedgeWord
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Casper.Blocks.Negedge
open Casper.HW Casper.HW.Netlist

namespace Spec

/-- The public Boolean requirement, independently indexed by the contributing
input transition. Startup has no preceding high sample. -/
def falling (x : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t+1 => x t && !x (t+1)

/-- Complete optional-word extension. Absence and unequal metadata are explicit;
the initial delay word is zero in the current sample's type. -/
def sample (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  let past ← if t = 0 then some {now with bits := 0} else x (t-1)
  if past.ty = now.ty then some (word now past) else none

/-- The logical stored sample before cycle `t`; no enable or hold branch exists. -/
def memory (x : ℕ → Option TV) : ℕ → Option TV
  | 0 => none
  | t+1 => x t

theorem memory_initial (x : ℕ → Option TV) : memory x 0 = none := rfl

theorem memory_update (x : ℕ → Option TV) (t : ℕ) : memory x (t+1) = x t := rfl

/-- The delay's observable value includes the repository's current-sample gate. -/
def delayed (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  if t = 0 then some {now with bits := 0} else memory x t

theorem sample_startup (x : ℕ → Option TV) :
    sample x 0 = (x 0).map (fun now => {now with bits := 0}) := by
  cases hx : x 0 with
  | none => simp [sample, hx]
  | some now =>
    have hw : word now {now with bits := 0} = {now with bits := 0} :=
      congrArg (TV.mk now.ty) (word_zero_past now {now with bits := 0} rfl)
    simp [sample, hx, hw]

theorem sample_boolean (x : ℕ → Bool) (t : ℕ) :
    sample (fun u => some (edgeBit (x u))) t = some (edgeBit (falling x t)) := by
  cases t with
  | zero => rw [sample_startup]; cases x 0 <;> rfl
  | succ t =>
    simp only [sample, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
    cases h0 : x t <;> cases h1 : x (t+1) <;>
      simp [word, pack, edgeBit, falling, h0, h1, List.range_succ]

theorem sample_local (x y : ℕ → Option TV) (t : ℕ)
    (hn : x t = y t) (hp : t ≠ 0 → x (t-1) = y (t-1)) :
    sample x t = sample y t := by
  unfold sample
  rw [hn]
  by_cases hz : t = 0
  · simp [hz]
  · simp [hz, hp hz]

end Spec

/-- Input sampling retains short arrays, missing samples, metadata and all raw bits. -/
def read (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (ins[0]?.bind (·[t]?)).getD none

theorem delay_state (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (delayStream ins T)[t]?.getD none = Spec.delayed (read ins) t := by
  unfold delayStream edgeDetectRunDelay
  rw [run_sample_default]
  have hn := edgeDetectRunInput_sample ins T t ht
  have hp := edgeDetectRunInput_sample ins T (t-1) (by omega)
  cases t with
  | zero => simp [runBlockStreams, hn, Spec.delayed, read]
  | succ t =>
    simp only [Nat.add_one_sub_one] at hp
    simp [runBlockStreams, show t+1 < T+1 by omega, hn, hp,
      Spec.delayed, Spec.memory, read]

theorem inverter_value (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (inverterStream ins T)[t]?.getD none =
      (read ins t).map (fun now => (⟨now.ty, 2^now.ty.w-1-now.bits⟩ : TV)) := by
  unfold inverterStream edgeDetectRunInvert
  rw [run_sample_default]
  have hn := edgeDetectRunInput_sample ins T t ht
  cases hx : (ins[0]?.bind (·[t]?)).getD none <;>
    simp [runBlockStreams, Prim.stateful, Prim.latency, show t<T+1 by omega, hn,
      Prim.evalComb, read, hx]

/-- The modeled AND checks metadata equality and implements independent lane packing. -/
theorem logical_value (now past : TV) :
    (Prim.logical .and 2 0).evalComb [past, ⟨now.ty, 2^now.ty.w-1-now.bits⟩] =
      if past.ty = now.ty then some (Spec.word now past) else none := by
  by_cases ht : past.ty = now.ty
  · simp [Prim.evalComb, Spec.word, Spec.pack, ht]
  · simp [Prim.evalComb, ht, Ne.symm ht]

private theorem primitive_composition (x : ℕ → Option TV) (t : ℕ) :
    (do
      let past ← Spec.delayed x t
      let now ← x t
      (Prim.logical .and 2 0).evalComb [past, ⟨now.ty,2^now.ty.w-1-now.bits⟩]) =
      Spec.sample x t := by
  cases hn : x t with
  | none => simp [Spec.delayed, Spec.sample, hn]
  | some now =>
    cases t with
    | zero => simp [Spec.delayed, Spec.sample, hn, logical_value]
    | succ t =>
      cases hp : x t <;>
        simp [Spec.delayed, Spec.memory, Spec.sample, hn, hp, logical_value]

theorem stream_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (logicStream ins T)[t]?.getD none = Spec.sample (read ins) t := by
  unfold logicStream
  rw [run_sample_default]
  have hd := delay_state ins T t ht
  have hi := inverter_value ins T t ht
  simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
    Prim.latency, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    List.getElem?_toArray]
  simpa [show t<T+1 by omega, hd, hi, Option.bind_assoc, Option.bind_map,
    Function.comp_def] using primitive_composition (read ins) t

theorem stream_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (logicStream ins T).size = T+1 := by
  simp [logicStream, runBlockStreams, Prim.stateful]

/-- Principal complete model theorem: the actual optimized runner equals an
independent contract for every finite horizon and every optional typed history. -/
theorem run_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    circuit.run ins T = #[(List.range (T+1)).toArray.map (Spec.sample (read ins))] := by
  rw [run_stream]
  apply Array.singleton_inj.mpr
  apply Array.ext_getElem?
  intro t
  by_cases ht : t ≤ T
  · have h := stream_sample ins T t ht
    have hs : t < (logicStream ins T).size := by rw [stream_size]; omega
    rw [Array.getElem?_eq_some_getElem _ _ hs] at h ⊢
    simpa [show t<T+1 by omega] using congrArg some h
  · have hs : (logicStream ins T).size ≤ t := by rw [stream_size]; omega
    simp [Array.getElem?_eq_none hs, show ¬t<T+1 by omega]

theorem run_sample (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    ((circuit.run ins T)[0]?.bind (·[t]?)).getD none = Spec.sample (read ins) t := by
  rw [run_complete]
  simp [show t<T+1 by omega]

theorem sem_complete (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel generate ins T =
      #[(List.range (T+1)).toArray.map (Spec.sample (read ins))] := by
  rw [sem_run, run_complete]

theorem run_shape (ins : Array (Array (Option TV))) (T : ℕ) :
    (circuit.run ins T).size = 1 ∧
    ((circuit.run ins T)[0]?.getD #[]).size = T+1 := by
  rw [run_complete]
  simp

theorem no_extra_outputs (ins : Array (Array (Option TV))) (T k : ℕ) (hk : 0 < k) :
    (circuit.run ins T)[k]? = none := by
  rw [run_complete]
  simp [show ¬k<1 by omega]

theorem beyond_horizon (ins : Array (Array (Option TV))) (T t : ℕ) (ht : T < t) :
    ((circuit.run ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [run_complete]
  simp [show ¬t<T+1 by omega]

theorem out_complete (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    circuit.out inp fuel 1 t = Spec.sample (inp 1) t := by
  change ((circuit.run ((List.range 1).toArray.map (fun k =>
    (List.range (t+1)).toArray.map (fun u => inp (k+1) u))) t)[0]?.bind
      (·[t]?)).getD none = Spec.sample (inp 1) t
  rw [run_sample _ _ _ (Nat.le_refl t)]
  apply Spec.sample_local
  · simp [read]
  · intro _
    simp [read, show t-1<t+1 by omega]

/-- Earlier output values are independent of the requested run horizon and
of every input sample after the observed cycle. This covers arbitrary prefixes. -/
theorem prefix_consistent (a b : Array (Array (Option TV))) (T U t : ℕ)
    (ht : t ≤ T) (hu : t ≤ U) (h : ∀ s ≤ t, read a s = read b s) :
    ((circuit.run a T)[0]?.bind (·[t]?)).getD none =
      ((circuit.run b U)[0]?.bind (·[t]?)).getD none := by
  rw [run_sample a T t ht, run_sample b U t hu]
  exact Spec.sample_local _ _ t (h t (Nat.le_refl t)) (fun _ => h _ (Nat.sub_le _ _))

/-- Every present result keeps the current metadata and fits that width. -/
theorem output_metadata_width (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) (v : TV)
    (hv : ((circuit.run ins T)[0]?.bind (·[t]?)).getD none = some v) :
    ∃ now, read ins t = some now ∧ v.ty = now.ty ∧ v.bits < 2^now.ty.w := by
  rw [run_sample ins T t ht] at hv
  cases hn : read ins t with
  | none => simp [Spec.sample, hn] at hv
  | some now =>
    refine ⟨now, rfl, ?_⟩
    cases t with
    | zero =>
      rw [Spec.sample_startup, hn] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      cases hv
      exact ⟨rfl, by positivity⟩
    | succ t =>
      cases hp : read ins t with
      | none => simp [Spec.sample, hn, hp] at hv
      | some past =>
        by_cases hty : past.ty = now.ty
        · have heq : Spec.word now past = v := by
            simpa [Spec.sample, hn, hp, hty] using hv
          cases heq
          exact ⟨rfl, Spec.word_bounded now past⟩
        · simp [Spec.sample, hn, hp, hty] at hv

/-- A conventional present Boolean prefix; later inputs are immaterial. -/
def booleanInputs (x : ℕ → Bool) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (fun t => some (edgeBit (x t)))]

theorem run_boolean (x : ℕ → Bool) (T t : ℕ) (ht : t ≤ T) :
    ((circuit.run (booleanInputs x T) T)[0]?.bind (·[t]?)).getD none =
      some (edgeBit (Spec.falling x t)) := by
  rw [run_sample _ _ _ ht]
  rw [Spec.sample_local _ (fun u => some (edgeBit (x u))) t]
  · exact Spec.sample_boolean x t
  · simp [read, booleanInputs, show t<T+1 by omega]
  · intro _
    simp [read, booleanInputs, show t-1<T+1 by omega]

theorem out_boolean (x : ℕ → Bool) (fuel t : ℕ) :
    circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 t =
      some (edgeBit (Spec.falling x t)) := by
  rw [out_complete, Spec.sample_boolean]

theorem productive (x : ℕ → Bool) (fuel t : ℕ) :
    ∃ v, circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 t = some v :=
  ⟨edgeBit (Spec.falling x t), out_boolean x fuel t⟩

/-- The independent contract also describes the recursive evaluator, with enough
path fuel. No global equivalence between the repository's interpreters is assumed. -/
theorem eval_complete (inp : ℕ → ℕ → Option TV) (f t : ℕ) :
    circuit.eval inp (f+4) t .out 1 = Spec.sample (inp 1) t := by
  have hin (u : ℕ) : circuit.eval inp (f+1) u .inp 1 = inp 1 u := by
    rw [circuit.eval_inport inp (n := 1) (by simp [circuit, Netlist.prim])]
  have hd (u : ℕ) : circuit.eval inp (f+2) u .delay 1 = Spec.delayed (inp 1) u := by
    rw [circuit.eval_delay inp (L := 1) (r := false) (s := .inp) (q := 1)
      (by simp [circuit, Netlist.prim]) (by simp [circuit, Netlist.driver]), hin]
    cases u <;> simp [Spec.delayed, Spec.memory, hin]
  have hi (u : ℕ) : circuit.eval inp (f+2) u .inverter 1 =
      (inp 1 u).map (fun now => (⟨now.ty,2^now.ty.w-1-now.bits⟩ : TV)) := by
    rw [circuit.eval_unary0 inp (p := .inverter 0) (s := .inp) (q := 1)
      (by simp [circuit, Netlist.prim]) (by simp [circuit, Netlist.driver])
      rfl rfl rfl rfl (by intro k h; cases h), hin]
    cases inp 1 u <;> rfl
  rw [circuit.eval_outport inp (n := 1) (s := .edgeOp) (q := 1)
    (by simp [circuit, Netlist.prim]) (by simp [circuit, Netlist.driver])]
  rw [circuit.eval_binary0 inp (p := .logical .and 2 0)
    (s₁ := .delay) (q₁ := 1) (s₂ := .inverter) (q₂ := 1)
    (by simp [circuit, Netlist.prim]) (by simp [circuit, Netlist.driver])
    (by simp [circuit, Netlist.driver]) rfl rfl rfl rfl (by intro k h; cases h), hd, hi]
  simpa [Option.bind_assoc, Option.bind_map, Function.comp_def] using primitive_composition (inp 1) t

/-- Scoped, proved run/eval bridge, including missing samples, changing metadata,
noncanonical words, startup, and arbitrary horizons. -/
theorem run_eq_eval (ins : Array (Array (Option TV))) (T t f : ℕ) (ht : t ≤ T) :
    ((circuit.run ins T)[0]?.bind (·[t]?)).getD none =
      circuit.eval (fun p u => (ins[p-1]?.bind (·[u]?)).getD none) (f+4) t .out 1 := by
  rw [run_sample _ _ _ ht, eval_complete]
  rfl

theorem startup (ins : Array (Array (Option TV))) (T : ℕ) :
    ((circuit.run ins T)[0]?.bind (·[0]?)).getD none =
      (read ins 0).map (fun now => {now with bits:=0}) := by
  rw [run_sample _ _ _ (Nat.zero_le T), Spec.sample_startup]

theorem missing_current (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) (hn : read ins t = none) :
    ((circuit.run ins T)[0]?.bind (·[t]?)).getD none = none := by
  rw [run_sample _ _ _ ht]
  simp [Spec.sample, hn]

theorem missing_previous (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t+1 ≤ T) (hp : read ins t = none) :
    ((circuit.run ins T)[0]?.bind (·[t+1]?)).getD none = none := by
  rw [run_sample _ _ _ ht]
  cases hn : read ins (t+1) <;> simp [Spec.sample, hn, hp]

theorem unequal_metadata (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t+1 ≤ T) (now past : TV) (hn : read ins (t+1) = some now)
    (hp : read ins t = some past) (hne : past.ty ≠ now.ty) :
    ((circuit.run ins T)[0]?.bind (·[t+1]?)).getD none = none := by
  rw [run_sample _ _ _ ht]
  simp [Spec.sample, hn, hp, hne]

/-- Exact successful resolved-word result, without Boolean or fitted-word assumptions. -/
theorem present_pair (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t+1 ≤ T) (now past : TV) (hn : read ins (t+1) = some now)
    (hp : read ins t = some past) (hty : past.ty = now.ty) :
    ((circuit.run ins T)[0]?.bind (·[t+1]?)).getD none = some (Spec.word now past) := by
  rw [run_sample _ _ _ ht]
  simp [Spec.sample, hn, hp, hty]

/-- Every lane of the actual runner is an exact falling transition for canonical
current words, for all widths and all metadata. Out-of-width lanes are false. -/
theorem run_lane (ins : Array (Array (Option TV))) (T t i : ℕ)
    (ht : t+1 ≤ T) (now past : TV) (hn : read ins (t+1) = some now)
    (hp : read ins t = some past) (hty : past.ty = now.ty)
    (hcanonical : now.bits < 2^now.ty.w) :
    (((circuit.run ins T)[0]?.bind (·[t+1]?)).getD none).map (fun v => v.bits.testBit i) =
      some (decide (i < now.ty.w) && (past.bits.testBit i && !now.bits.testBit i)) := by
  rw [present_pair ins T t ht now past hn hp hty, Option.map_some,
    Spec.word_falling_bit now past hcanonical]

/-- A zero-width typed stream is a successful model case, with one present
zero-width zero output at every clock; it is not a generator error or empty graph. -/
theorem zero_width (ty : Ty) (hw : ty.w = 0) (bits : ℕ → ℕ) (fuel t : ℕ) :
    circuit.out (fun _ u => some ⟨ty, bits u⟩) fuel 1 t = some ⟨ty, 0⟩ := by
  rw [out_complete]
  cases t with
  | zero => rw [Spec.sample_startup]; rfl
  | succ t => simp [Spec.sample, Spec.word, Spec.pack, hw]

/-- Every all-present, fixed-metadata model history is productive, without a
canonical-word restriction; no empty-only or zero-output domain is selected. -/
theorem typed_productive (ty : Ty) (bits : ℕ → ℕ) (fuel t : ℕ) :
    ∃ v, circuit.out (fun _ u => some ⟨ty, bits u⟩) fuel 1 t = some v := by
  rw [out_complete]
  cases t with
  | zero => exact ⟨⟨ty,0⟩, by rw [Spec.sample_startup]; rfl⟩
  | succ t => exact ⟨Spec.word ⟨ty,bits (t+1)⟩ ⟨ty,bits t⟩, by simp [Spec.sample]⟩

/-- Nonzero delivery is attainable for every positive width and every choice of
signedness, binary point and Boolean flag in the modeled word extension. -/
theorem positive_width_witness (ty : Ty) (hw : 0 < ty.w) (fuel : ℕ) :
    circuit.out (fun _ u => some ⟨ty, if u=0 then 1 else 0⟩) fuel 1 1 = some ⟨ty,1⟩ := by
  rw [out_complete]
  simpa [Spec.sample] using congrArg some (Spec.word_falling_one ty hw)

/-- Exact event identity: a high output at clock t identifies the transition
from clock t-1 to t, with no additional latency and no startup event. -/
theorem event_iff (x : ℕ → Bool) (fuel t : ℕ) :
    circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 t = some (edgeBit true) ↔
      t ≠ 0 ∧ x (t-1) = true ∧ x t = false := by
  rw [out_boolean]
  cases t with
  | zero => simp [Spec.falling, edgeBit]
  | succ t =>
    cases h0 : x t <;> cases h1 : x (t+1) <;>
      simp [Spec.falling, edgeBit, h0, h1]

/-- Input-side service sufficient for delivery: every observed falling pair is
delivered at its second clock. No fairness premise or internal correctness axiom. -/
theorem falling_delivery (x : ℕ → Bool) (fuel t : ℕ)
    (hp : x t = true) (hn : x (t+1) = false) :
    circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 (t+1) = some (edgeBit true) := by
  rw [out_boolean]
  simp [Spec.falling, hp, hn]

/-- Unbounded progress under the exact input-side service condition: the output
pulses infinitely often iff the input has infinitely many falling transitions.
The forward direction is the delivery guarantee; the converse rules out pulses
without a contributing transition. -/
theorem unbounded_progress (x : ℕ → Bool) (fuel : ℕ) :
    (∀ N, ∃ t, N ≤ t ∧ x t = true ∧ x (t+1) = false) ↔
      ∀ N, ∃ t, N ≤ t ∧
        circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 t = some (edgeBit true) := by
  constructor
  · intro h N
    obtain ⟨t, hN, hp, hn⟩ := h N
    exact ⟨t+1, by omega, falling_delivery x fuel t hp hn⟩
  · intro h N
    obtain ⟨t, hN, ht⟩ := h (N+1)
    obtain ⟨h0, hp, hn⟩ := (event_iff x fuel t).mp ht
    refine ⟨t-1, by omega, hp, ?_⟩
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

private theorem no_adjacent_spec (x : ℕ → Bool) (t : ℕ)
    (h : Spec.falling x t = true) : Spec.falling x (t+1) = false := by
  cases t with
  | zero => simp [Spec.falling] at h
  | succ t =>
    cases h0 : x t <;> cases h1 : x (t+1) <;>
      simp [Spec.falling, h0, h1] at h ⊢

theorem no_adjacent_pulses (x : ℕ → Bool) (fuel t : ℕ)
    (h : circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 t = some (edgeBit true)) :
    circuit.out (fun _ u => some (edgeBit (x u))) fuel 1 (t+1) = some (edgeBit false) := by
  have hf : Spec.falling x t = true := by
    rw [out_boolean] at h
    cases hb : Spec.falling x t <;> simp [hb, edgeBit] at h ⊢
  rw [out_boolean, no_adjacent_spec x t hf]

/-- The actual runner's event indices, never inferred by comparing data payloads. -/
def outputEvents (x : ℕ → Bool) (T : ℕ) : List ℕ :=
  (List.range (T+1)).filter (fun t =>
    ((circuit.run (booleanInputs x T) T)[0]?.bind (·[t]?)).getD none == some (edgeBit true))

/-- Exact ordered event-index list: no missing, duplicated, delayed or reordered events. -/
theorem events_complete (x : ℕ → Bool) (T : ℕ) :
    outputEvents x T = (List.range (T+1)).filter (Spec.falling x) := by
  unfold outputEvents
  apply List.filter_congr
  intro t ht
  have hle : t ≤ T := by have hlt := List.mem_range.mp ht; omega
  rw [run_boolean x T t hle]
  cases Spec.falling x t <;> decide

theorem events_no_duplicates (x : ℕ → Bool) (T : ℕ) : (outputEvents x T).Nodup := by
  rw [events_complete]
  exact (List.nodup_range (n := T+1)).filter _

theorem events_in_order (x : ℕ → Bool) (T : ℕ) : (outputEvents x T).Pairwise (· < ·) := by
  rw [events_complete]
  exact (List.pairwise_lt_range (n := T+1)).filter _

/-- Every positive event time is attainable by a legal Boolean input history;
all other clocks in that history are low. This is a parameterized witness. -/
theorem pulse_at_any_time (k fuel t : ℕ) :
    circuit.out (fun _ u => some (edgeBit (decide (u ≤ k)))) fuel 1 t =
      some (edgeBit (decide (t = k+1))) := by
  rw [out_boolean]
  congr 2
  cases t with
  | zero => simp [Spec.falling]
  | succ t =>
    by_cases heq : t = k
    · subst t
      simp [Spec.falling]
    · by_cases hlt : t < k
      · simp [Spec.falling, show t≤k by omega, show t+1≤k by omega, heq]
      · simp [Spec.falling, show ¬t≤k by omega, heq]

/-- A legal infinite input history produces infinitely many high pulses. -/
theorem alternating_productive (fuel k : ℕ) :
    circuit.out (fun _ u => some (edgeBit (decide (u % 2 = 0)))) fuel 1 (2*k+1) =
      some (edgeBit true) := by
  apply falling_delivery
  · simp
  · simp

/-- Distinguishes falling from rising detection, output registration, and startup-high errors. -/
theorem distinguishing_trace :
    circuit.run #[#[some (edgeBit true), some (edgeBit false),
      some (edgeBit true), some (edgeBit false)]] 3 =
      #[#[some (edgeBit false), some (edgeBit true), some (edgeBit false), some (edgeBit true)]] := by
  rw [run_complete]
  simp [read, Spec.sample, Spec.word, Spec.pack, edgeBit, List.range_succ]

/-- Optional absence is not a physical stall: a missing clock erases the next
comparison as well, and two present adjacent clocks restore ordinary detection. -/
theorem absence_recovery_trace :
    circuit.run #[#[some (edgeBit true), none, some (edgeBit false),
      some (edgeBit true), some (edgeBit false)]] 4 =
      #[#[some (edgeBit false), none, none, some (edgeBit false), some (edgeBit true)]] := by
  rw [run_complete]
  simp [read, Spec.sample, Spec.word, Spec.pack, edgeBit, List.range_succ]

/-- Preserve the existing primitive's natural-subtraction behavior outside the
canonical word domain; it saturates the complement rather than wrapping bit 2. -/
theorem noncanonical_counterexample :
    circuit.run #[#[some (edgeBit true), some ⟨(edgeBit false).ty, 2⟩]] 1 =
      #[#[some (edgeBit false), some (edgeBit false)]] := by
  rw [run_complete]
  simp [read, Spec.sample, Spec.word, Spec.pack, edgeBit, List.range_succ]

end Casper.Blocks.Negedge

namespace Casper.Blocks.Negedge.Simulink
open Casper.Simulink Casper.HW

def inputs (ty : Ty) : Ports := noSync (single ty)
def outputs (ty : Ty) : Ports := noSync (single ty)

def encode (ty : Ty) (x : Stream (inputs ty)) (port t : Nat) : Option TV :=
  if port = 1 then some ((x t).tv ()) else none

def decode (ty : Ty) (v : Option TV) : PortFrame (outputs ty) :=
  ⟨fun _ => Bridge.unpack ty v, false⟩

/-- The whole word is compared with its previous value, including at startup. -/
def block (ty : Ty) : SimulinkBlock (inputs ty) (outputs ty) :=
  ⟨fun x t => decode ty (circuit.out (encode ty x) 0 1 t)⟩

theorem spec (ty : Ty) :
    Casper.Simulink.Spec (block ty) (fun x t =>
      decode ty (Negedge.Spec.sample (fun k => some ((x k).tv ())) t)) := by
  intro x
  funext t
  exact congrArg (decode ty) (out_complete (encode ty x) 0 t)

end Casper.Blocks.Negedge.Simulink
