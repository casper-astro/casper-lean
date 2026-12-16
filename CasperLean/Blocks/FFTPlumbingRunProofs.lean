/- Actual optimized-runner correctness for the bus plumbing used by synchronous cmult.
   The replication proof traverses its generated `bus_create` library semantics. -/
import CasperLean.Blocks.BusRunProofs
import CasperLean.Blocks.BusExpandEqualProofs

namespace Casper.Blocks
open Casper.HW

/-- The actual two-input `bus_create` drawing. -/
def busCreateTwoDrawing : Netlist BC where
  blocks := [(.busOut, .outport 1), (.concat, .concat 2),
    (.inp 1, .inport 1), (.reint 1, .reinterpret .unsigned 0),
    (.inp 2, .inport 2), (.reint 2, .reinterpret .unsigned 0)]
  wires := [⟨.concat, 1, .busOut, 1⟩,
    ⟨.inp 1, 1, .reint 1, 1⟩, ⟨.reint 1, 1, .concat, 1⟩,
    ⟨.inp 2, 1, .reint 2, 1⟩, ⟨.reint 2, 1, .concat, 2⟩]
  name
    | .busOut => "bus_out"
    | .concat => "concatenate"
    | .inp k => s!"in{k}"
    | .reint k => s!"reinterpret{k}"

theorem busCreate_two_eq : busCreate 2 = .ok busCreateTwoDrawing := by rfl

/-- Inclusive finite prefix used by the actual optimized runner. -/
def plumbingPrefix (T : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (T + 1)).toArray.map f

private def unaryPrefix (T : ℕ) (p : Prim) (xs : Array (Option TV)) : Array (Option TV) :=
  plumbingPrefix T fun t => do p.evalComb (← [xs[t]?.getD none].mapM id)

private def binaryPrefix (T : ℕ) (p : Prim) (xs ys : Array (Option TV)) : Array (Option TV) :=
  plumbingPrefix T fun t => do p.evalComb (← [xs[t]?.getD none, ys[t]?.getD none].mapM id)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem busCreateTwo_run_shape (T : ℕ) (ins : Array (Array (Option TV))) :
    busCreateTwoDrawing.run ins T =
      #[binaryPrefix T (.concat 2)
        (unaryPrefix T (.reinterpret .unsigned 0) (plumbingPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none))
        (unaryPrefix T (.reinterpret .unsigned 0) (plumbingPrefix T fun t => (ins[1]?.bind (·[t]?)).getD none))] := by
  have hf : ∀ (i : ℕ) (h : i < 6), [false, false, false, false, false, false][i] = false := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp (maxSteps := 1000000) [hf, Netlist.run, busCreateTwoDrawing, Netlist.driver, Prim.arity, Prim.outPorts,
    Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, plumbingPrefix, unaryPrefix, binaryPrefix]

/-- `bus_create 2` agrees with raw MSB-first concatenation, for arbitrary types. -/
theorem busCreateTwo_run_value (T t : ℕ) (ins : Array (Array (Option TV))) (a b : TV)
    (ht : t ≤ T)
    (ha : (ins[0]?.bind (·[t]?)).getD none = some a)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some b) :
    ((busCreateTwoDrawing.run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := a.ty.w + b.ty.w }, a.bits * 2 ^ b.ty.w + b.bits⟩ := by
  rw [busCreateTwo_run_shape]
  simp [binaryPrefix, unaryPrefix, plumbingPrefix, show t < T + 1 by omega,
    ha, hb, Prim.evalComb, Prim.concatOk]

/-- The actual hierarchical library semantics of `bus_create 2`. -/
theorem busCreate_two_sem_value (fuel T t : ℕ) (ins : Array (Array (Option TV))) (a b : TV)
    (ht : t ≤ T)
    (ha : (ins[0]?.bind (·[t]?)).getD none = some a)
    (hb : (ins[1]?.bind (·[t]?)).getD none = some b) :
    ((Netlist.sem fuel (busCreate 2) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := a.ty.w + b.ty.w }, a.bits * 2 ^ b.ty.w + b.bits⟩ := by
  rw [busCreate_two_eq]
  exact busCreateTwo_run_value T t ins a b ht ha hb

/-- Complete output array, including missing inputs, for hierarchical composition. -/
theorem busCreateTwo_run (T : ℕ) (ins : Array (Array (Option TV))) :
    busCreateTwoDrawing.run ins T = #[plumbingPrefix T fun t => do
      let a ← (ins[0]?.bind (·[t]?)).getD none
      let b ← (ins[1]?.bind (·[t]?)).getD none
      pure ⟨{ w := a.ty.w + b.ty.w }, a.bits * 2 ^ b.ty.w + b.bits⟩] := by
  rw [busCreateTwo_run_shape]
  apply Array.singleton_inj.mpr
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T + 1 := by simpa using ht
  simp [unaryPrefix, plumbingPrefix, ht']
  cases ha : (ins[0]?.bind (·[t]?)).getD none <;>
    cases hb : (ins[1]?.bind (·[t]?)).getD none <;> simp [Prim.evalComb, Prim.concatOk]

theorem busCreate_two_sem (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busCreate 2) ins T = #[plumbingPrefix T fun t => do
      let a ← (ins[0]?.bind (·[t]?)).getD none
      let b ← (ins[1]?.bind (·[t]?)).getD none
      pure ⟨{ w := a.ty.w + b.ty.w }, a.bits * 2 ^ b.ty.w + b.bits⟩] := by
  rw [busCreate_two_eq]
  exact busCreateTwo_run T ins

/-- The real public simulation interface packs both present input values. -/
theorem busCreateTwo_out_value (inp : ℕ → ℕ → Option TV) (a b : TV)
    (fuel t : ℕ) (ha : inp 1 t = some a) (hb : inp 2 t = some b) :
    busCreateTwoDrawing.out inp fuel 1 t =
      some ⟨{ w := a.ty.w + b.ty.w }, a.bits * 2 ^ b.ty.w + b.bits⟩ := by
  unfold Netlist.out
  dsimp only
  apply busCreateTwo_run_value t t _ a b (Nat.le_refl t)
  · simpa [busCreateTwoDrawing] using ha
  · simpa [busCreateTwoDrawing] using hb
/-- With four equal-width fields only the heads of the parameter lists are read. -/
theorem busExpand_four_ignore_tails (w bp code : ℤ) (ws bps codes : List ℤ) :
    busExpand ⟨true, 4, w :: ws, bp :: bps, code :: codes⟩ =
      busExpand ⟨true, 4, [w], [bp], [code]⟩ := by rfl
/-- Equal mode reads only index zero, including when cmult supplies four entries. -/
theorem busExpand_four_replicate_eq_singleton (w bp : ℤ) :
    busExpand ⟨true, 4, List.replicate 4 w, List.replicate 4 bp, List.replicate 4 1⟩ =
      busExpand ⟨true, 4, [w], [bp], [1]⟩ := by rfl

/-- Exact successful generator result for cmult's four signed equal-width fields. -/
theorem busExpand_four_eq (w : ℕ) (bp : ℤ) (hw : 0 < w) (hbp : bp ≤ w) :
    busExpand ⟨true, 4, List.replicate 4 (w : ℤ), List.replicate 4 bp, List.replicate 4 1⟩ =
      .ok (busExpandEqualDrawing 4 w bp 1) := by
  rw [busExpand_four_replicate_eq_singleton]
  exact busExpandEqual_eq 4 w bp 1 (by omega) hw hbp (Or.inr rfl)

private def fieldPrefix (w : ℕ) (bp : ℤ) (q T : ℕ)
    (ins : Array (Array (Option TV))) : Array (Option TV) :=
  unaryPrefix T (.reinterpret .signed bp)
    (unaryPrefix T (.sliceU w (-(q*w : ℤ)) false)
      (plumbingPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem busExpandFour_run_shape (w : ℕ) (bp : ℤ) (T : ℕ)
    (ins : Array (Array (Option TV))) :
    (busExpandEqualDrawing 4 w bp 1).run ins T =
      #[fieldPrefix w bp 0 T ins, fieldPrefix w bp 1 T ins,
        fieldPrefix w bp 2 T ins, fieldPrefix w bp 3 T ins] := by
  have hf : ∀ (i : ℕ) (h : i < 13),
      [false, false, false, false, false, false, false, false, false, false, false, false, false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 2000000) [hf, Netlist.run, busExpandEqualDrawing, Netlist.driver,
    Prim.arity, Prim.outPorts, Prim.stateful, Prim.latency, List.range_succ,
    List.findIdx?_cons, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    fieldPrefix, unaryPrefix, plumbingPrefix]
private theorem fieldPrefix_value (w : ℕ) (bp : ℤ) (q T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV) (hq : q < 4) (ht : t ≤ T)
    (hv : v.ty.w = 4*w) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (fieldPrefix w bp q T ins)[t]?.getD none =
      some ⟨{ w := w, arith := .signed, bp := bp }, v.bits / 2^((3-q)*w) % 2^w⟩ := by
  have hlo : (v.ty.w : ℤ) + -(q*w : ℤ) - w = (((3-q)*w : ℕ) : ℤ) := by
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [hv] <;> omega
  have hneg : -(q*w : ℤ) ≤ 0 := by
    have : 0 ≤ (q*w : ℤ) := by positivity
    omega
  have hs : (Prim.sliceU w (-(q*w : ℤ)) false).evalComb [v] =
      some ⟨{ w := w }, v.bits / 2^((3-q)*w) % 2^w⟩ := by
    simp only [Prim.evalComb]
    rw [hlo]
    rw [ite_eq_left ⟨hneg, Int.natCast_nonneg _, Or.inl (by decide)⟩]
    rfl
  simp [fieldPrefix, unaryPrefix, plumbingPrefix, show t < T+1 by omega, hx, hs]
  rfl

/-- Each actual runner output selects one signed field, MSB first. -/
theorem busExpandFour_run_value (w : ℕ) (bp : ℤ) (q T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV) (hq : q < 4) (ht : t ≤ T)
    (hv : v.ty.w = 4*w) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (((busExpandEqualDrawing 4 w bp 1).run ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{ w := w, arith := .signed, bp := bp }, v.bits / 2^((3-q)*w) % 2^w⟩ := by
  rw [busExpandFour_run_shape]
  have h := fieldPrefix_value w bp q T t ins v hq ht hv hx
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simpa using h

/-- Actual four-way `bus_expand` library semantics with cmult's replicated parameters. -/
theorem busExpand_four_sem_value (w : ℕ) (bp : ℤ) (q fuel T t : ℕ)
    (hw : 0 < w) (hbp : bp ≤ w)
    (ins : Array (Array (Option TV))) (v : TV) (hq : q < 4) (ht : t ≤ T)
    (hv : v.ty.w = 4*w) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel
      (busExpand ⟨true, 4, List.replicate 4 (w : ℤ), List.replicate 4 bp, List.replicate 4 1⟩)
        ins T)[q]?.bind (·[t]?)).getD none =
      some ⟨{ w := w, arith := .signed, bp := bp }, v.bits / 2^((3-q)*w) % 2^w⟩ := by
  rw [busExpand_four_eq w bp hw hbp]
  exact busExpandFour_run_value w bp q T t ins v hq ht hv hx

/-- The actual hierarchical zero-latency two-copy replication drawing. -/
def busReplicateTwoDrawing : Netlist BR where
  blocks := [(.inp, .inport 1),
    (.bussify, .lib "casper_library_flow_control/bus_create" [("inputNum", toString (2 : ℕ))] 2 1
      (Netlist.sem 64 (busCreate 2))),
    (.out, .outport 1)]
  wires := [⟨.inp, 1, .bussify, 1⟩, ⟨.inp, 1, .bussify, 2⟩, ⟨.bussify, 1, .out, 1⟩]
  name
    | .inp => "in" | .misci => "misci" | .din s r => s!"din{s}_{r}" | .dmisc => "dmisc"
    | .bussify => "bussify" | .out => "out" | .misco => "misco"

theorem busReplicate_two_eq (behavioral : Bool) :
    busReplicate ⟨2, 0, false, behavioral⟩ = .ok busReplicateTwoDrawing := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem busReplicateTwo_run_shape (T : ℕ) (ins : Array (Array (Option TV))) :
    busReplicateTwoDrawing.run ins T =
      #[(Netlist.sem 64 (busCreate 2)
        #[plumbingPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none,
          plumbingPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none] T)[0]?.getD
            (Array.replicate (T+1) none)] := by
  have hf : ∀ (i : ℕ) (h : i < 3), [false, false, false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf, Netlist.run, busReplicateTwoDrawing, Netlist.driver,
    Prim.arity, Prim.outPorts, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, plumbingPrefix]

/-- Exact runner array through the real nested `bus_create` library. -/
theorem busReplicateTwo_run (T : ℕ) (ins : Array (Array (Option TV))) :
    busReplicateTwoDrawing.run ins T = #[plumbingPrefix T fun t => do
      let v ← (ins[0]?.bind (·[t]?)).getD none
      pure ⟨{ w := v.ty.w + v.ty.w }, v.bits * 2 ^ v.ty.w + v.bits⟩] := by
  rw [busReplicateTwo_run_shape, busCreate_two_sem]
  simp only [Array.getElem?_singleton]
  apply Array.singleton_inj.mpr
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T+1 := by simpa using ht
  simp [plumbingPrefix, ht']
  cases hx : (ins[0]?.bind (·[t]?)).getD none <;> rfl

/-- Runner correctness of the nested two-copy replicator for arbitrary typed input. -/
theorem busReplicateTwo_run_value (T t : ℕ) (ins : Array (Array (Option TV))) (v : TV)
    (ht : t ≤ T) (hv : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((busReplicateTwoDrawing.run ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := v.ty.w + v.ty.w }, v.bits * 2 ^ v.ty.w + v.bits⟩ := by
  rw [busReplicateTwo_run]
  simp [plumbingPrefix, show t < T+1 by omega, hv]

/-- Actual hierarchical semantics used by zero-latency synchronous cmult. -/
theorem busReplicate_two_sem_value (behavioral : Bool) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV)
    (ht : t ≤ T) (hv : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busReplicate ⟨2, 0, false, behavioral⟩) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{ w := v.ty.w + v.ty.w }, v.bits * 2 ^ v.ty.w + v.bits⟩ := by
  rw [busReplicate_two_eq]
  exact busReplicateTwo_run_value T t ins v ht hv

theorem busReplicate_two_sem (behavioral : Bool) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨2, 0, false, behavioral⟩) ins T =
      #[plumbingPrefix T fun t => do
        let v ← (ins[0]?.bind (·[t]?)).getD none
        pure ⟨{ w := v.ty.w + v.ty.w }, v.bits * 2 ^ v.ty.w + v.bits⟩] := by
  rw [busReplicate_two_eq]
  exact busReplicateTwo_run T ins
/-- The reference evaluator traverses the actual nested library semantics as well. -/
theorem busReplicateTwo_eval_value (inp : ℕ → ℕ → Option TV) (v : TV) (f t : ℕ)
    (hv : inp 1 t = some v) :
    busReplicateTwoDrawing.eval inp (f+3) t .out 1 =
      some ⟨{ w := v.ty.w + v.ty.w }, v.bits * 2 ^ v.ty.w + v.bits⟩ := by
  rw [busReplicateTwoDrawing.eval_outport inp (q := 1) (sp := 1) (n := 1) (s := .bussify)
    (by simp [busReplicateTwoDrawing, Netlist.prim])
    (by simp [busReplicateTwoDrawing, Netlist.driver])]
  rw [busReplicateTwoDrawing.eval_lib inp
    (ref := "casper_library_flow_control/bus_create")
    (ps := [("inputNum", toString (2 : ℕ))]) (nin := 2) (nout := 1)
    (sem := Netlist.sem 64 (busCreate 2))
    (by simp [busReplicateTwoDrawing, Netlist.prim])]
  apply busCreate_two_sem_value 64 t t _ v v (Nat.le_refl t)
  all_goals simpa [List.range_succ, busReplicateTwoDrawing, Netlist.driver, Netlist.eval, Netlist.prim] using hv

theorem busReplicateTwo_out_value (inp : ℕ → ℕ → Option TV) (v : TV) (fuel t : ℕ)
    (hv : inp 1 t = some v) :
    busReplicateTwoDrawing.out inp fuel 1 t =
      some ⟨{ w := v.ty.w + v.ty.w }, v.bits * 2 ^ v.ty.w + v.bits⟩ := by
  unfold Netlist.out
  dsimp only
  apply busReplicateTwo_run_value t t _ v (Nat.le_refl t)
  simpa [busReplicateTwoDrawing] using hv

end Casper.Blocks
