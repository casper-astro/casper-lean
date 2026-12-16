/-
  Exact composition of the `casper_library_misc/stopwatch` drawing through the
  actual optimized `Casper.HW.Netlist.run` scheduler, proving unconditional
  agreement with recursive `Netlist.eval` and `Netlist.out`.
-/

import CasperLean.Blocks.StopwatchEval
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks.Stopwatch

open Casper.HW Casper.HW.Netlist

/-! ## Child streams in source order -/

def swRunStart (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 1) [])[0]?.getD (Array.replicate (T + 1) none)

def swRunStop (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 2) [])[0]?.getD (Array.replicate (T + 1) none)

def swRunReset (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 3) [])[0]?.getD (Array.replicate (T + 1) none)

def swRunConst1 (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.constant boolTy 1 "1") [])[0]?.getD
    (Array.replicate (T + 1) none)

def swRunConst8 (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.constant boolTy 1 "1") [])[0]?.getD
    (Array.replicate (T + 1) none)

def swRunLogical1 (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.logical .or 2 0)
    [swRunStart ins T, swRunReset ins T])[0]?.getD (Array.replicate (T + 1) none)

def swRunReg1 (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.regRE true true 0)
    [swRunConst1 ins T, swRunReset ins T, swRunStart ins T])[0]?.getD
      (Array.replicate (T + 1) none)

def swRunReg3 (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.regRE true true 0)
    [swRunConst8 ins T, swRunStop ins T, swRunLogical1 ins T])[0]?.getD
      (Array.replicate (T + 1) none)

def swRunLogical (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.logical .and 2 0)
    [swRunReg3 ins T, swRunReg1 ins T])[0]?.getD (Array.replicate (T + 1) none)

def swRunCounter (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.counter counterCfg)
    [swRunReset ins T, swRunLogical ins T])[0]?.getD (Array.replicate (T + 1) none)

private def swRunState (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[swRunStart ins T], some #[swRunStop ins T], some #[swRunReset ins T],
    some #[swRunConst1 ins T], some #[swRunConst8 ins T],
    some #[swRunLogical1 ins T], some #[swRunReg1 ins T], some #[swRunReg3 ins T],
    some #[swRunLogical ins T], some #[swRunCounter ins T],
    some #[swRunCounter ins T]]

/-! ## The actual scheduler -/

private theorem swRun_scan (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan drawing ins T (Array.replicate 11 none) = (swRunState ins T, true) := by
  rw [runScan_eq_foldl]
  simp [drawing, counterCfg, runStep, runInputs, runPrim, runDrivers, Netlist.driver,
    Prim.arity, List.findIdx?_cons, List.range_succ, runBlockStreams,
    Prim.stateful, Prim.latency,
    swRunStart, swRunStop, swRunReset, swRunConst1, swRunConst8,
    swRunLogical1, swRunReg1, swRunReg3, swRunLogical, swRunCounter, swRunState,
    show (Array.replicate 11 none : RunState) =
      #[none, none, none, none, none, none, none, none, none, none, none] from rfl]

private theorem swRun_schedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule drawing ins T = swRunState ins T := by
  let states := fun k => if k = 0 then Array.replicate 11 none else swRunState ins T
  have h := runSchedule_of_scans drawing ins T 1 states
    (by simp [drawing]) (by simp [states, drawing]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using swRun_scan ins T)
    (by simp [states, swRunState, drawing]) (by
      intro i hi
      change i < 11 at hi
      interval_cases i <;> simp [states, swRunState])
  simpa [states] using h

/-- The source-order runner computes the drawing in one forward scan. -/
theorem drawing_run_eq_stream (ins : Array (Array (Option TV))) (T : ℕ) :
    drawing.run ins T = #[swRunCounter ins T] := by
  rw [run_eq_schedule, swRun_schedule]
  simp [runCollect, drawing, swRunState, List.findIdx?_cons, List.range_succ]

/-! ## The stateful loop of `runBlockStreams` -/

private def statefulIter (p : Prim) (at_ : ℕ → List (Option TV)) : ℕ → Option TV
  | 0 => p.initState (at_ 0)
  | t + 1 => p.stepState (statefulIter p at_ t) (at_ t)

private def loopFold (p : Prim) (at_ : ℕ → List (Option TV)) (n : ℕ) :
    Option TV × Array (Option TV) :=
  (List.range n).foldl (fun r t => (p.stepState r.1 (at_ t), r.2.push r.1))
    (p.initState (at_ 0), #[])

private theorem loopFold_spec (p : Prim) (at_ : ℕ → List (Option TV)) (n : ℕ) :
    (loopFold p at_ n).1 = statefulIter p at_ n ∧
    (loopFold p at_ n).2.size = n ∧
    ∀ t < n, (loopFold p at_ n).2[t]? = some (statefulIter p at_ t) := by
  induction n with
  | zero => simp [loopFold, statefulIter]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hstep : loopFold p at_ (n + 1) =
        (p.stepState (loopFold p at_ n).1 (at_ n),
          (loopFold p at_ n).2.push (loopFold p at_ n).1) := by
      simp [loopFold, List.range_succ, List.foldl_append]
    rw [hstep]
    refine ⟨by simp [h1, statefulIter], by simp [h2], ?_⟩
    intro t ht
    rw [Array.getElem?_push]
    by_cases htn : t = n
    · subst htn
      simp [h2, h1]
    · have htn' : t < n := by omega
      simp [h2, htn, h3 t htn']

private def atOf (srcs : List (Array (Option TV))) (t : ℕ) : List (Option TV) :=
  srcs.map fun x => x[t]?.getD none

private theorem regRE_stream (ins : Array (Array (Option TV))) (T : ℕ)
    (a b : Bool) (c : ℤ) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T (.regRE a b c) srcs =
      #[(loopFold (.regRE a b c) (atOf srcs) (T + 1)).2] := by
  change #[((forIn (List.range (T + 1))
      ((Prim.regRE a b c).initState (atOf srcs 0), (#[] : Array (Option TV)))
      fun t r => (pure (ForInStep.yield ((Prim.regRE a b c).stepState r.1 (atOf srcs t), r.2.push r.1)) :
        Id (ForInStep (Option TV × Array (Option TV))))).run).2] = _
  rw [List.forIn_pure_yield_eq_foldl]
  rfl

private theorem counter_stream (ins : Array (Array (Option TV))) (T : ℕ)
    (cfg : CounterCfg) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T (.counter cfg) srcs =
      #[(loopFold (.counter cfg) (atOf srcs) (T + 1)).2] := by
  change #[((forIn (List.range (T + 1))
      ((Prim.counter cfg).initState (atOf srcs 0), (#[] : Array (Option TV)))
      fun t r => (pure (ForInStep.yield ((Prim.counter cfg).stepState r.1 (atOf srcs t), r.2.push r.1)) :
        Id (ForInStep (Option TV × Array (Option TV))))).run).2] = _
  rw [List.forIn_pure_yield_eq_foldl]
  rfl

private theorem regRE_sample (ins : Array (Array (Option TV))) (T t : ℕ)
    (a b : Bool) (c : ℤ) (srcs : List (Array (Option TV))) (ht : t ≤ T) :
    ((runBlockStreams ins T (.regRE a b c) srcs)[0]?.getD
      (Array.replicate (T + 1) none))[t]?.getD none =
      statefulIter (.regRE a b c) (atOf srcs) t := by
  obtain ⟨-, -, h3⟩ := loopFold_spec (.regRE a b c) (atOf srcs) (T + 1)
  rw [regRE_stream]
  simp [h3 t (by omega)]

private theorem counter_sample (ins : Array (Array (Option TV))) (T t : ℕ)
    (cfg : CounterCfg) (srcs : List (Array (Option TV))) (ht : t ≤ T) :
    ((runBlockStreams ins T (.counter cfg) srcs)[0]?.getD
      (Array.replicate (T + 1) none))[t]?.getD none =
      statefulIter (.counter cfg) (atOf srcs) t := by
  obtain ⟨-, -, h3⟩ := loopFold_spec (.counter cfg) (atOf srcs) (T + 1)
  rw [counter_stream]
  simp [h3 t (by omega)]

/-! ## Shape -/

theorem swRunCounter_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (swRunCounter ins T).size = T + 1 := by
  obtain ⟨-, h2, -⟩ := loopFold_spec (.counter counterCfg)
    (atOf [swRunReset ins T, swRunLogical ins T]) (T + 1)
  unfold swRunCounter
  rw [counter_stream]
  simpa using h2

theorem netlist_run_shape (ins : Array (Array (Option TV))) (T : ℕ) :
    (drawing.run ins T).size = 1 ∧ ((drawing.run ins T)[0]!).size = T + 1 := by
  rw [drawing_run_eq_stream]
  exact ⟨rfl, by simpa using swRunCounter_size ins T⟩

/-! ## Per-sample child observations -/

section Samples

variable (ins : Array (Array (Option TV))) (T : ℕ)

private abbrev stS (u : ℕ) : Option TV := (ins[0]?.bind (·[u]?)).getD none
private abbrev spS (u : ℕ) : Option TV := (ins[1]?.bind (·[u]?)).getD none
private abbrev rsS (u : ℕ) : Option TV := (ins[2]?.bind (·[u]?)).getD none

private theorem start_sample (t : ℕ) (ht : t ≤ T) :
    (swRunStart ins T)[t]?.getD none = stS ins t := by
  simp [swRunStart, runBlockStreams, show t < T + 1 by omega]

private theorem stop_sample (t : ℕ) (ht : t ≤ T) :
    (swRunStop ins T)[t]?.getD none = spS ins t := by
  simp [swRunStop, runBlockStreams, show t < T + 1 by omega]

private theorem reset_sample (t : ℕ) (ht : t ≤ T) :
    (swRunReset ins T)[t]?.getD none = rsS ins t := by
  simp [swRunReset, runBlockStreams, show t < T + 1 by omega]

private theorem const1_sample (t : ℕ) (ht : t ≤ T) :
    (swRunConst1 ins T)[t]?.getD none = some (bit true) := by
  simp [swRunConst1, runBlockStreams, Prim.stateful, Prim.latency, Prim.evalComb,
    show t < T + 1 by omega, bit, boolTy, Casper.Fixed.toBits, Casper.Fixed.fit,
    Casper.Fixed.lo, Casper.Fixed.hi]

private theorem const8_eq_const1 :
    swRunConst8 ins T = swRunConst1 ins T := rfl

private theorem logical1_sample_low (t : ℕ) (ht : t ≤ T) :
    ((swRunLogical1 ins T)[t]?.getD none).map low = orLow (stS ins t) (rsS ins t) := by
  have h1 := start_sample ins T t ht
  have h2 := reset_sample ins T t ht
  have hl : (swRunLogical1 ins T)[t]?.getD none =
      (do
        let x ← stS ins t
        let y ← rsS ins t
        Prim.evalComb (.logical .or 2 0) [x, y]) := by
    simp only [swRunLogical1, runBlockStreams, Prim.stateful, Prim.latency,
      Bool.false_eq_true, ite_false, ite_true]
    simp [show t < T + 1 by omega, h1, h2]
    cases stS ins t <;> cases rsS ins t <;> simp
  rw [hl]
  cases stS ins t with
  | none => rfl
  | some x =>
    cases rsS ins t with
    | none => rfl
    | some y =>
      simpa using or_gate_primitive x y

private theorem logical_sample (t : ℕ) (ht : t ≤ T) :
    (swRunLogical ins T)[t]?.getD none =
      (do
        let a ← (swRunReg3 ins T)[t]?.getD none
        let b ← (swRunReg1 ins T)[t]?.getD none
        Prim.evalComb (.logical .and 2 0) [a, b]) := by
  simp only [swRunLogical, runBlockStreams, Prim.stateful, Prim.latency,
    Bool.false_eq_true, ite_false, ite_true]
  simp [show t < T + 1 by omega]
  cases (swRunReg3 ins T)[t]?.getD none <;> cases (swRunReg1 ins T)[t]?.getD none <;> simp

end Samples

/-! ## Contract -/

theorem netlist_run_contract (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (((drawing.run ins T)[0]?.bind (·[t]?)).getD none) =
      WordContract (fun u => (ins[0]?.bind (·[u]?)).getD none)
        (fun u => (ins[1]?.bind (·[u]?)).getD none)
        (fun u => (ins[2]?.bind (·[u]?)).getD none) t := by
  rw [drawing_run_eq_stream]
  have hc : ∀ u ≤ T,
      (swRunCounter ins T)[u]?.getD none =
        statefulIter (.counter counterCfg)
          (atOf [swRunReset ins T, swRunLogical ins T]) u :=
    fun u hu => counter_sample ins T u counterCfg _ hu
  have h1 : ∀ u ≤ T,
      (swRunReg1 ins T)[u]?.getD none =
        statefulIter (.regRE true true 0)
          (atOf [swRunConst1 ins T, swRunReset ins T, swRunStart ins T]) u :=
    fun u hu => regRE_sample ins T u true true 0 _ hu
  have h3 : ∀ u ≤ T,
      (swRunReg3 ins T)[u]?.getD none =
        statefulIter (.regRE true true 0)
          (atOf [swRunConst8 ins T, swRunStop ins T, swRunLogical1 ins T]) u :=
    fun u hu => regRE_sample ins T u true true 0 _ hu
  -- Register 1 tracks `wordReg1`.
  have hr1 : ∀ u ≤ T,
      (swRunReg1 ins T)[u]?.getD none =
        (wordReg1 (stS ins) (rsS ins) u).map bit := by
    intro u hu
    induction u with
    | zero =>
      rw [h1 0 hu]
      simp [statefulIter, atOf, Prim.initState, const1_sample ins T 0 hu, wordReg1,
        bit, boolTy, Casper.Fixed.toBits]
    | succ u ih =>
      rw [h1 (u + 1) hu]
      have ih' := ih (by omega)
      rw [h1 u (by omega)] at ih'
      simp only [statefulIter, atOf, List.map_cons, List.map_nil]
      rw [ih', const1_sample ins T u (by omega), reset_sample ins T u (by omega),
        start_sample ins T u (by omega), reg1_primitive]
      conv_rhs => rw [wordReg1]
      cases wordReg1 (stS ins) (rsS ins) u <;> cases rsS ins u <;> cases stS ins u <;> rfl
  -- Register 3 tracks `wordReg3`.
  have hr3 : ∀ u ≤ T,
      (swRunReg3 ins T)[u]?.getD none =
        (wordReg3 (stS ins) (spS ins) (rsS ins) u).map bit := by
    intro u hu
    induction u with
    | zero =>
      rw [h3 0 hu]
      simp [statefulIter, atOf, Prim.initState, const8_eq_const1,
        const1_sample ins T 0 hu, wordReg3, bit, boolTy, Casper.Fixed.toBits]
    | succ u ih =>
      rw [h3 (u + 1) hu]
      have ih' := ih (by omega)
      rw [h3 u (by omega)] at ih'
      simp only [statefulIter, atOf, List.map_cons, List.map_nil]
      rw [ih', const8_eq_const1, const1_sample ins T u (by omega),
        stop_sample ins T u (by omega), reg3_primitive,
        logical1_sample_low ins T u (by omega)]
      conv_rhs => rw [wordReg3]
      cases wordReg3 (stS ins) (spS ins) (rsS ins) u <;> cases spS ins u <;>
        cases orLow (stS ins u) (rsS ins u) <;> rfl
  -- The AND gate tracks `wordEnable`.
  have hen : ∀ u ≤ T,
      (swRunLogical ins T)[u]?.getD none =
        (wordEnable (stS ins) (spS ins) (rsS ins) u).map bit := by
    intro u hu
    rw [logical_sample ins T u hu, hr1 u hu, hr3 u hu, and_gate_primitive]
    unfold wordEnable
    cases wordReg3 (stS ins) (spS ins) (rsS ins) u <;>
      cases wordReg1 (stS ins) (rsS ins) u <;> rfl
  -- The counter tracks `wordCount`.
  have hcnt : ∀ u ≤ T,
      (swRunCounter ins T)[u]?.getD none =
        WordContract (stS ins) (spS ins) (rsS ins) u := by
    intro u hu
    induction u with
    | zero =>
      rw [hc 0 hu]
      simp [statefulIter, Prim.initState, WordContract, wordCount, counterCfg, countWord, countTy]
    | succ u ih =>
      rw [hc (u + 1) hu]
      have ih' := ih (by omega)
      rw [hc u (by omega)] at ih'
      simp only [statefulIter, atOf, List.map_cons, List.map_nil]
      rw [ih', reset_sample ins T u (by omega), hen u (by omega)]
      unfold WordContract
      rw [counter_primitive]
      conv_rhs => rw [wordCount]
      cases wordCount (stS ins) (spS ins) (rsS ins) u <;> cases rsS ins u <;>
        cases wordEnable (stS ins) (spS ins) (rsS ins) u <;> rfl
  simpa using hcnt t ht

/-! ## Prefix causality of the word contract & agreement with `Netlist.eval` / `Netlist.out` -/

private theorem wordReg1_prefix {st1 rs1 st2 rs2 : ℕ → Option TV} (t : ℕ)
    (hst : ∀ u < t, st1 u = st2 u) (hrs : ∀ u < t, rs1 u = rs2 u) :
    wordReg1 st1 rs1 t = wordReg1 st2 rs2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordReg1, ih (fun u hu => hst u (by omega)) (fun u hu => hrs u (by omega)),
      hst t (by omega), hrs t (by omega)]

private theorem wordReg3_prefix {st1 sp1 rs1 st2 sp2 rs2 : ℕ → Option TV} (t : ℕ)
    (hst : ∀ u < t, st1 u = st2 u) (hsp : ∀ u < t, sp1 u = sp2 u)
    (hrs : ∀ u < t, rs1 u = rs2 u) :
    wordReg3 st1 sp1 rs1 t = wordReg3 st2 sp2 rs2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordReg3, ih (fun u hu => hst u (by omega)) (fun u hu => hsp u (by omega))
      (fun u hu => hrs u (by omega)), hst t (by omega), hsp t (by omega), hrs t (by omega)]

private theorem wordEnable_prefix {st1 sp1 rs1 st2 sp2 rs2 : ℕ → Option TV} (t : ℕ)
    (hst : ∀ u < t, st1 u = st2 u) (hsp : ∀ u < t, sp1 u = sp2 u)
    (hrs : ∀ u < t, rs1 u = rs2 u) :
    wordEnable st1 sp1 rs1 t = wordEnable st2 sp2 rs2 t := by
  simp only [wordEnable, wordReg1_prefix t hst hrs, wordReg3_prefix t hst hsp hrs]

private theorem wordCount_prefix {st1 sp1 rs1 st2 sp2 rs2 : ℕ → Option TV} (t : ℕ)
    (hst : ∀ u < t, st1 u = st2 u) (hsp : ∀ u < t, sp1 u = sp2 u)
    (hrs : ∀ u < t, rs1 u = rs2 u) :
    wordCount st1 sp1 rs1 t = wordCount st2 sp2 rs2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [wordCount, ih (fun u hu => hst u (by omega)) (fun u hu => hsp u (by omega))
      (fun u hu => hrs u (by omega)), hrs t (by omega),
      wordEnable_prefix t (fun u hu => hst u (by omega)) (fun u hu => hsp u (by omega))
        (fun u hu => hrs u (by omega))]

theorem netlist_run_eq_eval (ins : Array (Array (Option TV))) (T t f : ℕ)
    (ht : t ≤ T) (hf : fuel t ≤ f) :
    (((drawing.run ins T)[0]?.bind (·[t]?)).getD none) =
      drawing.eval (fun p u => (ins[p - 1]?.bind (·[u]?)).getD none) f t .out 1 := by
  rw [netlist_run_contract ins T t ht]
  exact (family_contract .fixed (fun p u => (ins[p - 1]?.bind (·[u]?)).getD none) t f hf).symm

theorem netlist_out_eq_eval (inp : ℕ → ℕ → Option TV) (f_out f t : ℕ)
    (hf : fuel t ≤ f) :
    drawing.out inp f_out 1 t = drawing.eval inp f t .out 1 := by
  let ins := (List.range 3).toArray.map fun k =>
    (List.range (t + 1)).toArray.map fun t' => inp (k + 1) t'
  change (((drawing.run ins t)[0]?.bind (·[t]?)).getD none) = _
  rw [netlist_run_contract ins t t (Nat.le_refl t),
    show WordContract (fun u => (ins[0]?.bind (·[u]?)).getD none)
        (fun u => (ins[1]?.bind (·[u]?)).getD none)
        (fun u => (ins[2]?.bind (·[u]?)).getD none) t =
      WordContract (inp 1) (inp 2) (inp 3) t from by
      unfold WordContract
      congr 1
      exact wordCount_prefix t
        (fun u hu => by simp [ins, show u < t + 1 by omega])
        (fun u hu => by simp [ins, show u < t + 1 by omega])
        (fun u hu => by simp [ins, show u < t + 1 by omega])]
  exact (family_contract .fixed inp t f hf).symm

theorem netlist_run_prefix (ins : Array (Array (Option TV))) (T U t : ℕ)
    (hT : t ≤ T) (hU : t ≤ U) :
    (((drawing.run ins T)[0]?.bind (·[t]?)).getD none) =
      (((drawing.run ins U)[0]?.bind (·[t]?)).getD none) := by
  rw [netlist_run_contract ins T t hT, netlist_run_contract ins U t hU]

end Casper.Blocks.Stopwatch
