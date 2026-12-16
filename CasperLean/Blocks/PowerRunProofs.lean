import CasperLean.Blocks.PowerProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private abbrev PwrStream := Array (Option TV)
private abbrev PwrOutputs := Array PwrStream
private def pwrNone (T : ℕ) : PwrStream := Array.replicate (T+1) none
private def pwrIn (ins : Array PwrStream) (T : ℕ) : PwrStream :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none
private def pwrSplit (p : PowerP) (ins : Array PwrStream) (T : ℕ) : PwrOutputs :=
  runBlockStreams ins T (powerSplit p.bitWidth) [pwrIn ins T]
private def pwrPart (p : PowerP) (ins : Array PwrStream) (T q : ℕ) : PwrStream :=
  (pwrSplit p ins T)[q]?.getD (pwrNone T)
private def pwrSquare (p : PowerP) (ins : Array PwrStream) (T q : ℕ) : PwrOutputs :=
  runBlockStreams ins T (.mult p.multLatency false true) [pwrPart p ins T q,pwrPart p ins T q]
private def pwrSquareStream (p : PowerP) (ins : Array PwrStream) (T q : ℕ) : PwrStream :=
  (pwrSquare p ins T q)[0]?.getD (pwrNone T)
private def pwrAdd (p : PowerP) (ins : Array PwrStream) (T : ℕ) : PwrOutputs :=
  runBlockStreams ins T
    (.addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth:ℤ)) .truncate .wrap p.addLatency)
    [pwrSquareStream p ins T 0,pwrSquareStream p ins T 1]
private def pwrAddStream (p : PowerP) (ins : Array PwrStream) (T : ℕ) : PwrStream :=
  (pwrAdd p ins T)[0]?.getD (pwrNone T)
private def pwrTable (p : PowerP) (ins : Array PwrStream) (T : ℕ) : Array PwrOutputs :=
  #[#[pwrIn ins T],pwrSplit p ins T,pwrSquare p ins T 0,pwrSquare p ins T 1,
    pwrAdd p ins T,#[pwrAddStream p ins T]]

private theorem pwr_len (p : PowerP) : (powerDrawing p).blocks.length = 6 := rfl
private theorem pwr_table_size (p : PowerP) (ins : Array PwrStream) (T : ℕ) :
    (pwrTable p ins T).size = 6 := rfl

private theorem pwr_prim (p : PowerP) (i : ℕ) (hi : i < 6) :
    runPrim (powerDrawing p) i =
      if i = 0 then .inport 1 else if i = 1 then powerSplit p.bitWidth else
      if i = 2 ∨ i = 3 then .mult p.multLatency false true else
      if i = 4 then .addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth:ℤ))
          .truncate .wrap p.addLatency else .outport 1 := by
  interval_cases i <;> simp [runPrim,powerDrawing,powerSplit]

set_option maxRecDepth 4096 in
private theorem pwr_drivers_eq (p : PowerP) :
    runDrivers (powerDrawing p) =
      #[#[],#[some (0,1)],#[some (1,1),some (1,1)],#[some (1,2),some (1,2)],
        #[some (2,1),some (3,1)],#[some (4,1)]] := by
  simp [runDrivers,powerDrawing,Netlist.driver,Prim.arity,powerSplit,List.findIdx?_cons,List.find?_cons,List.range_succ]


private theorem pwr_topological (p : PowerP) : RunTopological (powerDrawing p) := by
  intro i hi j hj src port hd
  have hi6 : i < 6 := by simpa [pwr_len] using hi
  have hj2 : j < 2 := by
    rw [pwr_prim p i hi6] at hj
    interval_cases i <;> simp [powerSplit,Prim.arity] at hj <;> omega
  interval_cases i <;> interval_cases j <;>
    simp [pwr_drivers_eq] at hd <;> omega

private theorem pwr_equations (p : PowerP) (ins : Array PwrStream) (T : ℕ) :
    RunEquations (powerDrawing p) ins T (pwrTable p ins T) := by
  intro i hi
  have hi6 : i < 6 := by simpa [pwr_table_size] using hi
  interval_cases i
  · refine ⟨[], ?_, ?_⟩
    · simp [runInputs,pwr_prim,Prim.arity]
    · simp [pwrTable,pwr_prim,pwrIn,runBlockStreams]
  · refine ⟨[pwrIn ins T], ?_, ?_⟩
    · simp [runInputs,pwr_prim,pwr_drivers_eq,pwrTable,Prim.arity,
        powerSplit,List.range_succ]
    · simp [pwrTable,pwr_prim,pwrSplit]
  · refine ⟨[pwrPart p ins T 0,pwrPart p ins T 0], ?_, ?_⟩
    · simp [runInputs,pwr_prim,pwr_drivers_eq,pwrTable,pwrPart,pwrNone,Prim.arity,
        List.range_succ]
    · simp [pwrTable,pwr_prim,pwrSquare]
  · refine ⟨[pwrPart p ins T 1,pwrPart p ins T 1], ?_, ?_⟩
    · simp [runInputs,pwr_prim,pwr_drivers_eq,pwrTable,pwrPart,pwrNone,Prim.arity,
        List.range_succ]
    · simp [pwrTable,pwr_prim,pwrSquare]
  · refine ⟨[pwrSquareStream p ins T 0,pwrSquareStream p ins T 1], ?_, ?_⟩
    · simp [runInputs,pwr_prim,pwr_drivers_eq,pwrTable,pwrSquareStream,pwrNone,
        Prim.arity,List.range_succ]
    · simp [pwrTable,pwr_prim,pwrAdd]
  · refine ⟨[pwrAddStream p ins T], ?_, ?_⟩
    · simp [runInputs,pwr_prim,pwr_drivers_eq,pwrTable,pwrAddStream,pwrNone,
        Prim.arity,List.range_succ]
    · simp [pwrTable,pwr_prim,runBlockStreams,pwrAddStream]


private theorem pwr_schedule (p : PowerP) (ins : Array PwrStream) (T : ℕ) :
    runSchedule (powerDrawing p) ins T = (pwrTable p ins T).map some := by
  let table := pwrTable p ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (powerDrawing p).blocks.length none else table.map some
  have hs := runSchedule_of_scans (powerDrawing p) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (powerDrawing p) ins T table
        (by simp [table,pwr_table_size,pwr_len]) (pwr_topological p)
        (pwr_equations p ins T) (by simp [pwr_len]))
    (by simp [states,table,pwr_table_size,pwr_len])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table,pwr_table_size,pwr_len] using hi)]
      simp)
  simpa [states,table] using hs

private theorem pwr_collect (p : PowerP) (T : ℕ) (st : RunState) :
    runCollect (powerDrawing p) T st =
      #[((st[5]!).bind (·[0]?)).getD (pwrNone T)] := by
  simp [runCollect,powerDrawing,pwrNone,powerSplit,
    List.findIdx?_cons,List.range_succ]

/-- Full optional stream from the actual power drawing, including missing samples. -/
def powerRunStream (p : PowerP) (ins : Array PwrStream) (T : ℕ) : PwrStream :=
  pwrAddStream p ins T

/-- The six-block drawing uses one actual topological runner scan. -/
theorem powerDrawing_run (p : PowerP) (ins : Array PwrStream) (T : ℕ) :
    (powerDrawing p).run ins T = #[powerRunStream p ins T] := by
  rw [run_eq_schedule,pwr_schedule,pwr_collect]
  simp [powerRunStream,pwrTable,pwrAddStream,pwrNone]

/-- Static library graph under `Netlist.sem` (fuel does not affect the optimized runner). -/
theorem power_sem (p : PowerP) (fuel : ℕ) (ins : Array PwrStream) (T : ℕ) :
    Netlist.sem fuel (.ok (powerDrawing p)) ins T = #[powerRunStream p ins T] := by
  exact powerDrawing_run p ins T


private theorem pwrIn_value (ins : Array PwrStream) (T t : ℕ) (ht : t ≤ T) :
    (pwrIn ins T)[t]?.getD none = (ins[0]?.bind (·[t]?)).getD none := by
  simp [pwrIn,show t < T+1 by omega]

private theorem pwr_getD_of_bind_some (a : Array PwrStream) (q t T : ℕ) (v : TV)
    (h : (a[q]?.bind (·[t]?)).getD none = some v) :
    ((a[q]?.getD (pwrNone T))[t]?.getD none) = some v := by
  cases he : a[q]? with
  | none => simp [he] at h
  | some stream => simpa [he] using h

private theorem pwr_map_two_0 (T : ℕ) (f : ℕ → PwrStream) :
    (((List.range 2).toArray.map f)[0]?.getD (Array.replicate (T+1) none)) = f 0 := by
  simp [List.range_succ]
private theorem pwr_map_two_1 (T : ℕ) (f : ℕ → PwrStream) :
    (((List.range 2).toArray.map f)[1]?.getD (Array.replicate (T+1) none)) = f 1 := by
  simp [List.range_succ]

private theorem pwrPart_value (p : PowerP) (ins : Array PwrStream) (T t q : ℕ)
    (ht : t ≤ T) (hq : q < 2) (x : ℕ)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨{w := 2*p.bitWidth},x⟩) :
    (pwrPart p ins T q)[t]?.getD none =
      some (if q = 0 then powerReal p.bitWidth x else powerImag p.bitWidth x) := by
  let child := cToRi p.bitWidth (p.bitWidth-1)
  let input := #[pwrIn ins T]
  have hin : (input[0]?.bind (·[t]?)).getD none = some ⟨{w := 2*p.bitWidth},x⟩ := by
    simpa [input,pwrIn_value ins T t ht] using hx
  cases q with
  | zero =>
    have h := cToRi_run_eq_eval_re p.bitWidth (p.bitWidth-1) T t 0 input ht
    have hv := cToRi_eval_re p.bitWidth (p.bitWidth-1)
      (fun port s => (input[port-1]?.bind (·[s]?)).getD none) x t 4 hin (by omega)
    rw [hv] at h
    have hh := pwr_getD_of_bind_some (child.run input T) 0 t T (powerReal p.bitWidth x)
      (by simpa [powerReal] using h)
    simpa only [pwrPart,pwrSplit,powerSplit,runBlockStreams,Netlist.sem,pwrNone,
      pwr_map_two_0,child,input,ite_true] using hh
  | succ k =>
    have hk : k = 0 := by omega
    subst k
    have h := cToRi_run_eq_eval_im p.bitWidth (p.bitWidth-1) T t 0 input ht
    have hv := cToRi_eval_im p.bitWidth (p.bitWidth-1)
      (fun port s => (input[port-1]?.bind (·[s]?)).getD none) x t 4 hin (by omega)
    rw [hv] at h
    have hh := pwr_getD_of_bind_some (child.run input T) 1 t T (powerImag p.bitWidth x)
      (by simpa [powerImag] using h)
    simpa only [pwrPart,pwrSplit,powerSplit,runBlockStreams,Netlist.sem,pwrNone,
      pwr_map_two_1,child,input,Nat.zero_add,one_ne_zero,↓reduceIte] using hh


private theorem pwrSquare_comb (p : PowerP) (b : ℕ) :
    (Prim.mult p.multLatency false true).evalComb
      [⟨{w := p.bitWidth, arith := .signed, bp := (p.bitWidth-1 : ℕ)},b⟩,
       ⟨{w := p.bitWidth, arith := .signed, bp := (p.bitWidth-1 : ℕ)},b⟩] =
      some ⟨powerSquareTy p.bitWidth,powerSquareBits p.bitWidth b⟩ := by
  simp [Prim.evalComb,powerSquareTy,powerSquareBits,TV.val]

private theorem pwrSquare_value (p : PowerP) (ins : Array PwrStream) (T t q : ℕ)
    (ht : t ≤ T) (hq : q < 2) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨{w := 2*p.bitWidth},x s⟩) :
    (pwrSquareStream p ins T q)[t]?.getD none =
      some (powerSquared p.bitWidth
        (fun s => (if q = 0 then powerReal p.bitWidth (x s)
          else powerImag p.bitWidth (x s)).bits) p.multLatency t) := by
  have hp (s : ℕ) (hs : s ≤ T) :
      (pwrPart p ins T q)[s]?.getD none =
        some (if q = 0 then powerReal p.bitWidth (x s)
          else powerImag p.bitWidth (x s)) :=
    pwrPart_value p ins T s q hs hq (x s) (hx s hs)
  have hc (s : ℕ) :
      (Prim.mult p.multLatency false true).evalComb
        [if q = 0 then powerReal p.bitWidth (x s) else powerImag p.bitWidth (x s),
         if q = 0 then powerReal p.bitWidth (x s) else powerImag p.bitWidth (x s)] =
      some ⟨powerSquareTy p.bitWidth,
        powerSquareBits p.bitWidth
          (if q = 0 then powerReal p.bitWidth (x s)
           else powerImag p.bitWidth (x s)).bits⟩ := by
    by_cases hz : q = 0
    · simp [hz,powerReal,pwrSquare_comb]
    · simp [hz,powerImag,pwrSquare_comb]
  by_cases hl : p.multLatency = 0
  · rw [hl] at hc
    simp [pwrSquareStream,pwrSquare,runBlockStreams,Prim.stateful,Prim.latency,
      show t < T+1 by omega,hp t ht,hc,powerSquared,delayed,hl,pwrNone]
  · by_cases hle : p.multLatency ≤ t
    · have hs : t-p.multLatency ≤ T := by omega
      simp [pwrSquareStream,pwrSquare,runBlockStreams,Prim.stateful,Prim.latency,
        show t < T+1 by omega,hp t ht,hp (t-p.multLatency) hs,hc,
        powerSquared,delayed,hl,hle,pwrNone]
    · simp [pwrSquareStream,pwrSquare,runBlockStreams,Prim.stateful,Prim.latency,
        show t < T+1 by omega,hp t ht,hc,powerSquared,delayed,hl,hle,pwrNone]


private theorem pwrAdd_value (p : PowerP) (ins : Array PwrStream) (T t : ℕ)
    (ht : t ≤ T) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨{w := 2*p.bitWidth},x s⟩) :
    (pwrAddStream p ins T)[t]?.getD none = some (powerOutput p x t) := by
  let re := fun s => (powerReal p.bitWidth (x s)).bits
  let im := fun s => (powerImag p.bitWidth (x s)).bits
  let vr := fun s => powerSquared p.bitWidth re p.multLatency s
  let vi := fun s => powerSquared p.bitWidth im p.multLatency s
  have hr (s : ℕ) (hs : s ≤ T) :
      (pwrSquareStream p ins T 0)[s]?.getD none = some (vr s) := by
    simpa [vr,re] using pwrSquare_value p ins T s 0 hs (by omega) x hx
  have hi (s : ℕ) (hs : s ≤ T) :
      (pwrSquareStream p ins T 1)[s]?.getD none = some (vi s) := by
    simpa [vi,im] using pwrSquare_value p ins T s 1 hs (by omega) x hx
  have hc (s : ℕ) :
      (Prim.addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth:ℤ))
        .truncate .wrap p.addLatency).evalComb [vr s,vi s] =
        some (powerSum p.bitWidth (vr s) (vi s)) := by
    exact Prim.evalComb_addSub false .unsigned (2*p.bitWidth+1)
      (2*(p.bitWidth:ℤ)) .truncate .wrap p.addLatency (vr s) (vi s)
  by_cases hl : p.addLatency = 0
  · rw [hl] at hc
    simp [pwrAddStream,pwrAdd,runBlockStreams,Prim.stateful,Prim.latency,
      show t < T+1 by omega,hr t ht,hi t ht,hc,powerOutput,powerSum,hl,delayed,pwrNone]
    rfl
  · by_cases hle : p.addLatency ≤ t
    · have hs : t-p.addLatency ≤ T := by omega
      simp [pwrAddStream,pwrAdd,runBlockStreams,Prim.stateful,Prim.latency,
        show t < T+1 by omega,hr t ht,hi t ht,hr (t-p.addLatency) hs,
        hi (t-p.addLatency) hs,hc,powerOutput,powerSum,hl,hle,delayed,pwrNone]
      rfl
    · simp [pwrAddStream,pwrAdd,runBlockStreams,Prim.stateful,Prim.latency,
        show t < T+1 by omega,hr t ht,hi t ht,hc,powerOutput,powerSum,
        hl,hle,delayed,pwrNone]
      rfl

/-- Fixed-type finite-prefix power semantics of the actual optimized drawing. -/
theorem power_sem_value (p : PowerP) (fuel T t : ℕ) (ins : Array PwrStream)
    (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨{w := 2*p.bitWidth},x s⟩) :
    ((Netlist.sem fuel (.ok (powerDrawing p)) ins T)[0]?.bind (·[t]?)).getD none =
      some (powerOutput p x t) := by
  rw [power_sem]
  simpa [powerRunStream] using pwrAdd_value p ins T t ht x hx


end Casper.Blocks
