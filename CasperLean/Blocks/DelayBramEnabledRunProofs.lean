/- Actual optional-stream runner for the generated enabled BRAM delay. -/
import CasperLean.Blocks.DelayBramEnabledProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Input prefix retained by the actual inport runner. Input indices are zero-based. -/
def delayBramEnabledInputStream (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def delayBramEnabledCounterStream (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  ((countLimitedSem (delayBramBitwidth D) (D-L-1) true
    #[delayBramEnabledInputStream ins T 1] T)[0]?).getD (Array.replicate (T+1) none)

/-- The actual RAM receives the same enable as both write and read enable. -/
def delayBramEnabledRamStream (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  ((spramSem (2^delayBramBitwidth D) 1 true
    #[delayBramEnabledCounterStream D L ins T,delayBramEnabledInputStream ins T 0,
      delayBramEnabledInputStream ins T 1,delayBramEnabledInputStream ins T 1] T)[0]?).getD
    (Array.replicate (T+1) none)

/-- A prefix of the emitted enabled-register chain, starting at the actual RAM. -/
def delayBramEnabledStageStream (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    ℕ → Array (Option TV)
  | 0 => delayBramEnabledRamStream D L ins T
  | k+1 => ((delayEnSem
      #[delayBramEnabledStageStream D L ins T k,delayBramEnabledInputStream ins T 1] T)[0]?).getD
      (Array.replicate (T+1) none)

/-- Exact optional output after the generated L-1 enabled delay children. -/
def delayBramEnabledRunStream (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) := delayBramEnabledStageStream D L ins T (L-1)

private def dberStream (D L : ℕ) (ins : Array (Array (Option TV))) (T i : ℕ) : Array (Option TV) :=
  if i = 0 then delayBramEnabledInputStream ins T 0
  else if i = 1 then delayBramEnabledInputStream ins T 1
  else if i = 2 then delayBramEnabledCounterStream D L ins T
  else if i = 3 then delayBramEnabledRamStream D L ins T
  else if i < L+3 then delayBramEnabledStageStream D L ins T (i-3)
  else delayBramEnabledRunStream D L ins T

private def dberTable (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Array (Option TV))) :=
  (List.range (L+4)).toArray.map fun i => #[dberStream D L ins T i]

@[simp] private theorem dberTable_size (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (dberTable D L ins T).size = L+4 := by simp [dberTable]

private theorem dberTable_get (D L : ℕ) (ins : Array (Array (Option TV))) (T i : ℕ)
    (hi : i < L+4) :
    (dberTable D L ins T)[i]! = #[dberStream D L ins T i] := by simp [dberTable,hi]

private theorem dberPrim (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (i : ℕ) (hi : i < L+4) :
    runPrim (delayBramEnabledDrawing D L dsp) i = delayBramEnabledPrim D L dsp i := by
  simp [runPrim,delayBramEnabledDrawing_block D L dsp hL i hi]

private theorem dberBlock_counter (D L : ℕ) (dsp : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (delayBramEnabledCounter D L dsp) [delayBramEnabledInputStream ins T 1] =
      #[delayBramEnabledCounterStream D L ins T] := by
  simp [runBlockStreams,delayBramEnabledCounter,delayBramEnabledCounterStream]

private theorem dberBlock_ram (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T (delayBramEnabledRam D)
      [delayBramEnabledCounterStream D L ins T,delayBramEnabledInputStream ins T 0,
       delayBramEnabledInputStream ins T 1,delayBramEnabledInputStream ins T 1] =
      #[delayBramEnabledRamStream D L ins T] := by
  simp [runBlockStreams,delayBramEnabledRam,delayBramEnabledRamStream]

private theorem dberBlock_register (D L k : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    runBlockStreams ins T delayBramEnabledRegister
      [delayBramEnabledStageStream D L ins T k,delayBramEnabledInputStream ins T 1] =
      #[delayBramEnabledStageStream D L ins T (k+1)] := by
  simp [runBlockStreams,delayBramEnabledRegister,delayBramEnabledStageStream]

private def dberSources (L i : ℕ) : List ℕ :=
  if i < 2 then [] else if i = 2 then [1] else if i = 3 then [2,0,1,1]
  else if i < L+3 then [i-1,1] else [L+2]

private theorem dberStream_stage (D L : ℕ) (ins : Array (Array (Option TV))) (T k : ℕ)
    (hk : k < L) : dberStream D L ins T (k+3) = delayBramEnabledStageStream D L ins T k := by
  cases k with
  | zero => simp [dberStream,delayBramEnabledStageStream]
  | succ k => simp [dberStream,show k+1+3 < L+3 by omega]

private theorem dberSources_bounds (L i s : ℕ) (_hL : 2 ≤ L) (hi : i < L+4)
    (hs : s ∈ dberSources L i) : s < i := by
  unfold dberSources at hs
  split_ifs at hs <;> simp at hs <;> omega

private theorem dberSources_arity (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (i : ℕ) (hi : i < L+4) :
    (runPrim (delayBramEnabledDrawing D L dsp) i).arity = (dberSources L i).length := by
  rw [dberPrim D L dsp hL i hi]
  by_cases hi4 : i < 4
  · interval_cases i <;> simp [delayBramEnabledPrim,dberSources,delayBramEnabledCounter,
      delayBramEnabledRam,Prim.arity]
  · simp [delayBramEnabledPrim,dberSources,show ¬ i < 2 by omega,
      show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega]
    split_ifs <;> rfl

private theorem dberDrivers (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (i : ℕ) (hi : i < L+4) :
    (runDrivers (delayBramEnabledDrawing D L dsp))[i]? =
      some ((dberSources L i).map fun s => some (s,1)).toArray := by
  have hf0 := delayBramEnabledDrawing_find D L dsp hL 0 (by omega)
  have hf1 := delayBramEnabledDrawing_find D L dsp hL 1 (by omega)
  have hf2 := delayBramEnabledDrawing_find D L dsp hL 2 (by omega)
  simp [delayBramEnabledNode] at hf0 hf1 hf2
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,
    delayBramEnabledDrawing_block D L dsp hL i hi,Option.map_some]
  by_cases hi4 : i < 4
  · interval_cases i <;>
      simp [delayBramEnabledNode,delayBramEnabledPrim,dberSources,delayBramEnabledCounter,
        delayBramEnabledRam,Prim.arity,List.range_succ,
        delayBramEnabled_driver_counter,delayBramEnabled_driver_ram_addr,
        delayBramEnabled_driver_ram_data,delayBramEnabled_driver_ram_write,
        delayBramEnabled_driver_ram_enable,hf0,hf1,hf2]
  · by_cases hreg : i < L+3
    · obtain ⟨k,rfl⟩ : ∃ k, i = k+4 := ⟨i-4,by omega⟩
      have hk : k < L-1 := by omega
      have hprev := delayBramEnabledDrawing_find D L dsp hL (k+3) (by omega)
      have hnode : delayBramEnabledNode L (k+3) = if k = 0 then .ram else .d k := by
        cases k with
        | zero => simp [delayBramEnabledNode]
        | succ k => simp [delayBramEnabledNode,show k+1+3 < L+3 by omega]
      rw [hnode] at hprev
      simp only [List.findIdx?_toArray] at hprev
      simp [delayBramEnabledNode,delayBramEnabledPrim,dberSources,hreg,
        delayBramEnabledRegister,Prim.arity,List.range_succ,
        delayBramEnabled_driver_register_data D L k dsp hk,
        delayBramEnabled_driver_register_enable D L k dsp hk,hf1,hprev]
    · have he : i = L+3 := by omega
      subst i
      have hprev := delayBramEnabledDrawing_find D L dsp hL (L+2) (by omega)
      have hnode : delayBramEnabledNode L (L+2) = .d (L-1) := by
        simp [delayBramEnabledNode,show L+2 ≠ 1 by omega,
          show L+2 ≠ 3 by omega,show L ≠ 0 by omega]
      rw [hnode] at hprev
      simp only [List.findIdx?_toArray] at hprev
      simp [delayBramEnabledNode,delayBramEnabledPrim,dberSources,
        show ¬ L+3 < 2 by omega,show L+3 ≠ 1 by omega,
        show L+3 ≠ 2 by omega,show L ≠ 0 by omega,Prim.arity,List.range_succ,
        delayBramEnabled_driver_out,hprev]

private theorem dberInputs (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (ins : Array (Array (Option TV))) (T i : ℕ) (hi : i < L+4)
    (hd : (runDrivers (delayBramEnabledDrawing D L dsp))[i]? =
      some ((dberSources L i).map fun s => some (s,1)).toArray) :
    runInputs (delayBramEnabledDrawing D L dsp) T ((dberTable D L ins T).map some) i =
      some ((dberSources L i).map (dberStream D L ins T)) := by
  unfold runInputs
  rw [dberSources_arity D L dsp hL i hi]
  have hd' : (runDrivers (delayBramEnabledDrawing D L dsp))[i]! =
      ((dberSources L i).map fun s => some (s,1)).toArray := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hd]
  rw [hd']
  have htab (k : ℕ) (hk : k < (dberTable D L ins T).size) :
      (dberTable D L ins T)[k] = #[dberStream D L ins T k] := by
    simp [dberTable]
  by_cases hi4 : i < 4
  · interval_cases i <;>
      simp [dberSources,htab,show 1 < L+4 by omega,show 2 < L+4 by omega,List.range_succ]
  · by_cases hreg : i < L+3
    · have hp : i-1 < L+4 := by omega
      simp [dberSources,show ¬ i < 2 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,hreg,
        htab,hp,show 1 < L+4 by omega,List.range_succ]
    · simp [dberSources,show ¬ i < 2 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,hreg,
        htab,List.range_succ]

private theorem dberTopological (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) :
    RunTopological (delayBramEnabledDrawing D L dsp) := by
  intro i hi j hj src port hd
  have hi' : i < L+4 := by simpa [delayBramEnabledDrawing_length D L dsp hL] using hi
  have hj' : j < (dberSources L i).length := by
    simpa [dberSources_arity D L dsp hL i hi'] using hj
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,dberDrivers D L dsp hL i hi',
    Option.getD_some,List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem hj',
    Option.map_some,Option.some.injEq,Prod.mk.injEq] at hd
  have hs : src ∈ dberSources L i := by rw [← hd.1]; exact List.getElem_mem hj'
  exact dberSources_bounds L i src hL hi' hs

private theorem dberEquations (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (delayBramEnabledDrawing D L dsp) ins T (dberTable D L ins T) := by
  intro i hi
  have hi' : i < L+4 := by simpa using hi
  refine ⟨_,dberInputs D L dsp hL ins T i hi' (dberDrivers D L dsp hL i hi'),?_⟩
  have hh := dberTable_get D L ins T i hi'
  rw [getElem!_pos _ i hi] at hh
  rw [hh,dberPrim D L dsp hL i hi']
  by_cases hi4 : i < 4
  · interval_cases i
    · simp [dberStream,delayBramEnabledPrim,runBlockStreams,delayBramEnabledInputStream]
    · simp [dberStream,delayBramEnabledPrim,runBlockStreams,delayBramEnabledInputStream]
    · simpa [dberStream,dberSources,delayBramEnabledPrim] using (dberBlock_counter D L dsp ins T).symm
    · simpa [dberStream,dberSources,delayBramEnabledPrim] using (dberBlock_ram D L ins T).symm
  · by_cases hreg : i < L+3
    · obtain ⟨k,rfl⟩ : ∃ k, i = k+4 := ⟨i-4,by omega⟩
      have hk : k < L := by omega
      simp [dberSources,delayBramEnabledPrim,hreg]
      rw [dberStream_stage D L ins T k hk]
      simpa [dberStream,hreg] using (dberBlock_register D L k ins T).symm
    · have hiout : i = L+3 := by omega
      subst i
      simp [dberSources,delayBramEnabledPrim,show ¬ L+3 < 2 by omega,
        show L+3 ≠ 1 by omega,show L+3 ≠ 2 by omega,
        show L ≠ 0 by omega,show L ≠ 1 by omega,dberStream,runBlockStreams,delayBramEnabledRunStream]

private theorem dberSchedule (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (delayBramEnabledDrawing D L dsp) ins T = (dberTable D L ins T).map some := by
  let table := dberTable D L ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (delayBramEnabledDrawing D L dsp).blocks.length none else table.map some
  have hs := runSchedule_of_scans (delayBramEnabledDrawing D L dsp) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (delayBramEnabledDrawing D L dsp) ins T table
        (by simp [table,delayBramEnabledDrawing_length D L dsp hL]) (dberTopological D L dsp hL)
        (dberEquations D L dsp hL ins T) (by rw [delayBramEnabledDrawing_length D L dsp hL]; omega))
    (by simp [states,table,delayBramEnabledDrawing_length D L dsp hL])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table,delayBramEnabledDrawing_length D L dsp hL] using hi)]
      simp)
  simpa [states,table] using hs

private theorem dberFoldZeros (n : ℕ) : (List.replicate n (0:ℕ)).foldl max 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

private theorem dberCollect (D L T : ℕ) (dsp : Bool) (hL : 2 ≤ L) (st : RunState) :
    runCollect (delayBramEnabledDrawing D L dsp) T st =
      #[((st[L+3]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,delayBramEnabledDrawing,delayBramEnabledCounter,delayBramEnabledRam,
    delayBramEnabledRegister,List.map_map,Function.comp_def,List.findIdx?_cons,
    List.findIdx?_append,dberFoldZeros,show L-1+1+1+1+1 = L+3 by omega]

/-- One actual topological scan computes the entire enabled BRAM drawing.
No presence, fixed-type, or enable-value assumptions are needed. -/
theorem delayBramEnabledDrawing_run (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayBramEnabledDrawing D L dsp).run ins T = #[delayBramEnabledRunStream D L ins T] := by
  rw [run_eq_schedule,dberSchedule D L dsp hL ins T,dberCollect D L T dsp hL]
  simp [dberTable,dberStream,show L ≠ 0 by omega,delayBramEnabledRunStream]

/-- Exact full-stream semantics of the actual successful generator. -/
theorem delayBramEnabled_sem (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) (hD : L+1 < D)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (delayBram (delayBramEnabledParams D L dsp)) ins T =
      #[delayBramEnabledRunStream D L ins T] := by
  rw [delayBramEnabled_generate D L dsp hL hD]
  exact delayBramEnabledDrawing_run D L dsp hL ins T

/-- The two physical inports materialized by `Netlist.out`. -/
def delayBramEnabledOutInputs (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (inp 1),(List.range (T+1)).toArray.map (inp 2)]

/-- Actual output-port semantics, preserving all optional input and child-library behavior. -/
theorem delayBramEnabled_out (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    (delayBramEnabledDrawing D L dsp).out inp fuel 1 t =
      ((delayBramEnabledRunStream D L (delayBramEnabledOutInputs inp t) t)[t]?).getD none := by
  have h : (delayBramEnabledDrawing D L dsp).out inp fuel 1 t =
      (((delayBramEnabledDrawing D L dsp).run (delayBramEnabledOutInputs inp t) t)[0]?.bind (·[t]?)).getD none := by
    simp [Netlist.out,delayBramEnabledDrawing,delayBramEnabledCounter,delayBramEnabledRam,
      delayBramEnabledRegister,List.filterMap_map,delayBramEnabledOutInputs,
      show Array.range 2 = #[0,1] from rfl]
  rw [h,delayBramEnabledDrawing_run D L dsp hL]
  simp

end Casper.Blocks
