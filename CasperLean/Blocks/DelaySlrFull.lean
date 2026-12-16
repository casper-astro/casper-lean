/-
Complete resolved-integer family for casper_library/delay_slr_init.m at
6989d899ee09873333fdad1b6c182869bcfa027f. The child is the existing executable
Xilinx Delay model; the source-to-netlist transcription is reviewed separately.
-/
import CasperLean.Blocks.DelaySlrComplete
import CasperLean.Blocks.BusDelayCompleteOptional

namespace Casper.Blocks
open Casper.HW

/-- Resolved library-mask defaults, not the initializer's fallback defaults.
Raw MATLAB expressions and noninteger values are outside this frontend. -/
structure DelaySlrP where
  delayLen : ℤ := 0
  async : Bool := false
  deriving Repr

inductive DelaySlrFullV | din | dvi | dly | dout
  deriving DecidableEq, Repr

/-- Both positive-delay drawings. Zero returns before creating any ports,
including when async is selected. `true` on `.delay` is register retiming. -/
def delaySlrFull (D : ℕ) (async : Bool) : Netlist DelaySlrFullV :=
  if D = 0 then Netlist.mk [] [] (fun _ => "")
  else if async then
    Netlist.mk
      [(.din,.inport 1),(.dvi,.inport 2),
       (.dly,.lib "xbsIndex_r4/Delay"
         [("latency",toString D),("en","on"),("reg_retiming","on")]
         2 1 (delayEnLSem D)),(.dout,.outport 1)]
      [⟨.din,1,.dly,1⟩,⟨.dvi,1,.dly,2⟩,⟨.dly,1,.dout,1⟩]
      (fun | .din => "din" | .dvi => "dvi" | .dly => "dly" | .dout => "dout")
  else
    Netlist.mk [(.din,.inport 1),(.dly,.delay D true),(.dout,.outport 1)]
      [⟨.din,1,.dly,1⟩,⟨.dly,1,.dout,1⟩]
      (fun | .din => "din" | .dvi => "dvi" | .dly => "dly" | .dout => "dout")

/-- Integer-domain adapter. Negative latency is rejected; this diagnostic is
the Lean adapter's text, not a claim about the vendor's error wording. -/
def delaySlrChecked (p : DelaySlrP) : Except String (Netlist DelaySlrFullV) :=
  if p.delayLen < 0 then .error "delay_slr: negative resolved latency"
  else .ok (delaySlrFull p.delayLen.toNat p.async)

/-- An independent input-history specification, including optional data.
Enabled startup is a present typed zero; admitting `none` is a different event.
Ordinary delay retains the core model's current-presence gate. -/
def delaySlrSpec (D : ℕ) (async : Bool) (ins : Array (Array (Option TV)))
    (t : ℕ) : Option TV :=
  if D = 0 then none
  else if async then
    servicedOutput D (some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩)
      (delayEnInput ins 0) (delayEnEnabled ins) t
  else do
    let now ← delayEnInput ins 0 t
    if D ≤ t then delayEnInput ins 0 (t-D) else some {now with bits := 0}

def delaySlrPortPrefix (ins : Array (Array (Option TV))) (T j : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map (delayEnInput ins j)

@[simp] theorem delaySlrFull_zero (async : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrFull 0 async).run ins T = #[] := by
  simp [delaySlrFull,Netlist.run]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem delaySlrFull_sync_run (D : ℕ) (hD : D ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrFull D false).run ins T = #[delaySlrPrefix D ins T] := by
  have hf : ∀ (i : ℕ) (h : i < 3), [false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp [hf,Netlist.run,delaySlrFull,hD,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,delaySlrPrefix]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem delaySlrFull_async_run (D : ℕ) (hD : D ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrFull D true).run ins T =
      #[(delayEnLSem D #[delaySlrPortPrefix ins T 0,delaySlrPortPrefix ins T 1] T)[0]?.getD
        (Array.replicate (T+1) none)] := by
  unfold delaySlrFull
  generalize hs : delayEnLSem D = storeSem
  have hi (j : ℕ) : delayEnInput ins j =
      (fun t => (ins[j]?.bind (·[t]?)).getD none) := by
    funext t
    exact delayEnInput_eq_sample ins j t
  have hf : ∀ (i : ℕ) (h : i < 4), [false,false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,hD,Netlist.driver,Prim.arity,Prim.outPorts,
    Prim.stateful,Prim.latency,List.range_succ,List.findIdx?_cons,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,delaySlrPortPrefix,
    hi]

/-- A positive enabled chain has exactly one complete output prefix. -/
theorem delaySlr_enabled_prefix (D : ℕ) (hD : D ≠ 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    delayEnLSem D ins T =
      #[(List.range (T+1)).toArray.map fun t =>
        servicedOutput D (some ⟨optionalBootTy (delayEnInput ins 0 0),0⟩)
          (delayEnInput ins 0) (delayEnEnabled ins) t] := by
  cases D with
  | zero => contradiction
  | succ D =>
    have hr := delayEnLSem_succ D ins T
    rw [delayEnSem_eq] at hr
    rw [hr]
    apply Array.singleton_inj.mpr
    apply Array.map_congr_left
    intro t ht
    have ht' : t < T+1 := by simpa using ht
    have h := delayEnLSem_serviced (D+1) ins T t (by omega)
    rw [hr] at h
    simpa [delayEnInput,ht'] using h

theorem delaySlr_normalize_data (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput #[delaySlrPortPrefix ins T 0,delaySlrPortPrefix ins T 1] 0 t =
      delayEnInput ins 0 t := by
  simp [delayEnInput,delaySlrPortPrefix,show t < T+1 by omega]

theorem delaySlr_normalize_enable (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    delayEnEnabled #[delaySlrPortPrefix ins T 0,delaySlrPortPrefix ins T 1] t =
      delayEnEnabled ins t := by
  simp [delayEnEnabled,delayEnInput,delaySlrPortPrefix,show t < T+1 by omega]

/-- Whole-array actual-run contract for every represented natural latency,
both modes, every finite horizon, and arbitrary optional input arrays. -/
theorem delaySlrFull_run (D : ℕ) (async : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrFull D async).run ins T =
      if D = 0 then #[]
      else #[(List.range (T+1)).toArray.map (delaySlrSpec D async ins)] := by
  by_cases hD : D = 0
  · subst D
    simp
  · rw [ite_eq_right hD]
    cases async with
    | false =>
      rw [delaySlrFull_sync_run D hD]
      apply Array.singleton_inj.mpr
      unfold delaySlrPrefix
      apply Array.map_congr_left
      intro t ht
      have ht' : t < T+1 := by simpa using ht
      have hsub : t-D < T+1 := by omega
      simp [delaySlrSpec,hD,delayEnInput_eq_sample,ht',hsub]
    | true =>
      rw [delaySlrFull_async_run D hD,delaySlr_enabled_prefix D hD]
      simp only [Array.getElem?_singleton,↓reduceIte,Option.getD_some]
      apply Array.singleton_inj.mpr
      apply Array.map_congr_left
      intro t ht
      have ht' : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
      simp only [delaySlrSpec,hD,↓reduceIte]
      rw [delaySlr_normalize_data ins T 0 (by omega)]
      apply servicedOutput_congr
      · intro s hs
        exact delaySlr_normalize_data ins T s (by omega)
      · intro s hs
        exact delaySlr_normalize_enable ins T s (by omega)

theorem delaySlrFull_sample (D : ℕ) (async : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((delaySlrFull D async).run ins T) 0 t = delaySlrSpec D async ins t := by
  rw [delaySlrFull_run]
  by_cases hD : D = 0
  · simp [hD,delayEnInput,delaySlrSpec]
  · simp [hD,delayEnInput,show t < T+1 by omega]

/-- Exact output arity and duration, including the empty zero-delay mode. -/
theorem delaySlrFull_shape (D : ℕ) (async : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ((delaySlrFull D async).run ins T).size = (if D=0 then 0 else 1) ∧
    ∀ stream ∈ (delaySlrFull D async).run ins T, stream.size = T+1 := by
  rw [delaySlrFull_run]
  by_cases hD : D = 0 <;> simp [hD]

/-- Extending the evaluated horizon does not change any already available
output sample. The independent history specification has no horizon parameter. -/
theorem delaySlrFull_prefix_consistent (D : ℕ) (async : Bool)
    (ins : Array (Array (Option TV))) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    delayEnInput ((delaySlrFull D async).run ins T) 0 t =
      delayEnInput ((delaySlrFull D async).run ins U) 0 t := by
  rw [delaySlrFull_sample D async ins T t ht,delaySlrFull_sample D async ins U t hu]

/-- The previously used synchronous child and the new family agree on every
actual run, including missing data and the zero-delay empty case. -/
theorem delaySlrFull_sync_compatible (D : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (delaySlrFull D false).run ins T = (delaySlrSync D).run ins T := by
  by_cases hD : D=0
  · subst D
    simp
  · rw [delaySlrFull_sync_run D hD,delaySlrSync_run D hD]

theorem delaySlrChecked_negative (p : DelaySlrP) (hp : p.delayLen < 0) :
    delaySlrChecked p = .error "delay_slr: negative resolved latency" := by
  simp [delaySlrChecked,hp]

theorem delaySlrChecked_nonnegative (p : DelaySlrP) (hp : 0 ≤ p.delayLen) :
    delaySlrChecked p = .ok (delaySlrFull p.delayLen.toNat p.async) := by
  simp [delaySlrChecked,show ¬p.delayLen < 0 by omega]

/-- No validity premise hides a represented integer configuration: negative
lengths reject and all nonnegative lengths have the complete prefix contract. -/
theorem delaySlrChecked_sem (p : DelaySlrP) (fuel : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (delaySlrChecked p) ins T =
      if p.delayLen < 0 then #[]
      else if p.delayLen = 0 then #[]
      else #[(List.range (T+1)).toArray.map (delaySlrSpec p.delayLen.toNat p.async ins)] := by
  by_cases hn : p.delayLen < 0
  · simp [delaySlrChecked,hn,Netlist.sem]
  · have hz : p.delayLen.toNat = 0 ↔ p.delayLen = 0 := by omega
    simp [delaySlrChecked,hn,Netlist.sem,delaySlrFull_run,hz]

end Casper.Blocks
