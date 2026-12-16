/- The source coefficient-zero twiddle is an independent clocked delay on each physical input. -/
import CasperLean.Blocks.TwiddleSimpleProofs
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact nonempty source drawing, including its extra latency cycle. -/
def twiddleCoeff0Drawing (p : TwiddleP) : Netlist TW where
  blocks := [(.ai,.inport 1),(.bi,.inport 2),(.syncIn,.inport 3),
    (.ao,.outport 1),(.bwo,.outport 2),(.syncOut,.outport 3),
    (.da,.delay p.latencyS true),(.db,.delay p.latencyS true),(.dsync,.delay p.latencyS true)] ++
    (if p.async then [(.en,.inport 4),(.den,.delay p.latencyS true),(.dvalid,.outport 4)] else [])
  wires := [⟨.ai,1,.da,1⟩,⟨.da,1,.ao,1⟩,⟨.bi,1,.db,1⟩,⟨.db,1,.bwo,1⟩,
    ⟨.syncIn,1,.dsync,1⟩,⟨.dsync,1,.syncOut,1⟩] ++
    (if p.async then [⟨.en,1,.den,1⟩,⟨.den,1,.dvalid,1⟩] else [])
  name := twName

theorem twiddleCoeff0Drawing_clean (p : TwiddleP) :
    (twiddleCoeff0Drawing p).clean = twiddleCoeff0Drawing p := by
  apply Netlist.clean_eq_self
  · intro b q hb j hj
    cases ha : p.async <;>
      simp only [twiddleCoeff0Drawing,ha,Bool.false_eq_true,↓reduceIte,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    · rcases hb with h | h | h | h | h | h | h | h | h <;> cases h
      all_goals simp only [Prim.arity] at hj
      all_goals try omega
      all_goals have hj0 : j = 0 := by omega
      all_goals subst j; simp [twiddleCoeff0Drawing,ha,Netlist.driver]
    · rcases hb with (h | h | h | h | h | h | h | h | h) | (h | h | h) <;> cases h
      all_goals simp only [Prim.arity] at hj
      all_goals try omega
      all_goals have hj0 : j = 0 := by omega
      all_goals subst j; simp [twiddleCoeff0Drawing,ha,Netlist.driver]
  · intro b q hb
    cases ha : p.async <;>
      simp only [twiddleCoeff0Drawing,ha,Bool.false_eq_true,↓reduceIte,
        List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    · rcases hb with h | h | h | h | h | h | h | h | h <;>
        cases h <;> simp [twiddleCoeff0Drawing,ha]
    · rcases hb with (h | h | h | h | h | h | h | h | h) | (h | h | h) <;>
        cases h <;> simp [twiddleCoeff0Drawing,ha]

theorem twiddleCoeff0_generate (p : TwiddleP) (hn : 0 < p.nInputs) :
    twiddleCoeff0 p = .ok (twiddleCoeff0Drawing p) := by
  have hz : p.nInputs ≠ 0 := by omega
  simp only [twiddleCoeff0,hz,↓reduceIte]
  change Except.ok (twiddleCoeff0Drawing p).clean = _
  rw [twiddleCoeff0Drawing_clean]

/-- The original empty-mask branch has no blocks or wires. -/
theorem twiddleCoeff0_zero (p : TwiddleP) (hz : p.nInputs = 0) :
    twiddleCoeff0 p = .ok ⟨[],[],twName⟩ := by
  simp only [twiddleCoeff0,hz,↓reduceIte]
  rfl

def twiddleCoeff0Stage (p : TwiddleP) (ins : Array (Array (Option TV))) (T k : ℕ) :
    Array (Array (Option TV)) :=
  runBlockStreams ins T (.delay p.latencyS true) [twiddleSimpleInput ins T k]

def twiddleCoeff0Stream (p : TwiddleP) (ins : Array (Array (Option TV))) (T k : ℕ) :
    Array (Option TV) :=
  (twiddleCoeff0Stage p ins T k)[0]?.getD (Array.replicate (T+1) none)

/-- Optional output streams of the actual delay primitives, with their current-input gating. -/
def twiddleCoeff0Streams (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Option TV)) :=
  if p.async then #[twiddleCoeff0Stream p ins T 0,twiddleCoeff0Stream p ins T 1,
    twiddleCoeff0Stream p ins T 2,twiddleCoeff0Stream p ins T 3]
  else #[twiddleCoeff0Stream p ins T 0,twiddleCoeff0Stream p ins T 1,twiddleCoeff0Stream p ins T 2]

private def tcState1 (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[twiddleSimpleInput ins T 0],some #[twiddleSimpleInput ins T 1],
    some #[twiddleSimpleInput ins T 2],none,none,none,
    some (twiddleCoeff0Stage p ins T 0),some (twiddleCoeff0Stage p ins T 1),
    some (twiddleCoeff0Stage p ins T 2)] ++
    if p.async then #[some #[twiddleSimpleInput ins T 3],some (twiddleCoeff0Stage p ins T 3),
      some #[twiddleCoeff0Stream p ins T 3]] else #[]

private def tcState2 (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[twiddleSimpleInput ins T 0],some #[twiddleSimpleInput ins T 1],
    some #[twiddleSimpleInput ins T 2],some #[twiddleCoeff0Stream p ins T 0],
    some #[twiddleCoeff0Stream p ins T 1],some #[twiddleCoeff0Stream p ins T 2],
    some (twiddleCoeff0Stage p ins T 0),some (twiddleCoeff0Stage p ins T 1),
    some (twiddleCoeff0Stage p ins T 2)] ++
    if p.async then #[some #[twiddleSimpleInput ins T 3],some (twiddleCoeff0Stage p ins T 3),
      some #[twiddleCoeff0Stream p ins T 3]] else #[]

set_option maxRecDepth 4096 in
private theorem tc_scan0 (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (twiddleCoeff0Drawing p) ins T
      (Array.replicate (twiddleCoeff0Drawing p).blocks.length none) = (tcState1 p ins T,true) := by
  rw [runScan_eq_foldl]
  cases ha : p.async <;>
    simp [twiddleCoeff0Drawing,ha,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
      Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,twiddleSimpleInput,
      tcState1,twiddleCoeff0Stage,twiddleCoeff0Stream,
      show (Array.replicate 9 none : RunState) = #[none,none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 12 none : RunState) = #[none,none,none,none,none,none,none,none,none,none,none,none] from rfl]

set_option maxRecDepth 4096 in
private theorem tc_scan1 (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (twiddleCoeff0Drawing p) ins T (tcState1 p ins T) = (tcState2 p ins T,true) := by
  rw [runScan_eq_foldl]
  cases ha : p.async <;>
    simp [twiddleCoeff0Drawing,ha,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
      Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,twiddleSimpleInput,
      tcState1,tcState2,twiddleCoeff0Stage,twiddleCoeff0Stream]

private theorem tc_schedule (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (twiddleCoeff0Drawing p) ins T = tcState2 p ins T := by
  let states := fun k => if k = 0 then Array.replicate (twiddleCoeff0Drawing p).blocks.length none
    else if k = 1 then tcState1 p ins T else tcState2 p ins T
  have h := runSchedule_of_scans (twiddleCoeff0Drawing p) ins T 2 states
    (by simp [twiddleCoeff0Drawing]) (by simp [states])
    (by
      intro i hi
      interval_cases i
      · simpa [states] using tc_scan0 p ins T
      · simpa [states] using tc_scan1 p ins T)
    (by cases ha : p.async <;> simp [states,tcState2,twiddleCoeff0Drawing,ha])
    (by
      intro i hi
      cases ha : p.async <;> simp [twiddleCoeff0Drawing,ha] at hi
      · interval_cases i <;> simp [states,tcState2,ha]
      · interval_cases i <;> simp [states,tcState2,ha])
  simpa [states] using h

/-- Two source-order scans compute the actual data/sync/valid delay streams. -/
theorem twiddleCoeff0Drawing_run (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (twiddleCoeff0Drawing p).run ins T = twiddleCoeff0Streams p ins T := by
  rw [run_eq_schedule,tc_schedule]
  cases ha : p.async <;> simp [runCollect,twiddleCoeff0Drawing,ha,tcState2,twiddleCoeff0Streams,
    List.findIdx?_cons,List.range_succ]

/-- Generated coefficient-zero library semantics, with no input-presence or type restrictions. -/
theorem twiddleCoeff0_sem (p : TwiddleP) (hn : 0 < p.nInputs)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (twiddleCoeff0 p) ins T = twiddleCoeff0Streams p ins T := by
  rw [twiddleCoeff0_generate p hn]
  exact twiddleCoeff0Drawing_run p ins T

/-- Empty masks produce no physical output streams at any horizon. -/
theorem twiddleCoeff0_zero_sem (p : TwiddleP) (hz : p.nInputs = 0)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (twiddleCoeff0 p) ins T = #[] := by
  rw [twiddleCoeff0_zero p hz]
  change (Netlist.mk [] [] twName).run ins T = _
  rw [run_eq_schedule]
  simp [runCollect]

/-- The exact variant dispatch and sub-library runner used by the butterfly. -/
theorem twiddleCoeff0_subSem (p : TwiddleP) (hn : 0 < p.nInputs) :
    subSem (twiddle "twiddle_coeff_0" p) = .ok (fun ins T => twiddleCoeff0Streams p ins T) := by
  change subSem (twiddleCoeff0 p) = _
  rw [twiddleCoeff0_generate p hn]
  change Except.ok (fun ins T => (twiddleCoeff0Drawing p).run ins T) = _
  simp only [twiddleCoeff0Drawing_run]

private theorem tc_input_value (ins : Array (Array (Option TV))) (T k t : ℕ) (ht : t ≤ T) :
    (twiddleSimpleInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [twiddleSimpleInput,show t < T+1 by omega]

/-- The actual delay keeps the input type and delays its bits on every clock cycle. -/
theorem twiddleCoeff0Stream_value (p : TwiddleP) (ins : Array (Array (Option TV)))
    (T k t : ℕ) (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (twiddleCoeff0Stream p ins T k)[t]?.getD none = some ⟨ty,delayed p.latencyS 0 x t⟩ := by
  have hn := tc_input_value ins T k t ht
  by_cases hle : p.latencyS ≤ t
  · have hp := tc_input_value ins T k (t-p.latencyS) (by omega)
    simp [twiddleCoeff0Stream,twiddleCoeff0Stage,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-p.latencyS) (by omega),delayed,hle]
  · simp [twiddleCoeff0Stream,twiddleCoeff0Stage,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- Data, sync, and optional valid use the same exact source latency
`1 + multLatency + addLatency + convLatency`. Presence/type are required only on the finite prefix. -/
theorem twiddleCoeff0_sem_value (p : TwiddleP) (hn : 0 < p.nInputs)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hk : k < if p.async then 4 else 3) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (twiddleCoeff0 p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed p.latencyS 0 x t⟩ := by
  rw [twiddleCoeff0_sem p hn]
  have h := twiddleCoeff0Stream_value p ins T k t ty x ht hx
  cases ha : p.async <;> simp only [ha,Bool.false_eq_true,↓reduceIte] at hk
  · interval_cases k <;> simpa [twiddleCoeff0Streams,ha] using h
  · interval_cases k <;> simpa [twiddleCoeff0Streams,ha] using h

/-- Zero startup on each generated physical output. -/
theorem twiddleCoeff0_sem_startup (p : TwiddleP) (hn : 0 < p.nInputs)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hk : k < if p.async then 4 else 3) (ht : t ≤ T) (hstart : t < p.latencyS)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (twiddleCoeff0 p) ins T)[k]?.bind (·[t]?)).getD none = some ⟨ty,0⟩ := by
  rw [twiddleCoeff0_sem_value p hn fuel T t k ins ty x hk ht hx]
  simp [delayed,show ¬ p.latencyS ≤ t by omega]

/-- After fill, each output comes from exactly the same source-clock offset. -/
theorem twiddleCoeff0_sem_after (p : TwiddleP) (hn : 0 < p.nInputs)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (hk : k < if p.async then 4 else 3) (ht : t ≤ T) (hfill : p.latencyS ≤ t)
    (hx : ∀ s ≤ T, (ins[k]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (twiddleCoeff0 p) ins T)[k]?.bind (·[t]?)).getD none =
      some ⟨ty,x (t-p.latencyS)⟩ := by
  rw [twiddleCoeff0_sem_value p hn fuel T t k ins ty x hk ht hx]
  simp [delayed,hfill]

end Casper.Blocks
