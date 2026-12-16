/- Actual seven-node execution against an independent input-history contract. -/
import CasperLean.Blocks.RcmultModel
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Rcmult
open Casper.HW

/-- Zero-based port and clock sampling, including absent/short input arrays. -/
def sample (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV :=
  (ins[j]?.bind (·[t]?)).getD none

/-- Mathematical lane contract. The current-presence guard is an explicit
repository convention, not an enable/valid signal. Startup uses current type. -/
def laneSpec (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (j t : ℕ) : Option TV := do
  let d ← sample ins 0 t
  let coefficient ← sample ins j t
  if L ≤ t then do
    let oldD ← sample ins 0 (t-L)
    let oldCoefficient ← sample ins j (t-L)
    pure (product c oldD oldCoefficient)
  else pure {product c d coefficient with bits := 0}

/-- Independent complete public prefix: cos produces real, sin produces imag. -/
def spec (L : ℕ) (rc ic : ChildConfig) (ins : Array (Array (Option TV)))
    (T : ℕ) : Array (Array (Option TV)) :=
  if L = 0 then #[] else
    #[(List.range (T+1)).toArray.map (laneSpec L rc ins 2),
      (List.range (T+1)).toArray.map (laneSpec L ic ins 1)]

def portPrefix (ins : Array (Array (Option TV))) (T j : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map (sample ins j)

def normalize (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[portPrefix ins T 0,portPrefix ins T 1,portPrefix ins T 2]

theorem normalize_sample (ins : Array (Array (Option TV))) (T j t : ℕ)
    (hj : j < 3) (ht : t ≤ T) : sample (normalize ins T) j t = sample ins j t := by
  interval_cases j <;> simp [sample,normalize,portPrefix,show t < T+1 by omega]

theorem laneSpec_normalize (L : ℕ) (c : ChildConfig)
    (ins : Array (Array (Option TV))) (T j t : ℕ) (hj : j < 3) (ht : t ≤ T) :
    laneSpec L c (normalize ins T) j t = laneSpec L c ins j t := by
  simp only [laneSpec, normalize_sample ins T 0 t (by omega) ht,
    normalize_sample ins T j t hj ht,
    normalize_sample ins T 0 (t-L) (by omega) (by omega),
    normalize_sample ins T j (t-L) hj (by omega)]

/-- Zero-latency owner path has no history or startup sample. -/
def currentProduct (c : ChildConfig) (ins : Array (Array (Option TV))) (j t : ℕ) : Option TV := do
  let d ← sample ins 0 t
  let k ← sample ins j t
  pure (product c d k)

def combSpec (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : ℕ) :=
  #[(List.range (T+1)).toArray.map (currentProduct rc ins 2),
    (List.range (T+1)).toArray.map (currentProduct ic ins 1)]

open Casper.HW.Netlist

def activeStream (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV))) (T j : ℕ) :=
  (List.range (T+1)).toArray.map
    (if L = 0 then currentProduct c (normalize ins T) j else laneSpec L c (normalize ins T) j)

theorem input_stream (ins : Array (Array (Option TV))) (T j : ℕ) :
    runBlockStreams ins T (.inport j) [] = #[portPrefix ins T (j-1)] := rfl

theorem output_stream (ins : Array (Array (Option TV))) (T j : ℕ) (x : Array (Option TV)) :
    runBlockStreams ins T (.outport j) [x] = #[x] := rfl

def multiplyPair (c : ChildConfig) (L : ℕ) (a b : Option TV) : Option TV := do
  (primitive (installed L c) L).evalComb (← [a,b].mapM id)

theorem pair_formula (c : ChildConfig) (L : ℕ) (a b : Option TV) :
    multiplyPair c L a b = (do
      let x ← a
      let y ← b
      pure (product c x y)) := by
  have he : (installed L c).precision = c.precision := by
    by_cases h : L = 0 <;> simp [installed,h]
  cases a <;> cases b <;> simp [multiplyPair,primitive_eval,product_implementation_independent _ _ he]

def productStream (L : ℕ) (c : ChildConfig) (x y : Array (Option TV)) (T : ℕ) :=
  let atTime := fun t : ℕ => multiplyPair c L (x[t]?.getD none) (y[t]?.getD none)
  (List.range (T+1)).toArray.map fun t => do
    let now ← atTime t
    if L = 0 then pure now
    else if L ≤ t then atTime (t-L) else pure {now with bits := 0}

theorem child_stream (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV)))
    (T : ℕ) (x y : Array (Option TV)) :
    runBlockStreams ins T (primitive (installed L c) L) [x,y] = #[productStream L c x y T] := by
  cases hp : (installed L c).precision <;>
    simp [productStream,multiplyPair,primitive,hp,runBlockStreams,Prim.stateful,Prim.latency,Option.bind_assoc]

theorem mult_stream (L : ℕ) (c : ChildConfig) (ins : Array (Array (Option TV))) (T j : ℕ)
    (hj : j = 1 ∨ j = 2) :
    runBlockStreams ins T (primitive (installed L c) L) [portPrefix ins T 0, portPrefix ins T j] =
      #[activeStream L c ins T j] := by
  rw [child_stream]
  rcases hj with rfl | rfl <;> by_cases h : L = 0 <;>
    simp [productStream,pair_formula,activeStream,h,currentProduct,laneSpec,normalize,sample,Option.bind_assoc]

def completed (L : ℕ) (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  let r := activeStream L rc ins T 2
  let i := activeStream L ic ins T 1
  #[some #[portPrefix ins T 0], some #[portPrefix ins T 1], some #[portPrefix ins T 2],
    some #[r], some #[i], some #[r], some #[i]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem first_scan (L : ℕ) (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (drawing L rc ic) ins T (Array.replicate 7 none) =
      (completed L rc ic ins T, true) := by
  have hin : ∀ n, (Prim.inport n).arity = 0 := fun _ => rfl
  have hout : ∀ n, (Prim.outport n).arity = 1 := fun _ => rfl
  have h1 := mult_stream L ic ins T 1 (Or.inl rfl)
  have h2 := mult_stream L rc ins T 2 (Or.inr rfl)
  rw [runScan_eq_foldl]
  simp (maxSteps := 200000) [drawing,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
    primitive_arity,hin,hout,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    List.range_succ,List.findIdx?_cons,completed,input_stream,output_stream,h1,h2]
  rfl

theorem active_schedule (L : ℕ) (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (drawing L rc ic) ins T = completed L rc ic ins T := by
  let states : ℕ → RunState := fun k =>
    if k = 0 then Array.replicate 7 none else completed L rc ic ins T
  apply runSchedule_of_scans _ _ _ 1 states
  · change 1 ≤ 7 + 2; decide
  · rfl
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact first_scan L rc ic ins T
  · rfl
  · intro i hi
    change i < 7 at hi
    interval_cases i <;> rfl

theorem active_run (L : ℕ) (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : ℕ) :
    (drawing L rc ic).run ins T = #[activeStream L rc ins T 2,activeStream L ic ins T 1] := by
  rw [run_eq_schedule,active_schedule]
  cases hr : (installed L rc).precision <;> cases hi : (installed L ic).precision <;>
    simp [runCollect,drawing,primitive,hr,hi,completed,List.range_succ,List.findIdx?_cons,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

theorem machine_run_normalized (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (machine L rc ic).run ins T = spec L rc ic (normalize ins T) T := by
  by_cases hL : L = 0
  · simp [machine,hL,Netlist.run,spec]
  · simp [machine,hL,active_run,activeStream,spec]

/-- Every resolved child precision, every natural latency, all optional inputs,
all finite horizons: no child-correctness or output-behavior hypothesis. -/
theorem machine_run (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (machine L rc ic).run ins T = spec L rc ic ins T := by
  rw [machine_run_normalized]
  by_cases hL : L = 0
  · simp [spec,hL]
  · simp only [spec,hL,↓reduceIte]
    have hm : ∀ (c : ChildConfig) (j : ℕ), j < 3 →
        (List.range (T+1)).toArray.map (laneSpec L c (normalize ins T) j) =
          (List.range (T+1)).toArray.map (laneSpec L c ins j) := by
      intro c j hj
      apply Array.map_congr_left
      intro t ht
      apply laneSpec_normalize _ _ _ _ _ _ hj
      simpa [Nat.lt_succ_iff] using ht
    rw [hm rc 2 (by omega), hm ic 1 (by omega)]

/-- Real and imaginary samples are the separately gated, equally delayed lanes. -/
theorem machine_sample (L : ℕ) (hL : L ≠ 0) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    sample ((machine L rc ic).run ins T) 0 t = laneSpec L rc ins 2 t ∧
    sample ((machine L rc ic).run ins T) 1 t = laneSpec L ic ins 1 t := by
  rw [machine_run]
  simp [sample,spec,hL,show t < T+1 by omega]

theorem machine_shape (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    ((machine L rc ic).run ins T).size = (if L=0 then 0 else 2) ∧
    ∀ stream ∈ (machine L rc ic).run ins T, stream.size = T+1 := by
  rw [machine_run]
  by_cases hL : L=0 <;> simp [spec,hL]

theorem machine_prefix_consistent (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T U t j : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    sample ((machine L rc ic).run ins T) j t =
      sample ((machine L rc ic).run ins U) j t := by
  rw [machine_run,machine_run]
  by_cases hL : L=0
  · simp [spec,hL]
  · by_cases hj0 : j=0
    · subst j; simp [spec,hL,sample,show t<T+1 by omega,show t<U+1 by omega]
    · by_cases hj1 : j=1
      · subst j; simp [spec,hL,sample,show t<T+1 by omega,show t<U+1 by omega]
      · have hj : ¬ j < 2 := by omega
        simp [spec,hL,sample,hj]

theorem combinational_run (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (generate true 0 rc ic).run ins T = combSpec rc ic ins T := by
  have hm : ∀ (c : ChildConfig) (j : ℕ), j < 3 →
      (List.range (T+1)).toArray.map (currentProduct c (normalize ins T) j) =
        (List.range (T+1)).toArray.map (currentProduct c ins j) := by
    intro c j hj
    apply Array.map_congr_left
    intro t ht
    have h : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
    simp only [currentProduct, normalize_sample ins T 0 t (by omega) h, normalize_sample ins T j t hj h]
  unfold combSpec
  rw [← hm rc 2 (by omega), ← hm ic 1 (by omega)]
  change (drawing 0 rc ic).run ins T = _
  rw [active_run]
  rfl

theorem combinational_sample (rc ic : ChildConfig) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    sample ((generate true 0 rc ic).run ins T) 0 t =
      (sample ins 0 t).bind (fun d => (sample ins 2 t).bind (fun k => some (product rc d k))) ∧
    sample ((generate true 0 rc ic).run ins T) 1 t =
      (sample ins 0 t).bind (fun d => (sample ins 1 t).bind (fun k => some (product ic d k))) := by
  rw [combinational_run]
  simp [sample,combSpec,currentProduct,show t < T+1 by omega]

def resolvedSpec (owned : Bool) (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  if owned ∧ L = 0 then combSpec rc ic ins T else spec L rc ic ins T

theorem generate_run (owned : Bool) (L : ℕ) (rc ic : ChildConfig)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (generate owned L rc ic).run ins T = resolvedSpec owned L rc ic ins T := by
  by_cases h : owned = true ∧ L = 0
  · rw [h.1,h.2]
    exact combinational_run _ _ _ _
  · simp [resolvedSpec, generate, h, machine_run]

theorem checked_sem (p : Config) (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (checked p) ins T =
      if p.multLatency < 0 then #[] else
        resolvedSpec p.owned p.multLatency.toNat p.realConfig p.imagConfig ins T := by
  by_cases hn : p.multLatency < 0 <;> simp [checked,hn,Netlist.sem,generate_run]

end Casper.Rcmult
