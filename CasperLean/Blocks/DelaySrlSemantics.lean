/-
  Actual Netlist.run refinement for delay_srl. The public specification reads
  input history directly; it does not call the drawing, runner or child code.
  The enabled-history bridge reuses the accepted delayEnLSem_serviced proof.
  Some normalization proof patterns follow the separate delay_slr candidate
  (PR #2, 09b0a1d26245b98327493682bfb88631622c149b); no theorem from that PR is assumed.
-/
import CasperLean.Blocks.DelaySrlStructure
import CasperLean.Blocks.DelaySrlHistory

namespace Casper.Blocks.DelaySrl
open Casper.HW

abbrev Inputs := Array (Array (Option TV))

/-- A complete software prefix, including absent/short input samples. -/
def inputPrefix (ins : Inputs) (T j : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map (delayEnInput ins j)

def wireInputs (async : Bool) (data enable : Array (Option TV)) : Inputs :=
  if async then #[data, enable] else #[data]

def normalized (async : Bool) (ins : Inputs) (T : ℕ) : Inputs :=
  wireInputs async (inputPrefix ins T 0) (inputPrefix ins T 1)

def childOutput (async : Bool) (L : ℕ) (ins : Inputs) (T : ℕ) : Array (Option TV) :=
  (childSem async L ins T)[0]?.getD (Array.replicate (T+1) none)

/-- Independent single-stage clock contract, retaining the repository's
current-presence gate. This is not a physical validity port. -/
def clockSample (L : ℕ) (data : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← data t
  if L ≤ t then data (t-L) else some {now with bits := 0}

def initial (data : ℕ → Option TV) : Option TV :=
  some ⟨optionalBootTy (data 0), 0⟩

/-- The independent child contract: indexed input-event history in enabled
mode, explicit clock indexing in ordinary mode. -/
def stageSpec (async : Bool) (L : ℕ) (data : ℕ → Option TV)
    (en : ℕ → Bool) (t : ℕ) : Option TV :=
  if async then servicedOutput L (initial data) data en t
  else clockSample L data t

/-- Direct public input-history contract. The ordinary two-child case keeps
both intermediate presence gates; a flat D-delay is false on optional streams.
Zero is a bypass in both modes. -/
def spec (D : ℕ) (async : Bool) (ins : Inputs) (t : ℕ) : Option TV :=
  let data := delayEnInput ins 0
  if D = 0 then data t
  else if async then
    servicedOutput D (initial data) data (delayEnEnabled ins) t
  else do
    let current ← data t
    let previous ← if t = 0 then some {current with bits := 0} else data (t-1)
    if D = 1 then some previous
    else if t < D-1 then some {previous with bits := 0}
    else do
      let middle ← data (t-(D-1))
      if t < D then some {middle with bits := 0} else data (t-D)

theorem prefix_sample (ins : Inputs) (T j t : ℕ) (ht : t ≤ T) :
    (inputPrefix ins T j).getD t none = delayEnInput ins j t := by
  simp [inputPrefix, show t < T+1 by omega]

theorem normalized_data (async : Bool) (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput (normalized async ins T) 0 t = delayEnInput ins 0 t := by
  cases async <;> simp [normalized, wireInputs, delayEnInput, inputPrefix,
    show t < T+1 by omega]

theorem normalized_enable (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    delayEnEnabled (normalized true ins T) t = delayEnEnabled ins t := by
  simp [normalized, wireInputs, delayEnEnabled, delayEnInput, inputPrefix,
    show t < T+1 by omega]

theorem syncSem_prefix (L : ℕ) (ins : Inputs) (T : ℕ) :
    syncSem L ins T = #[(List.range (T+1)).toArray.map
      (clockSample L (delayEnInput ins 0))] := by
  apply Array.singleton_inj.mpr
  unfold delaySlrPrefix
  apply Array.map_congr_left
  intro t ht
  have ht' : t < T+1 := by simpa using ht
  have hs : t-L < T+1 := by omega
  simp [clockSample, delayEnInput_eq_sample, ht', hs]

/-- The actual enabled primitive fold has one full output stream. This proof
uses its executable state theorem, including missing-data admissions. -/
theorem enabledSem_prefix (L : ℕ) (hL : L ≠ 0) (ins : Inputs) (T : ℕ) :
    delayEnLSem L ins T = #[(List.range (T+1)).toArray.map
      (servicedOutput L (initial (delayEnInput ins 0))
        (delayEnInput ins 0) (delayEnEnabled ins))] := by
  cases L with
  | zero => contradiction
  | succ L =>
    have hr := delayEnLSem_succ L ins T
    rw [delayEnSem_eq] at hr
    rw [hr]
    apply Array.singleton_inj.mpr
    apply Array.map_congr_left
    intro t ht
    have ht' : t < T+1 := by simpa using ht
    have h := delayEnLSem_serviced (L+1) ins T t (by omega)
    rw [hr] at h
    simpa [delayEnInput, ht', initial] using h

theorem childOutput_spec (async : Bool) (L : ℕ) (hL : L ≠ 0)
    (ins : Inputs) (T : ℕ) :
    childOutput async L ins T = (List.range (T+1)).toArray.map
      (stageSpec async L (delayEnInput ins 0) (delayEnEnabled ins)) := by
  cases async
  · simp [childOutput, childSem, syncSem_prefix, stageSpec]
  · simp [childOutput, childSem, enabledSem_prefix L hL, stageSpec]

theorem childOutput_sample (async : Bool) (L : ℕ) (hL : L ≠ 0)
    (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    (childOutput async L ins T).getD t none =
      stageSpec async L (delayEnInput ins 0) (delayEnEnabled ins) t := by
  rw [childOutput_spec async L hL]
  simp [show t < T+1 by omega]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem zero_run (async : Bool) (ins : Inputs) (T : ℕ) :
    (active 0 async).run ins T = #[inputPrefix ins T 0] := by
  have hi (j : ℕ) : delayEnInput ins j =
      (fun t => (ins[j]?.bind (·[t]?)).getD none) := by
    funext t
    exact delayEnInput_eq_sample ins j t
  cases async
  · have hf : ∀ (i : ℕ) (h : i < 2), [false,false][i] = false := by
      intro i hi; interval_cases i <;> rfl
    simp [hf, active, Netlist.run, Netlist.driver, Prim.arity, Prim.outPorts,
      Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, inputPrefix, hi]
  · have hf : ∀ (i : ℕ) (h : i < 4), [false,false,false,false][i] = false := by
      intro i hi; interval_cases i <;> rfl
    simp [hf, active, Netlist.run, Netlist.driver, Prim.arity, Prim.outPorts,
      Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, inputPrefix, hi]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem one_run (async : Bool) (ins : Inputs) (T : ℕ) :
    (active 1 async).run ins T =
      #[childOutput async 1 (normalized async ins T) T] := by
  unfold active child childOutput
  generalize hs : childSem async 1 = sem1
  have hi (j : ℕ) : delayEnInput ins j =
      (fun t => (ins[j]?.bind (·[t]?)).getD none) := by
    funext t; exact delayEnInput_eq_sample ins j t
  cases async
  · have hf : ∀ (i : ℕ) (h : i < 3), [false,false,false][i] = false := by
      intro i hi; interval_cases i <;> rfl
    simp (maxSteps := 1000000) [hf, hs, Netlist.run, Netlist.driver, Prim.arity,
      Prim.outPorts, Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, normalized, wireInputs, inputPrefix, hi]
  · have hf : ∀ (i : ℕ) (h : i < 4), [false,false,false,false][i] = false := by
      intro i hi; interval_cases i <;> rfl
    simp (maxSteps := 1000000) [hf, hs, Netlist.run, Netlist.driver, Prim.arity,
      Prim.outPorts, Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, normalized, wireInputs, inputPrefix, hi]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem split_run (L : ℕ) (async : Bool) (ins : Inputs) (T : ℕ) :
    (active (L+2) async).run ins T =
      #[childOutput async (L+1)
        (wireInputs async (childOutput async 1 (normalized async ins T) T)
          (inputPrefix ins T 1)) T] := by
  unfold active child childOutput
  generalize hs : childSem async 1 = sem1
  generalize hl : childSem async (L+1) = semL
  have hi (j : ℕ) : delayEnInput ins j =
      (fun t => (ins[j]?.bind (·[t]?)).getD none) := by
    funext t; exact delayEnInput_eq_sample ins j t
  cases async
  · have hf : ∀ (i : ℕ) (h : i < 4), [false,false,false,false][i] = false := by
      intro i hi; interval_cases i <;> rfl
    simp (maxSteps := 1000000) [hf, hs, hl, Netlist.run, Netlist.driver, Prim.arity,
      Prim.outPorts, Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, normalized, wireInputs, inputPrefix, hi]
  · have hf : ∀ (i : ℕ) (h : i < 5), [false,false,false,false,false][i] = false := by
      intro i hi; interval_cases i <;> rfl
    simp (maxSteps := 1000000) [hf, hs, hl, Netlist.run, Netlist.driver, Prim.arity,
      Prim.outPorts, Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, normalized, wireInputs, inputPrefix, hi]

theorem stageSpec_congr (async : Bool) (L : ℕ)
    (data data' : ℕ → Option TV) (en en' : ℕ → Bool) (t : ℕ)
    (hd : ∀ s ≤ t, data s = data' s)
    (he : async = true → ∀ s < t, en s = en' s) :
    stageSpec async L data en t = stageSpec async L data' en' t := by
  cases async
  · simp only [stageSpec, Bool.false_eq_true, ↓reduceIte, clockSample,
      hd t (by omega), hd (t-L) (by omega)]
  · simp only [stageSpec, ↓reduceIte, initial, hd 0 (by omega)]
    exact servicedOutput_congr L _ data data' en en' t hd (he rfl)

theorem childOutput_normalized (async : Bool) (L : ℕ) (hL : L ≠ 0)
    (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    (childOutput async L (normalized async ins T) T).getD t none =
      stageSpec async L (delayEnInput ins 0) (delayEnEnabled ins) t := by
  rw [childOutput_sample async L hL _ T t ht]
  apply stageSpec_congr
  · intro s hs; exact normalized_data async ins T s (by omega)
  · intro ha s hs
    subst async
    exact normalized_enable ins T s (by omega)

theorem split_child_sample (L : ℕ) (async : Bool) (ins : Inputs)
    (T t : ℕ) (ht : t ≤ T) :
    (childOutput async (L+1)
      (wireInputs async (childOutput async 1 (normalized async ins T) T)
        (inputPrefix ins T 1)) T).getD t none =
      stageSpec async (L+1)
        (stageSpec async 1 (delayEnInput ins 0) (delayEnEnabled ins))
        (delayEnEnabled ins) t := by
  rw [childOutput_sample async (L+1) (by omega) _ T t ht]
  apply stageSpec_congr
  · intro s hs
    have h := childOutput_normalized async 1 (by omega) ins T s (by omega)
    cases async <;> simpa [wireInputs, delayEnInput] using h
  · intro ha s hs
    subst async
    simp [wireInputs, delayEnEnabled, delayEnInput, inputPrefix, show s < T+1 by omega]

theorem one_spec (async : Bool) (ins : Inputs) (t : ℕ) :
    stageSpec async 1 (delayEnInput ins 0) (delayEnEnabled ins) t =
      spec 1 async ins t := by
  cases async
  · by_cases h : t = 0
    · subst t; simp [stageSpec, clockSample, spec]
    · simp [stageSpec, clockSample, spec, h, show 1 ≤ t by omega]
  · simp [stageSpec, spec]

theorem split_spec (L : ℕ) (async : Bool) (ins : Inputs) (t : ℕ) :
    stageSpec async (L+1)
      (stageSpec async 1 (delayEnInput ins 0) (delayEnEnabled ins))
      (delayEnEnabled ins) t = spec (L+2) async ins t := by
  cases async
  · by_cases ht : t = 0
    · subst t
      cases hx : delayEnInput ins 0 0 <;>
        simp [stageSpec, clockSample, spec, hx]
    · by_cases hs : L+1 ≤ t
      · by_cases hd : L+2 ≤ t
        · simp [stageSpec, clockSample, spec, ht, show 1 ≤ t by omega,
            hs, show ¬t < L+1 by omega, show ¬t < L+2 by omega,
            show 1 ≤ t-(L+1) by omega, Option.bind_assoc, Nat.sub_sub]
        · have htl : t = L+1 := by omega
          subst t
          simp [stageSpec, clockSample, spec, Option.bind_assoc]
      · simp [stageSpec, clockSample, spec, ht, show 1 ≤ t by omega,
          hs, show t < L+1 by omega, Option.bind_assoc]
  · have hb : initial
        (stageSpec true 1 (delayEnInput ins 0) (delayEnEnabled ins)) =
        initial (delayEnInput ins 0) := by
      simp [initial, stageSpec, servicedOutput, admittedHistory, optionalBootTy]
    simp only [stageSpec, ↓reduceIte] at hb ⊢
    rw [hb]
    change servicedOutput (L+1) (initial (delayEnInput ins 0))
      (servicedOutput 1 (initial (delayEnInput ins 0))
        (delayEnInput ins 0) (delayEnEnabled ins)) (delayEnEnabled ins) t = _
    rw [servicedOutput_compose]
    simp [spec, show L+1+1 = L+2 by omega]

/-- Complete array equality for every nonnegative delay, both modes, all
optional typed histories, and every finite horizon. All scheduler and child
composition obligations are discharged by the preceding runner lemmas. -/
theorem active_run (D : ℕ) (async : Bool) (ins : Inputs) (T : ℕ) :
    (active D async).run ins T =
      #[(List.range (T+1)).toArray.map (spec D async ins)] := by
  cases D with
  | zero =>
      change (active 0 async).run ins T = #[inputPrefix ins T 0]
      exact zero_run async ins T
  | succ D =>
    cases D with
    | zero =>
      rw [one_run, childOutput_spec async 1 (by omega)]
      apply Array.singleton_inj.mpr
      apply Array.map_congr_left
      intro t ht
      have ht' : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
      rw [← childOutput_sample async 1 (by omega) _ T t ht',
        childOutput_normalized async 1 (by omega) ins T t ht', one_spec]
    | succ L =>
      rw [split_run, childOutput_spec async (L+1) (by omega)]
      apply Array.singleton_inj.mpr
      apply Array.map_congr_left
      intro t ht
      have ht' : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
      rw [← childOutput_sample async (L+1) (by omega) _ T t ht',
        split_child_sample L async ins T t ht', split_spec]

theorem empty_run (ins : Inputs) (T : ℕ) : empty.run ins T = #[] := by
  simp [empty, Netlist.run]

/-- Principal all-integer contract. Negative lengths successfully return an
empty drawing; every other resolved configuration has exactly one full stream.
There are no input-presence, fixed-width, enable-fairness or child-correctness
hypotheses in this complete optional model theorem. -/
theorem run_eq_spec (p : Config) (ins : Inputs) (T : ℕ) :
    (drawing p).run ins T =
      if p.delayLen < 0 then #[] else
        #[(List.range (T+1)).toArray.map (spec p.delayLen.toNat p.async ins)] := by
  by_cases hn : p.delayLen < 0
  · simp [drawing, hn, empty_run]
  · simp [drawing, hn, active_run]

theorem resolved_sem (p : Config) (fuel : ℕ) (ins : Inputs) (T : ℕ) :
    Netlist.sem fuel (resolve p) ins T =
      if p.delayLen < 0 then #[]
      else if p.delayLen ≤ (maxDelayLen : ℤ) then
        #[(List.range (T+1)).toArray.map (spec p.delayLen.toNat p.async ins)]
      else #[] := by
  unfold resolve
  split_ifs <;> simp only [Netlist.sem, empty_run, active_run]

theorem active_sample (D : ℕ) (async : Bool) (ins : Inputs)
    (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((active D async).run ins T) 0 t = spec D async ins t := by
  rw [active_run]
  simp [delayEnInput, show t < T+1 by omega]

theorem sample_eq_spec (p : Config) (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    delayEnInput ((drawing p).run ins T) 0 t =
      if p.delayLen < 0 then none else spec p.delayLen.toNat p.async ins t := by
  rw [run_eq_spec]
  split_ifs <;> simp [delayEnInput, show t < T+1 by omega]

theorem output_shape (p : Config) (ins : Inputs) (T : ℕ) :
    ((drawing p).run ins T).size = (if p.delayLen < 0 then 0 else 1) ∧
    ∀ stream ∈ (drawing p).run ins T, stream.size = T+1 := by
  rw [run_eq_spec]
  split_ifs <;> simp

theorem prefix_consistent (p : Config) (ins : Inputs) (T U t : ℕ)
    (ht : t ≤ T) (hu : t ≤ U) :
    delayEnInput ((drawing p).run ins T) 0 t =
      delayEnInput ((drawing p).run ins U) 0 t := by
  rw [sample_eq_spec p ins T t ht, sample_eq_spec p ins U t hu]

/-- Full finite resolved-rational contract at 6989d899e under `validateattributes`.
Nonintegral rationals and integers exceeding `maxDelayLen` return `#[]` via `.error`;
`rational_partition` distinguishes validation errors from successful empty drawings. -/
theorem rational_sem (q : ℚ) (async : Bool) (fuel : ℕ) (ins : Inputs) (T : ℕ) :
    Netlist.sem fuel (resolveRational q async) ins T =
      if q.den ≠ 1 then #[]
      else if (maxDelayLen : ℤ) < q.num then #[]
      else if q.num < 0 then #[]
      else #[(List.range (T+1)).toArray.map (spec q.num.toNat async ins)] := by
  unfold resolveRational
  split_ifs <;> simp only [Netlist.sem, empty_run, active_run]

/-- Every modeled resolved scalar at 6989d899e has an explicit outcome.
`NaN`, `+Inf`, and `-Inf` are rejected by `validateattributes(..., {'finite'})`. -/
theorem scalar_sem (value : Scalar) (async : Bool) (fuel : ℕ) (ins : Inputs) (T : ℕ) :
    Netlist.sem fuel (resolveScalar value async) ins T =
      match value with
      | .finite q =>
          if q.den ≠ 1 then #[]
          else if (maxDelayLen : ℤ) < q.num then #[]
          else if q.num < 0 then #[]
          else #[(List.range (T+1)).toArray.map (spec q.num.toNat async ins)]
      | .nan | .posInf | .negInf => #[] := by
  cases value
  · exact rational_sem _ async fuel ins T
  · simp [resolveScalar, Netlist.sem]
  · simp [resolveScalar, Netlist.sem]
  · simp [resolveScalar, Netlist.sem]

/-- Public contract for every normalized resolved numeric array at 6989d899e.
Only a real, finite, integral scalar `≤ maxDelayLen` produces an active stream;
negative integral scalars return `#[]` via empty drawing, and all invalid arrays
return `#[]` via validation error. -/
def numericSpec (a : NumericArray) (async : Bool) (ins : Inputs) (T : ℕ) :
    Array (Array (Option TV)) :=
  match a.values with
  | [⟨.finite q, im⟩] =>
      if im = .finite 0 ∧ q.den = 1 ∧ 0 ≤ q.num ∧ q.num ≤ (maxDelayLen : ℤ) then
        #[(List.range (T+1)).toArray.map (spec q.num.toNat async ins)]
      else #[]
  | _ => #[]

/-- Complete numeric-array execution theorem at 6989d899e. -/
theorem numeric_sem (a : NumericArray) (async : Bool) (fuel : ℕ)
    (ins : Inputs) (T : ℕ) :
    Netlist.sem fuel (resolveNumeric a async) ins T = numericSpec a async ins T := by
  cases hv : a.values with
  | nil => simp [resolveNumeric, numericSpec, hv, Netlist.sem]
  | cons x xs =>
    cases xs with
    | cons y ys => simp [resolveNumeric, numericSpec, hv, Netlist.sem]
    | nil =>
      cases x with
      | mk re im =>
        by_cases him : im = .finite 0
        · subst him
          cases re with
          | finite q =>
            simp only [resolveNumeric, resolveScalar, resolveRational, numericSpec, hv,
              ne_eq, not_true_eq_false, ↓reduceIte, true_and]
            by_cases hd : q.den = 1
            · by_cases hm : (maxDelayLen : ℤ) < q.num
              · simp [hd, hm, show ¬ q.num ≤ (maxDelayLen : ℤ) by omega, Netlist.sem]
              · by_cases hn : q.num < 0
                · simp [hd, hm, hn, show ¬ 0 ≤ q.num by omega, Netlist.sem, empty_run]
                · simp [hd, hm, hn, show 0 ≤ q.num by omega,
                    show q.num ≤ (maxDelayLen : ℤ) by omega, Netlist.sem, active_run]
            · simp [hd, Netlist.sem]
          | nan | posInf | negInf =>
            simp [resolveNumeric, resolveScalar, numericSpec, hv, Netlist.sem]
        · cases re <;> simp [resolveNumeric, numericSpec, hv, him, Netlist.sem]

theorem numeric_output_shape (a : NumericArray) (async : Bool) (fuel : ℕ)
    (ins : Inputs) (T : ℕ) :
    (Netlist.sem fuel (resolveNumeric a async) ins T).size ≤ 1 ∧
    ∀ stream ∈ Netlist.sem fuel (resolveNumeric a async) ins T,
      stream.size = T+1 := by
  cases hr : resolveNumeric a async with
  | error error => simp [Netlist.sem]
  | ok nl =>
    obtain ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ := numeric_success a async nl hr
    · subst nl; simp [Netlist.sem, empty_run]
    · subst nl; simp [Netlist.sem, active_run]

/-- Arbitrary finite executions of every resolved numeric configuration agree
on their common prefix. -/
theorem numeric_prefix_consistent (a : NumericArray) (async : Bool) (fuel : ℕ)
    (ins : Inputs) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    delayEnInput (Netlist.sem fuel (resolveNumeric a async) ins T) 0 t =
      delayEnInput (Netlist.sem fuel (resolveNumeric a async) ins U) 0 t := by
  cases hr : resolveNumeric a async with
  | error error => rfl
  | ok nl =>
    obtain ⟨_, _, _, _, h⟩ | ⟨q, _, _, _, _, h⟩ := numeric_success a async nl hr
    · subst nl; simp only [Netlist.sem, empty_run]
    · subst nl
      change delayEnInput ((active q.num.toNat async).run ins T) 0 t =
        delayEnInput ((active q.num.toNat async).run ins U) 0 t
      rw [active_sample q.num.toNat async ins T t ht, active_sample q.num.toNat async ins U t hu]

/-- End-to-end execution theorem connecting the full MATLAB frontend (`initializeBlock`)
on a cache miss directly to `Netlist.run` and `spec` for every legal `0 ≤ D ≤ maxDelayLen`. -/
theorem initialized_run_eq_spec (hash : HashFn) (isLib : Bool)
    (oldD : Diagram) (oldC : CacheState) (D : ℕ) (hmax : D ≤ maxDelayLen) (async : Bool)
    (hmiss : sameStateCheck hash oldC
      [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))] = false)
    (ins : Inputs) (T : ℕ) :
    let args : MaskArgs := [("DelayLen", numDouble D), ("async", charVec (Prim.onOff async))]
    let r := initializeBlock hash isLib "delay_srl" oldD oldC args
    ∃ nl, r.toNetlist? = some nl ∧
      nl.run ins T = #[(List.range (T+1)).toArray.map (spec D async ins)] := by
  have h := explicit_redraw_and_port_requests hash isLib oldD oldC D hmax async hmiss
  exact ⟨active D async, h.2.2.2, active_run D async ins T⟩

end Casper.Blocks.DelaySrl
