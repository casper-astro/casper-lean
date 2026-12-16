/- Independent latest-capture specification, including the repository's strict
optional-value convention. No Netlist runner or primitive transition occurs in
the specification. Event indices remain observable even for equal payloads. -/
import CasperLean.Core.Netlist
import CasperLean.Blocks.ShifterUnitArithmetic

namespace Casper.Blocks.ShifterUnit
open Casper.HW

/-- Index of the most recent asserted enable strictly before observation time. -/
def lastEnabled (en : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if en t then some t else lastEnabled en t

theorem lastEnabled_characterization (en : ℕ → Bool) (t j : ℕ) :
    lastEnabled en t = some j ↔
      j < t ∧ en j = true ∧ ∀ k, j < k → k < t → en k = false := by
  induction t with
  | zero => simp [lastEnabled]
  | succ t ih =>
    cases he : en t
    · simp only [lastEnabled, he, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨hjt,hej,hafter⟩
        refine ⟨by omega,hej,?_⟩
        intro k hjk hkt
        by_cases hkt' : k = t
        · simpa [hkt'] using he
        · exact hafter k hjk (by omega)
      · rintro ⟨hjt,hej,hafter⟩
        have hne : j ≠ t := by intro h; subst j; simp [he] at hej
        exact ⟨by omega,hej,fun k hjk hkt => hafter k hjk (by omega)⟩
    · simp only [lastEnabled, he, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hj; subst j
        exact ⟨by omega,he,by intro k htk hkt; omega⟩
      · rintro ⟨hjt,hej,hafter⟩
        by_contra h
        have := hafter t (by omega) (by omega)
        simp [he] at this

theorem lastEnabled_none (en : ℕ → Bool) (t : ℕ) :
    lastEnabled en t = none ↔ ∀ j < t, en j = false := by
  induction t with
  | zero => simp [lastEnabled]
  | succ t ih =>
    cases he : en t
    · simp only [lastEnabled, he, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h j hj
        by_cases ht : j = t
        · simpa [ht] using he
        · exact h j (by omega)
      · intro h j hj; exact h j (by omega)
    · simp only [lastEnabled, he, ↓reduceIte, reduceCtorEq, false_iff]
      intro h
      have := h t (by omega)
      simp [he] at this

theorem lastEnabled_load (en : ℕ → Bool) (t : ℕ) (h : en t = true) :
    lastEnabled en (t+1) = some t := by simp [lastEnabled,h]

theorem lastEnabled_hold (en : ℕ → Bool) (t : ℕ) (h : en t = false) :
    lastEnabled en (t+1) = lastEnabled en t := by simp [lastEnabled,h]

/-- Later observations cannot report an earlier capture event. -/
theorem lastEnabled_monotone (en : ℕ → Bool) (t u i j : ℕ) (htu : t ≤ u)
    (hi : lastEnabled en t = some i) (hj : lastEnabled en u = some j) : i ≤ j := by
  obtain ⟨hit,hei,hai⟩ := (lastEnabled_characterization en t i).mp hi
  obtain ⟨hju,hej,haj⟩ := (lastEnabled_characterization en u j).mp hj
  by_contra h
  have := haj i (by omega) (by omega)
  simp [hei] at this

/-- The primitive tests parity of the raw control word; it does not inspect its metadata. -/
def asserted (e : Option TV) : Bool := e.any (fun v => v.bits % 2 == 1)

/-- Startup data and all strictly prior data/control samples must exist. -/
def healthy (d e : ℕ → Option TV) (t : ℕ) : Bool :=
  (d 0).isSome && (List.range t).all (fun j => (d j).isSome && (e j).isSome)

theorem healthy_iff (d e : ℕ → Option TV) (t : ℕ) :
    healthy d e t = true ↔
      (d 0).isSome = true ∧ ∀ j < t, (d j).isSome = true ∧ (e j).isSome = true := by
  simp [healthy, List.all_eq_true]

theorem healthy_zero (d e : ℕ → Option TV) : healthy d e 0 = (d 0).isSome := by
  simp [healthy]

theorem healthy_succ (d e : ℕ → Option TV) (t : ℕ) :
    healthy d e (t+1) = (healthy d e t && (d t).isSome && (e t).isSome) := by
  simp [healthy,List.range_succ,List.all_append,Bool.and_assoc]

/-- Independent public value contract: latest enabled event, or typed startup zero,
provided the complete needed prefix is present. It does not call an implementation. -/
def historySpec (d e : ℕ → Option TV) (t : ℕ) : Option TV :=
  if healthy d e t then
    match lastEnabled (fun j => asserted (e j)) t with
    | none => (d 0).map (fun v => {v with bits := 0})
    | some j => d j
  else none

theorem historySpec_presence (d e : ℕ → Option TV) (t : ℕ) :
    (historySpec d e t).isSome = healthy d e t := by
  cases hh : healthy d e t
  · simp [historySpec,hh]
  · obtain ⟨h0,hpast⟩ := (healthy_iff d e t).mp hh
    cases hl : lastEnabled (fun j => asserted (e j)) t with
    | none => simp [historySpec,hh,hl,h0]
    | some j =>
      have hj := ((lastEnabled_characterization _ t j).mp hl).1
      simp [historySpec,hh,hl,(hpast j hj).1]

theorem historySpec_zero (d e : ℕ → Option TV) :
    historySpec d e 0 = (d 0).map (fun v => {v with bits := 0}) := by
  cases hd : d 0 <;> simp [historySpec,healthy_zero,lastEnabled,hd]

/-- The latest-event contract satisfies the actual strict enabled-register primitive.
This discharged child-composition fact is a conclusion, not a contract hypothesis. -/
theorem historySpec_step (d e : ℕ → Option TV) (t : ℕ) :
    (Prim.regRE false true 0).stepState (historySpec d e t) [d t,e t] =
      historySpec d e (t+1) := by
  cases hh : healthy d e t
  · simp [historySpec,hh,healthy_succ,Prim.stepState]
  · have hp : (historySpec d e t).isSome = true := by rw [historySpec_presence,hh]
    obtain ⟨old,ho⟩ := Option.isSome_iff_exists.mp hp
    cases hd : d t with
    | none => simp [Prim.stepState,hd,historySpec,healthy_succ]
    | some v =>
      cases he : e t with
      | none => simp [Prim.stepState,hd,he,historySpec,healthy_succ]
      | some en =>
        by_cases hen : en.bits % 2 = 1
        · rw [ho]
          simp [Prim.stepState,hd,he,historySpec,healthy_succ,hh,lastEnabled,asserted,hen]
        · have hs : historySpec d e (t+1) = historySpec d e t := by
            simp [historySpec,healthy_succ,hh,hd,he,lastEnabled,asserted,hen]
          rw [hs,ho]
          simp [Prim.stepState,hen]

theorem historySpec_load (d e : ℕ → Option TV) (t : ℕ)
    (hh : healthy d e (t+1) = true) (he : asserted (e t) = true) :
    historySpec d e (t+1) = d t := by
  simp [historySpec,hh,lastEnabled,he]

theorem historySpec_hold (d e : ℕ → Option TV) (t : ℕ)
    (hd : (d t).isSome = true) (he : (e t).isSome = true)
    (hoff : asserted (e t) = false) :
    historySpec d e (t+1) = historySpec d e t := by
  simp [historySpec,healthy_succ,hd,he,lastEnabled,hoff]

/-- Poisoning is permanent even if all subsequent inputs recover. -/
theorem historySpec_poison (d e : ℕ → Option TV) (t k : ℕ)
    (h : historySpec d e t = none) : historySpec d e (t+k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show t+(k+1) = (t+k)+1 by omega, ← historySpec_step,ih]
    simp [Prim.stepState]

/-- Every history with present data/control on the needed finite prefix produces an output. -/
theorem historySpec_productive (d e : ℕ → Option TV) (t : ℕ)
    (h0 : (d 0).isSome = true)
    (h : ∀ j < t, (d j).isSome = true ∧ (e j).isSome = true) :
    ∃ v, historySpec d e t = some v := by
  apply Option.isSome_iff_exists.mp
  rw [historySpec_presence]
  exact (healthy_iff d e t).mpr ⟨h0,h⟩

/-- Values after the needed prefix cannot affect the observation. At time zero
only startup data is needed; at later times the inputs strictly before t suffice. -/
theorem historySpec_prefix (d e d' e' : ℕ → Option TV) (t : ℕ)
    (h0 : d 0 = d' 0)
    (hd : ∀ j < t, d j = d' j) (he : ∀ j < t, e j = e' j) :
    historySpec d e t = historySpec d' e' t := by
  induction t with
  | zero => simp [historySpec_zero,h0]
  | succ t ih =>
    rw [← historySpec_step, ← historySpec_step,
      ih (fun j hj => hd j (by omega)) (fun j hj => he j (by omega)),
      hd t (by omega),he t (by omega)]

/-- Input-side fairness gives arbitrarily late fresh identities. No payload
inequality or output-existence antecedent can conceal a duplicated event. -/
theorem unbounded_capture_events (en : ℕ → Bool)
    (h : ∀ n, ∃ t, n ≤ t ∧ en t = true) (n : ℕ) :
    ∃ t, n ≤ t ∧ lastEnabled en (t+1) = some t := by
  obtain ⟨t,ht,he⟩ := h n
  exact ⟨t,ht,lastEnabled_load en t he⟩

end Casper.Blocks.ShifterUnit
