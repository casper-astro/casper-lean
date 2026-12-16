import Std

/-!
# Enabled pipelines for `fir_tap_async`

`pipeState` is an executable clock recurrence of simultaneous shift registers.
`serviceHistory` and `historyRead` give an independent specification using the
timestamps of serviced inputs.  Arbitrary per-stage initialization is retained.
The zero-depth case is combinational, including during a disabled clock.
These definitions cover arbitrary finite prefixes of an infinite input history.
-/

namespace CasperLean.FirTapAsync

universe u v

abbrev PipeState (α : Type u) := Nat → α

def pipeShift (state : PipeState α) (input : α) : PipeState α
  | 0 => input
  | k + 1 => state k

def pipeState (initial : PipeState α) (enable : Nat → Bool) (input : Nat → α) :
    Nat → PipeState α
  | 0 => initial
  | t + 1 =>
      if enable t then pipeShift (pipeState initial enable input t) (input t)
      else pipeState initial enable input t

def pipeOut (depth : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) : α :=
  match depth with
  | 0 => input t
  | d + 1 => pipeState initial enable input t d

/-- Newest-first timestamps, using only the input-side enable history. -/
def serviceHistory (enable : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => if enable t then t :: serviceHistory enable t else serviceHistory enable t

def serviceCount (enable : Nat → Bool) (t : Nat) : Nat :=
  (serviceHistory enable t).length

/-- After exhausting the admitted input history, remaining stages retain their
original values shifted by exactly the number of admitted events. -/
def historyRead (initial : PipeState α) (input : Nat → α) : List Nat → Nat → α
  | [], k => initial k
  | n :: _, 0 => input n
  | _ :: rest, k + 1 => historyRead initial input rest k

def historyOrigin : List Nat → Nat → Option Nat
  | [], _ => none
  | n :: _, 0 => some n
  | _ :: rest, k + 1 => historyOrigin rest k

def pipeSpec (depth : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) : α :=
  match depth with
  | 0 => input t
  | d + 1 => historyRead initial input (serviceHistory enable t) d

theorem pipeState_contract (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t k : Nat) :
    pipeState initial enable input t k =
      historyRead initial input (serviceHistory enable t) k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
      cases h : enable t <;> cases k <;>
        simp [pipeState, serviceHistory, h, pipeShift, historyRead, ih]

theorem pipeOut_contract (depth : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) :
    pipeOut depth initial enable input t = pipeSpec depth initial enable input t := by
  cases depth <;> simp [pipeOut, pipeSpec, pipeState_contract]

theorem pipeState_initial (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) : pipeState initial enable input 0 = initial := rfl

theorem pipeState_hold (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) (h : enable t = false) :
    pipeState initial enable input (t + 1) = pipeState initial enable input t := by
  simp [pipeState, h]

theorem pipeState_load (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) (h : enable t = true) :
    pipeState initial enable input (t + 1) =
      pipeShift (pipeState initial enable input t) (input t) := by
  simp [pipeState, h]

theorem pipeOut_zero (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) : pipeOut 0 initial enable input t = input t := rfl

theorem pipeOut_hold (d : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) (h : enable t = false) :
    pipeOut (d + 1) initial enable input (t + 1) =
      pipeOut (d + 1) initial enable input t := by
  simp [pipeOut, pipeState_hold initial enable input t h]

theorem historyRead_origin (initial : PipeState α) (input : Nat → α)
    (history : List Nat) (k n : Nat) (h : historyOrigin history k = some n) :
    historyRead initial input history k = input n := by
  induction history generalizing k with
  | nil => simp [historyOrigin] at h
  | cons first rest ih =>
      cases k with
      | zero =>
          have hn : first = n := by simpa [historyOrigin] using h
          simp [historyRead, hn]
      | succ k => exact ih k (by simpa [historyOrigin] using h)

theorem historyRead_startup (initial : PipeState α) (input : Nat → α)
    (history : List Nat) (k : Nat) (h : history.length ≤ k) :
    historyRead initial input history k = initial (k - history.length) := by
  induction history generalizing k with
  | nil => simp [historyRead]
  | cons first rest ih =>
      cases k with
      | zero => simp at h
      | succ k =>
          have hr : rest.length ≤ k := by simpa using h
          simpa [historyRead] using ih k hr

theorem historyOrigin_none_iff (history : List Nat) (k : Nat) :
    historyOrigin history k = none ↔ history.length ≤ k := by
  induction history generalizing k with
  | nil => simp [historyOrigin]
  | cons first rest ih =>
      cases k <;> simp [historyOrigin, ih]

theorem historyRead_origin_stream (history : List Nat) (k : Nat) :
    historyRead (fun _ => none) some history k = historyOrigin history k := by
  induction history generalizing k with
  | nil => rfl
  | cons first rest ih => cases k <;> simp [historyRead, historyOrigin, ih]

/-- Executable ghost origin: the same pipeline, storing unique input timestamps.
`none` means initial state, not a hardware validity signal. -/
def pipeOrigin (depth : Nat) (enable : Nat → Bool) (t : Nat) : Option Nat :=
  pipeOut depth (fun _ => none) enable some t

theorem pipeOrigin_zero (enable : Nat → Bool) (t : Nat) :
    pipeOrigin 0 enable t = some t := rfl

theorem pipeOrigin_contract (d : Nat) (enable : Nat → Bool) (t : Nat) :
    pipeOrigin (d + 1) enable t = historyOrigin (serviceHistory enable t) d := by
  simp [pipeOrigin, pipeOut, pipeState_contract, historyRead_origin_stream]

theorem pipeOut_origin (d : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t n : Nat) (h : pipeOrigin (d + 1) enable t = some n) :
    pipeOut (d + 1) initial enable input t = input n := by
  rw [pipeOrigin_contract] at h
  exact (pipeState_contract initial enable input t d).trans
    (historyRead_origin initial input (serviceHistory enable t) d n h)

theorem pipeOut_startup (d : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) (h : serviceCount enable t ≤ d) :
    pipeOut (d + 1) initial enable input t = initial (d - serviceCount enable t) := by
  exact (pipeState_contract initial enable input t d).trans
    (historyRead_startup initial input (serviceHistory enable t) d h)

theorem pipeOrigin_startup_iff (d : Nat) (enable : Nat → Bool) (t : Nat) :
    pipeOrigin (d + 1) enable t = none ↔ serviceCount enable t ≤ d := by
  rw [pipeOrigin_contract]
  exact historyOrigin_none_iff _ _

theorem serviceCount_zero (enable : Nat → Bool) : serviceCount enable 0 = 0 := rfl

theorem serviceCount_step (enable : Nat → Bool) (t : Nat) :
    serviceCount enable (t + 1) = serviceCount enable t + (if enable t then 1 else 0) := by
  cases h : enable t <;> simp [serviceCount, serviceHistory, h]

theorem serviceCount_le_step (enable : Nat → Bool) (t : Nat) :
    serviceCount enable t ≤ serviceCount enable (t + 1) := by
  rw [serviceCount_step]
  omega

theorem serviceCount_mono_add (enable : Nat → Bool) (t extra : Nat) :
    serviceCount enable t ≤ serviceCount enable (t + extra) := by
  induction extra with
  | zero => simp
  | succ extra ih =>
      exact Nat.le_trans ih (serviceCount_le_step enable (t + extra))

theorem serviceCount_mono (enable : Nat → Bool) (s t : Nat) (h : s ≤ t) :
    serviceCount enable s ≤ serviceCount enable t := by
  have heq : s + (t - s) = t := by omega
  simpa [heq] using serviceCount_mono_add enable s (t - s)

theorem serviceCount_after_admission (enable : Nat → Bool) (n t : Nat)
    (hen : enable n = true) (hnt : n < t) :
    serviceCount enable n + 1 ≤ serviceCount enable t := by
  have hmono := serviceCount_mono enable (n + 1) t (by omega)
  simpa [serviceCount_step, hen] using hmono

theorem serviceHistory_identity (enable : Nat → Bool) (t k n : Nat)
    (h : historyOrigin (serviceHistory enable t) k = some n) :
    enable n = true ∧ n < t ∧
      serviceCount enable t = serviceCount enable n + k + 1 := by
  induction t generalizing k n with
  | zero => simp [serviceHistory, historyOrigin] at h
  | succ t ih =>
      cases he : enable t with
      | false =>
          have old := ih k n (by simpa [serviceHistory, he] using h)
          have hlt := old.2.1
          refine ⟨old.1, by omega, ?_⟩
          simpa [serviceCount_step, he] using old.2.2
      | true =>
          cases k with
          | zero =>
              have hn : t = n := by simpa [serviceHistory, he, historyOrigin] using h
              subst n
              exact ⟨he, by omega, by simp [serviceCount_step, he]⟩
          | succ k =>
              have old := ih k n (by simpa [serviceHistory, he, historyOrigin] using h)
              have hlt := old.2.1
              have hcount := old.2.2
              refine ⟨old.1, by omega, ?_⟩
              rw [serviceCount_step, he]
              simp only [↓reduceIte]
              omega

theorem serviceHistory_locate (enable : Nat → Bool) (t n : Nat)
    (hen : enable n = true) (hnt : n < t) :
    historyOrigin (serviceHistory enable t)
      (serviceCount enable t - serviceCount enable n - 1) = some n := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
      cases he : enable t with
      | false =>
          have hne : n ≠ t := by
            intro h
            subst n
            simp [he] at hen
          have old := ih n hen (by omega)
          simpa [serviceHistory, serviceCount_step, he] using old
      | true =>
          by_cases hn : n = t
          · subst n
            simp [serviceHistory, serviceCount_step, he, historyOrigin]
          · have hlt : n < t := by omega
            have old := ih n hen hlt
            have hc := serviceCount_after_admission enable n t hen hlt
            have hk : serviceCount enable t + 1 - serviceCount enable n - 1 =
                (serviceCount enable t - serviceCount enable n - 1) + 1 := by omega
            simp only [serviceHistory, he, ↓reduceIte]
            rw [serviceCount_step, he]
            simp only [↓reduceIte]
            rw [hk]
            exact old

theorem pipeOrigin_identity (d : Nat) (enable : Nat → Bool) (t n : Nat)
    (h : pipeOrigin (d + 1) enable t = some n) :
    enable n = true ∧ n < t ∧
      serviceCount enable t = serviceCount enable n + (d + 1) := by
  rw [pipeOrigin_contract] at h
  have result := serviceHistory_identity enable t d n h
  exact ⟨result.1, result.2.1, by simpa [Nat.add_assoc] using result.2.2⟩

/-- Input-side progress: after admission and exactly `d` further services, the
sample occupies the output of a pipeline of depth `d+1`. No output-side premise. -/
theorem pipeOrigin_progress (d : Nat) (enable : Nat → Bool) (n t : Nat)
    (hen : enable n = true) (hnt : n < t)
    (hc : serviceCount enable t = serviceCount enable n + (d + 1)) :
    pipeOrigin (d + 1) enable t = some n := by
  rw [pipeOrigin_contract]
  have result := serviceHistory_locate enable t n hen hnt
  have hk : serviceCount enable t - serviceCount enable n - 1 = d := by omega
  simpa [hk] using result

theorem pipeOut_progress (d : Nat) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (n t : Nat) (hen : enable n = true) (hnt : n < t)
    (hc : serviceCount enable t = serviceCount enable n + (d + 1)) :
    pipeOut (d + 1) initial enable input t = input n := by
  exact pipeOut_origin d initial enable input t n
    (pipeOrigin_progress d enable n t hen hnt hc)

/-- Repeated held observations have the same service count. Two distinct
service positions cannot deliver the same admitted event. -/
theorem pipeOrigin_no_duplication (d : Nat) (enable : Nat → Bool) (s t n : Nat)
    (hs : pipeOrigin (d + 1) enable s = some n)
    (ht : pipeOrigin (d + 1) enable t = some n) :
    serviceCount enable s = serviceCount enable t := by
  have a := pipeOrigin_identity d enable s n hs
  have b := pipeOrigin_identity d enable t n ht
  have ha := a.2.2
  have hb := b.2.2
  omega

theorem pipeOrigin_order (d : Nat) (enable : Nat → Bool) (s t n m : Nat)
    (hs : pipeOrigin (d + 1) enable s = some n)
    (ht : pipeOrigin (d + 1) enable t = some m)
    (hc : serviceCount enable s < serviceCount enable t) : n < m := by
  have a := pipeOrigin_identity d enable s n hs
  have b := pipeOrigin_identity d enable t m ht
  have ha := a.2.2
  have hb := b.2.2
  by_cases h : n < m
  · exact h
  · have hmono := serviceCount_mono enable m n (by omega)
    omega

theorem serviceCount_always (t : Nat) : serviceCount (fun _ => true) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [serviceCount_step, ih]

/-- Productive witness for every latency and every input value, without a
finite horizon bound: all inputs are serviced and each appears at its exact clock. -/
theorem pipeOut_always_delivery (d : Nat) (initial : PipeState α) (input : Nat → α)
    (n : Nat) : pipeOut (d + 1) initial (fun _ => true) input (n + d + 1) = input n := by
  apply pipeOut_progress d initial (fun _ => true) input n (n + d + 1)
  · rfl
  · omega
  · simp [serviceCount_always, Nat.add_assoc]

theorem pipeOrigin_always_delivery (d n : Nat) :
    pipeOrigin (d + 1) (fun _ => true) (n + d + 1) = some n := by
  apply pipeOrigin_progress d (fun _ => true) n (n + d + 1)
  · rfl
  · omega
  · simp [serviceCount_always, Nat.add_assoc]

theorem pipeState_prefix (initial : PipeState α) (enable enable' : Nat → Bool)
    (input input' : Nat → α) (t : Nat)
    (he : ∀ n, n < t → enable n = enable' n)
    (hx : ∀ n, n < t → input n = input' n) :
    pipeState initial enable input t = pipeState initial enable' input' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hs := ih (fun n hn => he n (by omega)) (fun n hn => hx n (by omega))
      simp only [pipeState]
      rw [he t (by omega), hx t (by omega), hs]

theorem pipeOut_prefix (depth : Nat) (initial : PipeState α) (enable enable' : Nat → Bool)
    (input input' : Nat → α) (t : Nat)
    (he : ∀ n, n < t → enable n = enable' n)
    (hx : ∀ n, n ≤ t → input n = input' n) :
    pipeOut depth initial enable input t = pipeOut depth initial enable' input' t := by
  cases depth with
  | zero => exact hx t (by omega)
  | succ d =>
      exact congrFun (pipeState_prefix initial enable enable' input input' t he
        (fun n hn => hx n (by omega))) d

theorem pipeState_map (f : α → β) (initial : PipeState α) (enable : Nat → Bool)
    (input : Nat → α) (t k : Nat) :
    pipeState (fun i => f (initial i)) enable (fun n => f (input n)) t k =
      f (pipeState initial enable input t k) := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
      cases he : enable t <;> cases k <;> simp [pipeState, he, pipeShift, ih]

theorem pipeOut_map (f : α → β) (depth : Nat) (initial : PipeState α)
    (enable : Nat → Bool) (input : Nat → α) (t : Nat) :
    pipeOut depth (fun i => f (initial i)) enable (fun n => f (input n)) t =
      f (pipeOut depth initial enable input t) := by
  cases depth <;> simp [pipeOut, pipeState_map]

def pipeConcatInit (firstDepth : Nat) (first second : PipeState α) : PipeState α :=
  fun k => if k < firstDepth then first k else second (k - firstDepth)

@[simp] theorem pipeConcatInit_zero (first second : PipeState α) :
    pipeConcatInit 0 first second = second := by
  funext k
  simp [pipeConcatInit]

@[simp] theorem pipeConcatInit_constant (depth : Nat) (value : α) :
    pipeConcatInit depth (fun _ => value) (fun _ => value) = (fun _ => value) := by
  funext k
  simp [pipeConcatInit]

/-- Simultaneous-register composition, including independently initialized
stages, arbitrary stalls, and a combinational first child. -/
theorem pipeState_compose (firstDepth : Nat) (first second : PipeState α)
    (enable : Nat → Bool) (input : Nat → α) (t k : Nat) :
    pipeState (pipeConcatInit firstDepth first second) enable input t k =
      if k < firstDepth then pipeState first enable input t k
      else pipeState second enable (pipeOut firstDepth first enable input) t (k - firstDepth) := by
  cases firstDepth with
  | zero =>
      have hi : pipeConcatInit 0 first second = second := by
        funext j
        simp [pipeConcatInit]
      have hx : pipeOut 0 first enable input = input := by
        funext n
        rfl
      simp [hi, hx]
  | succ a =>
      induction t generalizing k with
      | zero => rfl
      | succ t ih =>
          cases he : enable t with
          | false => simp [pipeState, he, ih]
          | true =>
              cases k with
              | zero => simp [pipeState, he, pipeShift]
              | succ k =>
                  by_cases hk : k < a
                  · have hk' : k < a + 1 := by omega
                    have hks : k + 1 < a + 1 := by omega
                    simp [pipeState, he, pipeShift, ih, hk', hks]
                  · by_cases hka : k = a
                    · subst k
                      simp [pipeState, he, pipeShift, ih, pipeOut]
                    · have hk' : ¬ k < a + 1 := by omega
                      have hks : ¬ k + 1 < a + 1 := by omega
                      have hsub : k + 1 - (a + 1) = (k - (a + 1)) + 1 := by omega
                      simp [pipeState, he, pipeShift, ih, hk', hks, hsub]

theorem pipeOut_compose (firstDepth secondDepth : Nat) (first second : PipeState α)
    (enable : Nat → Bool) (input : Nat → α) (t : Nat) :
    pipeOut secondDepth second enable (pipeOut firstDepth first enable input) t =
      pipeOut (firstDepth + secondDepth) (pipeConcatInit firstDepth first second) enable input t := by
  cases secondDepth with
  | zero =>
      cases firstDepth <;> simp [pipeOut, pipeState_compose]
  | succ b =>
      have h : ¬ firstDepth + b < firstDepth := by omega
      simp [pipeOut, pipeState_compose, h]

end CasperLean.FirTapAsync
