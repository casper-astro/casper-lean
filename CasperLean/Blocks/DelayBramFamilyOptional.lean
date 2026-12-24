import CasperLean.Blocks.DelayBramEnabledRunProofs
import CasperLean.Blocks.DelayBramValueProofs
import CasperLean.Blocks.CountLimitedEnabledProofs
import CasperLean.Blocks.BusDelayCompleteOptional

namespace Casper.DelayBram

open Casper.Blocks Casper.HW

/-- Nonzero control decoding is independent of control metadata. Missing control
is false. This is the repository's optional-value convention, not a hardware
validity wire. -/
def optionalHigh (v : Option TV) : Bool :=
  match v with | none => false | some x => x.bits != 0

/-- The read-enable test used by the reference RAM interface. -/
def optionalRamEnabled (gated : Bool) (ins : Array (Array (Option TV))) (t : ℕ) : Bool :=
  !gated || optionalHigh (spramInput ins 3 t)

/-- A successful write event contains an address and the unmodified data bits.
Incomplete address/data/write inputs do not write, even when disabled. An empty
memory has no valid write address. -/
def optionalWrite (depth : ℕ) (gated : Bool) (ins : Array (Array (Option TV)))
    (t : ℕ) : Option (ℕ × ℕ) :=
  match spramInput ins 0 t, spramInput ins 1 t, spramInput ins 2 t with
  | some a, some d, some we =>
    if optionalRamEnabled gated ins t then
      if we.bits != 0 then
        if a.bits % depth < depth then some (a.bits % depth, d.bits) else none
      else none
    else none
  | _, _, _ => none

/-- Independent last-write memory: a function on addresses, initially zero,
updated only by admitted write events. It neither allocates an Array nor invokes
the primitive RAM state or transition implementation. -/
def optionalMemory (depth : ℕ) (gated : Bool) (ins : Array (Array (Option TV))) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, j => match optionalWrite depth gated ins t with
    | none => optionalMemory depth gated ins t j
    | some (a, bits) => if j = a then bits else optionalMemory depth gated ins t j

/-- Independent read observation. A complete disabled input holds the previous
read; an incomplete input emits none. Reads precede simultaneous writes. Output
metadata is latched from the initial data sample, with the public model fallback. -/
def optionalRead (depth : ℕ) (gated : Bool) (ins : Array (Array (Option TV))) :
    ℕ → Option TV
  | 0 => some ⟨spramInitialTy ins, 0⟩
  | t+1 =>
    match spramInput ins 0 t, spramInput ins 1 t, spramInput ins 2 t with
    | some a, some _, some _ =>
      if optionalRamEnabled gated ins t then
        some ⟨spramInitialTy ins, optionalMemory depth gated ins t (a.bits % depth)⟩
      else optionalRead depth gated ins t
    | _, _, _ => none

/-- At positive latency count only admitted reads. Disabled edges hold every stage,
even if the raw unregistered observation is missing. Zero latency bypasses the queue. -/
def optionalRamSpec (depth latency : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  servicedOutput latency (some ⟨spramInitialTy ins, 0⟩)
    (fun s => optionalRead depth gated ins (s+1)) (optionalRamEnabled gated ins) t

private theorem optional_set_getD (a : Array ℕ) (i j v : ℕ) :
    (a.set! i v).getD j 0 =
      if i < a.size ∧ j = i then v else a.getD j 0 := by
  by_cases hi : i < a.size
  · by_cases hj : j = i
    · subst j
      simp [hi]
    · simpa [hi, hj, Array.getElem!_eq_getD] using
        Array.getElem!_set!_ne a i j v (Ne.symm hj)
  · simp [Array.set!_eq_setIfInBounds,
      Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt hi), hi]

private theorem optional_setIfInBounds_getD (a : Array ℕ) (i j v : ℕ) :
    (a.setIfInBounds i v).getD j 0 =
      if i < a.size ∧ j = i then v else a.getD j 0 := by
  simpa [Array.set!_eq_setIfInBounds] using optional_set_getD a i j v

/-- Every actual RAM state retains its configured physical depth, including zero. -/
theorem optional_ram_size (depth : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    (spramState depth gated ins t).1.size = depth := by
  induction t with
  | zero => simp [spramState]
  | succ t ih =>
    cases ha : spramInput ins 0 t <;> cases hd : spramInput ins 1 t <;>
      cases hw : spramInput ins 2 t
    all_goals simp only [spramState, spramAdvance, ha, hd, hw]
    all_goals (try split_ifs) <;> simp_all

/-- Array-backed primitive storage refines the independently represented
last-write memory for every address and every optional input history. -/
theorem optional_memory_refinement (depth : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (t j : ℕ) :
    (spramState depth gated ins t).1.getD j 0 = optionalMemory depth gated ins t j := by
  induction t with
  | zero =>
    simp only [spramState, optionalMemory, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  | succ t ih =>
    cases ha : spramInput ins 0 t <;> cases hd : spramInput ins 1 t <;>
      cases hw : spramInput ins 2 t <;> cases h3 : spramInput ins 3 t
    all_goals simp only [spramState, spramAdvance, spramEnabled, optionalMemory, optionalWrite,
      optionalRamEnabled, optionalHigh, ha, hd, hw, h3]
    all_goals (try split_ifs) <;>
      simp_all [optional_setIfInBounds_getD, optional_ram_size,
        -Array.getD_eq_getD_getElem?]

/-- Primitive held-read state refines the independent read-before-write
observation, without fixed-type, presence, or canonical-control assumptions. -/
theorem optional_read_refinement (depth : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    (spramState depth gated ins t).2 = optionalRead depth gated ins t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases ha : spramInput ins 0 t <;> cases hd : spramInput ins 1 t <;>
      cases hw : spramInput ins 2 t <;> cases h3 : spramInput ins 3 t
    all_goals simp only [spramState, spramAdvance, spramEnabled, optionalRead,
      optionalRamEnabled, optionalHigh, ha, hd, hw, h3]
    all_goals (try split_ifs) <;>
      simp_all [optional_memory_refinement, -Array.getD_eq_getD_getElem?]

/-- The actual primitive's entire finite output equals the independent memory
and observation specification. This also covers empty depth, arbitrary latency,
absent inputs, changing metadata, and noncanonical nonzero enable words. -/
theorem optional_ram_contract (depth latency T : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) :
    spramSem depth latency gated ins T =
      #[(Array.range (T+1)).map (optionalRamSpec depth latency gated ins)] := by
  rw [spramSem_trace]
  apply congrArg (fun a : Array (Option TV) => #[a])
  apply Array.map_congr_left
  intro t _
  unfold optionalRamSpec
  apply servicedOutput_congr
  · exact fun s _ => optional_read_refinement depth gated ins (s+1)
  · intro s _
    unfold spramEnabled optionalRamEnabled optionalHigh
    cases spramInput ins 3 s <;> rfl

theorem optional_ram_value (depth latency T t : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((spramSem depth latency gated ins T)[0]?.bind (·[t]?)).getD none =
      optionalRamSpec depth latency gated ins t := by
  rw [optional_ram_contract]
  simp [show t < T+1 by omega]

/-- Register reference defined by the newest enabled input event, including an
admitted none. Its selection is independent of the register transition function. -/
def optionalRegisterSpec (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (admittedHistory (fun s => delayEnInput ins 0 s)
    (fun s => optionalHigh (delayEnInput ins 1 s)) t)[0]?.getD
      (some ⟨delayEnInitialTy ins, 0⟩)

theorem optional_register_state (ins : Array (Array (Option TV))) (t : ℕ) :
    delayEnState ins t = optionalRegisterSpec ins t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : delayEnEnabled ins t = optionalHigh (delayEnInput ins 1 t) := by
      unfold delayEnEnabled optionalHigh
      cases delayEnInput ins 1 t <;> rfl
    simp only [optionalRegisterSpec] at ih ⊢
    simp only [delayEnState, admittedHistory, he]
    split_ifs <;> simp_all

theorem optional_register_contract (ins : Array (Array (Option TV))) (T : ℕ) :
    delayEnSem ins T = #[(List.range (T+1)).toArray.map (optionalRegisterSpec ins)] := by
  have hs : delayEnState ins = optionalRegisterSpec ins := funext (optional_register_state ins)
  rw [delayEnSem_eq, hs]

/-- Missing or noncanonical enable data is interpreted solely by its nonzero
bits. The counter counts such input-side events; it has no data-presence premise. -/
theorem optional_counter_contract (w limit T : ℕ) (hlimit : limit < 2^w)
    (ins : Array (Array (Option TV))) :
    countLimitedSem w limit true ins T =
      #[(List.range (T+1)).toArray.map fun t =>
        some ⟨{w := w}, enabledCount
          (fun s => optionalHigh (spramInput ins 0 s)) t % (limit+1)⟩] := by
  rw [countLimitedSem_eq]
  apply congrArg (fun a : Array (Option TV) => #[a])
  apply Array.map_congr_left
  intro t ht
  have ht' : t ≤ T := by simp at ht; omega
  rw [countLimitedState_enabled w limit T hlimit ins
    (fun s => optionalHigh (spramInput ins 0 s))
    (by
      intro s hs
      unfold countLimitedEnabled optionalHigh spramInput
      cases (ins.getD 0 #[]).getD s none <;> rfl) t (by omega)]

/-- Equality of a bounded public input prefix. Only the indicated input ports
are compared; extra, unused ports impose no environmental restriction. -/
def optionalInputsAgree (ports horizon : ℕ)
    (ins ins' : Array (Array (Option TV))) : Prop :=
  ∀ j, j < ports → ∀ s, s ≤ horizon → spramInput ins j s = spramInput ins' j s

theorem optional_write_prefix (depth horizon t : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 4 horizon ins ins') (ht : t ≤ horizon) :
    optionalWrite depth gated ins t = optionalWrite depth gated ins' t := by
  simp only [optionalWrite, optionalRamEnabled,
    h 0 (by omega) t ht, h 1 (by omega) t ht,
    h 2 (by omega) t ht, h 3 (by omega) t ht]; rfl

theorem optional_memory_prefix (depth horizon t j : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 4 horizon ins ins') (ht : t ≤ horizon+1) :
    optionalMemory depth gated ins t j = optionalMemory depth gated ins' t j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hw := optional_write_prefix depth horizon t gated ins ins' h (by omega)
    simp only [optionalMemory, hw]
    cases optionalWrite depth gated ins' t with
    | none => exact ih (by omega)
    | some p =>
      rcases p with ⟨a, bits⟩
      by_cases hj : j = a
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        exact ih (by omega)

theorem optional_read_prefix (depth horizon t : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 4 horizon ins ins') (ht : t ≤ horizon+1) :
    optionalRead depth gated ins t = optionalRead depth gated ins' t := by
  have hty : spramInitialTy ins = spramInitialTy ins' := by
    simp only [spramInitialTy, h 1 (by omega) 0 (by omega)]
  induction t with
  | zero => simp only [optionalRead, hty]
  | succ t ih =>
    have hs : t ≤ horizon := by omega
    have hm (j : ℕ) := optional_memory_prefix depth horizon t j gated ins ins' h (by omega)
    have hp := ih (by omega)
    simp only [optionalRead, optionalRamEnabled,
      h 0 (by omega) t hs, h 1 (by omega) t hs,
      h 2 (by omega) t hs, h 3 (by omega) t hs, hty, hm, hp]; rfl

/-- RAM observations depend only on the available input prefix, including the
initial sample that determines metadata. Future samples cannot change a past read. -/
theorem optional_ram_prefix (depth latency horizon t : ℕ) (gated : Bool)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 4 horizon ins ins') (ht : t ≤ horizon) :
    optionalRamSpec depth latency gated ins t = optionalRamSpec depth latency gated ins' t := by
  have hty : spramInitialTy ins = spramInitialTy ins' := by
    simp only [spramInitialTy, h 1 (by omega) 0 (by omega)]
  unfold optionalRamSpec
  rw [hty]
  apply servicedOutput_congr
  · intro s hs
    exact optional_read_prefix depth horizon (s+1) gated ins ins' h (by omega)
  · intro s hs
    unfold optionalRamEnabled
    rw [h 3 (by omega) s (by omega)]

theorem optional_register_prefix (horizon t : ℕ)
    (ins ins' : Array (Array (Option TV)))
    (h : optionalInputsAgree 2 horizon ins ins') (ht : t ≤ horizon) :
    optionalRegisterSpec ins t = optionalRegisterSpec ins' t := by
  have hd (s : ℕ) (hs : s ≤ horizon) : delayEnInput ins 0 s = delayEnInput ins' 0 s :=
    h 0 (by omega) s hs
  have he (s : ℕ) (hs : s ≤ horizon) : delayEnInput ins 1 s = delayEnInput ins' 1 s :=
    h 1 (by omega) s hs
  have hty : delayEnInitialTy ins = delayEnInitialTy ins' := by
    simp only [delayEnInitialTy, hd 0 (by omega)]
  have hh := admittedHistory_congr (fun s => delayEnInput ins 0 s)
    (fun s => delayEnInput ins' 0 s)
    (fun s => optionalHigh (delayEnInput ins 1 s))
    (fun s => optionalHigh (delayEnInput ins' 1 s)) t
    (by intro s hs; exact hd s (by omega))
    (by intro s hs; rw [he s (by omega)])
  simp only [optionalRegisterSpec, hh, hty]

/-- Missing data yields no raw observation. A stalled register ignores it. -/
theorem optional_missing_read (depth t : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (hd : spramInput ins 1 t = none) :
    optionalRead depth gated ins (t+1) = none := by
  cases ha : spramInput ins 0 t <;> simp [optionalRead, ha, hd]

/-- A complete disabled read holds its previous optional observation. -/
theorem optional_disabled_read (depth t : ℕ) (gated : Bool)
    (ins : Array (Array (Option TV))) (a d we : TV)
    (ha : spramInput ins 0 t = some a) (hd : spramInput ins 1 t = some d)
    (hw : spramInput ins 2 t = some we) (he : optionalRamEnabled gated ins t = false) :
    optionalRead depth gated ins (t+1) = optionalRead depth gated ins t := by
  simp [optionalRead, ha, hd, hw, he]

/-- Noncanonical control metadata and a nonzero word are still an enabled event. -/
theorem optional_noncanonical_control : optionalHigh (some ⟨{w := 0}, 9⟩) = true := rfl

/-- A present enable can admit an absent data value into a register. -/
theorem optional_missing_register_witness :
    optionalRegisterSpec #[#[none], #[some ⟨{w := 1, bool := true}, 9⟩]] 1 = none := rfl

/-- Read-before-write retains unmasked data bits and the initial metadata even
if later data uses another type. The stored word 7 is deliberately outside w=2. -/
theorem optional_metadata_witness :
    optionalRamSpec 2 0 false
      #[#[some ⟨{w := 1}, 0⟩, some ⟨{w := 1}, 0⟩],
        #[some ⟨{w := 2}, 7⟩, some ⟨{w := 8}, 99⟩],
        #[some ⟨{w := 1, bool := true}, 1⟩, some ⟨{w := 1, bool := true}, 0⟩]] 1 =
      some ⟨{w := 2}, 7⟩ := rfl

end Casper.DelayBram
