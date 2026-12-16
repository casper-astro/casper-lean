import Std

/-!
Executable delay machines used by the `auto_tap` wrapper.  The RAM model reads
the addressed old cell and then writes the current input.  Its storage is an
actual recursively updated function; the temporal formula is proved separately.
Pipeline startup values are listed in chronological output order.
-/

namespace Casper.AutoTap.Delay

universe u
variable {α : Type u}

/-- Register `0` receives the newest sample; higher registers receive their
predecessor's old value.  Registers above a chosen physical delay are unused. -/
def shiftState (registers input : Nat → α) : Nat → Nat → α
  | 0, k => registers k
  | t + 1, 0 => input t
  | t + 1, k + 1 => shiftState registers input t k

/-- A pipeline of `delay` registers.  `startup t` is the output visible at clock
`t < delay`; it is implemented by the corresponding reversed initial register. -/
def shiftRead (delay : Nat) (startup input : Nat → α) (t : Nat) : α :=
  match delay with
  | 0 => input t
  | d + 1 => shiftState (fun k => startup (d - k)) input t d

/-- Independent time-indexed contract for every physical shift register. -/
theorem shiftState_spec (registers input : Nat → α) (t k : Nat) :
    shiftState registers input t k =
      if t ≤ k then registers (k - t) else input (t - k - 1) := by
  induction t generalizing k with
  | zero => simp [shiftState]
  | succ t ih =>
    cases k with
    | zero =>
      rw [shiftState, if_neg (by omega : ¬ t + 1 ≤ 0)]
      congr 1
    | succ k =>
      rw [shiftState, ih]
      by_cases h : t ≤ k
      · rw [if_pos h, if_pos (by omega : t + 1 ≤ k + 1)]
        congr 1
        omega
      · rw [if_neg h, if_neg (by omega : ¬ t + 1 ≤ k + 1)]
        congr 1
        omega

/-- Exact fill and latency for arbitrary startup values and arbitrary histories,
including the combinational zero-delay case. -/
theorem shiftRead_spec (delay : Nat) (startup input : Nat → α) (t : Nat) :
    shiftRead delay startup input t =
      if t < delay then startup t else input (t - delay) := by
  cases delay with
  | zero => simp [shiftRead]
  | succ d =>
    rw [shiftRead, shiftState_spec]
    by_cases h : t < d + 1
    · rw [if_pos (by omega : t ≤ d), if_pos h]
      congr 1
      omega
    · rw [if_neg (by omega : ¬ t ≤ d), if_neg h]
      congr 1

theorem shiftRead_delivery (delay n : Nat) (startup input : Nat → α) :
    shiftRead delay startup input (n + delay) = input n := by
  rw [shiftRead_spec, if_neg (by omega)]
  congr 1
  omega

theorem shiftRead_zero (startup input : Nat → α) (t : Nat) :
    shiftRead 0 startup input t = input t := rfl

/-- Free-running modulo address counter. -/
def pointer (slots t : Nat) : Nat := t % slots

theorem pointer_lt {slots : Nat} (hslots : 0 < slots) (t : Nat) :
    pointer slots t < slots := Nat.mod_lt t hslots

/-- The modulo schedule has precisely the source counter's wrap-at-`slots-1`
transition; there is no hidden enable or reset in this delay machine. -/
theorem pointer_next {slots : Nat} (hslots : 0 < slots) (t : Nat) :
    pointer slots (t + 1) =
      if pointer slots t + 1 < slots then pointer slots t + 1 else 0 := by
  unfold pointer
  by_cases hone : slots = 1
  · subst slots
    simp [Nat.mod_one]
  · have hlarge : 1 < slots := by omega
    have h := Nat.mod_add_mod_eq (a := t) (b := 1) (c := slots)
    rw [Nat.mod_eq_of_lt hlarge] at h
    have hp := Nat.mod_lt t hslots
    by_cases hnext : t % slots + 1 < slots
    · rw [if_pos hnext] at h ⊢
      omega
    · rw [if_neg hnext] at h ⊢
      omega

/-- A positive offset strictly below one ring length cannot name the same cell. -/
theorem pointer_offset_ne {slots offset : Nat} (hpos : 0 < offset)
    (hoffset : offset < slots) (t : Nat) :
    (t + offset) % slots ≠ t % slots := by
  have h := Nat.mod_add_mod_eq (a := t) (b := offset) (c := slots)
  rw [Nat.mod_eq_of_lt hoffset] at h
  by_cases hcarry : t % slots + offset < slots
  · rw [if_pos hcarry] at h
    intro heq
    omega
  · rw [if_neg hcarry] at h
    intro heq
    omega

/-- Memory immediately before the read at clock `t`.  Each transition writes
one cell, preserving every other cell.  All cells initially contain `initial`.
The source's valid BRAM configuration uses more than one slot; the proof also
covers the well-defined one-slot boundary. -/
def ringMemory (slots : Nat) (initial : α) (input : Nat → α) : Nat → Nat → α
  | 0, _ => initial
  | t + 1, address =>
      if address = pointer slots t then input t
      else ringMemory slots initial input t address

/-- Old addressed data, before the simultaneous write is applied. -/
def ringRead (slots : Nat) (initial : α) (input : Nat → α) (t : Nat) : α :=
  ringMemory slots initial input t (pointer slots t)

theorem ringMemory_initial (slots : Nat) (initial : α) (input : Nat → α)
    (address : Nat) : ringMemory slots initial input 0 address = initial := rfl

theorem ringWrite_at (slots t : Nat) (initial : α) (input : Nat → α) :
    ringMemory slots initial input (t + 1) (pointer slots t) = input t := by
  simp [ringMemory]

theorem ringWrite_other (slots t address : Nat) (initial : α) (input : Nat → α)
    (h : address ≠ pointer slots t) :
    ringMemory slots initial input (t + 1) address =
      ringMemory slots initial input t address := by
  simp [ringMemory, h]

/-- Complete storage invariant in circular order from the current read pointer.
It proves the contents of every reachable cell, not only the output cell. -/
theorem ringMemory_cycle {slots : Nat} (hslots : 0 < slots)
    (initial : α) (input : Nat → α) (t k : Nat) (hk : k < slots) :
    ringMemory slots initial input t ((t + k) % slots) =
      if t + k < slots then initial else input (t + k - slots) := by
  induction t generalizing k with
  | zero => simp [ringMemory, hk]
  | succ t ih =>
    by_cases hwrap : k + 1 = slots
    · have haddress : (t + 1 + k) % slots = pointer slots t := by
        have hsum : t + 1 + k = t + slots := by omega
        rw [hsum, Nat.add_mod_right]
        rfl
      rw [ringMemory, if_pos haddress, if_neg (by omega : ¬ t + 1 + k < slots)]
      congr 1
      omega
    · have hnext : k + 1 < slots := by omega
      have hsum : t + 1 + k = t + (k + 1) := by omega
      have haddress : (t + 1 + k) % slots ≠ pointer slots t := by
        rw [hsum]
        exact pointer_offset_ne (by omega) hnext t
      rw [ringMemory, if_neg haddress]
      simpa only [hsum] using ih (k + 1) hnext

/-- Read-before-write ring storage delays every arbitrary input by exactly one
ring length, with explicitly initialized fill outputs. -/
theorem ringRead_spec {slots : Nat} (hslots : 0 < slots)
    (initial : α) (input : Nat → α) (t : Nat) :
    ringRead slots initial input t =
      if t < slots then initial else input (t - slots) := by
  simpa only [ringRead, pointer, Nat.add_zero] using
    ringMemory_cycle hslots initial input t 0 hslots

theorem ringRead_delivery {slots : Nat} (hslots : 0 < slots)
    (initial : α) (input : Nat → α) (n : Nat) :
    ringRead slots initial input (n + slots) = input n := by
  rw [ringRead_spec hslots, if_neg (by omega)]
  congr 1
  omega

/-- Addressed RAM data followed by the independently initialized output pipe.
This exposes both distinct startup regions of the source's BRAM realization. -/
def ramRead (slots latency : Nat) (initial : α) (startup input : Nat → α)
    (t : Nat) : α :=
  shiftRead latency startup (ringRead slots initial input) t

theorem ramRead_spec {slots : Nat} (hslots : 0 < slots) (latency : Nat)
    (initial : α) (startup input : Nat → α) (t : Nat) :
    ramRead slots latency initial startup input t =
      if t < latency then startup t
      else if t < slots + latency then initial
      else input (t - (slots + latency)) := by
  rw [ramRead, shiftRead_spec]
  by_cases hpipe : t < latency
  · rw [if_pos hpipe, if_pos hpipe]
  · rw [if_neg hpipe, if_neg hpipe, ringRead_spec hslots]
    by_cases hfill : t < slots + latency
    · rw [if_pos hfill, if_pos (by omega : t - latency < slots)]
    · rw [if_neg hfill, if_neg (by omega : ¬ t - latency < slots)]
      congr 1
      omega

/-- With the source relation `slots + latency = totalDelay`, the realized
BRAM path has exactly the intended total delay after its two startup regions. -/
theorem ramRead_totalDelay {slots : Nat} (hslots : 0 < slots)
    (latency totalDelay : Nat) (hsum : slots + latency = totalDelay)
    (initial : α) (startup input : Nat → α) (t : Nat) :
    ramRead slots latency initial startup input t =
      if t < latency then startup t
      else if t < totalDelay then initial else input (t - totalDelay) := by
  simpa only [hsum] using ramRead_spec hslots latency initial startup input t

theorem ramRead_delivery {slots : Nat} (hslots : 0 < slots) (latency n : Nat)
    (initial : α) (startup input : Nat → α) :
    ramRead slots latency initial startup input (n + (slots + latency)) = input n := by
  rw [ramRead_spec hslots, if_neg (by omega), if_neg (by omega)]
  congr 1
  omega

/-- Event identities survive storage and latency even when payloads coincide.
`none` describes the chosen diagnostic startup convention, not a hardware-valid
signal introduced by this wrapper. -/
theorem ramRead_tagged {slots : Nat} (hslots : 0 < slots) (latency : Nat)
    (input : Nat → α) (t : Nat) :
    ramRead slots latency none (fun _ => none) (fun n => some (n, input n)) t =
      if t < slots + latency then none
      else some (t - (slots + latency), input (t - (slots + latency))) := by
  rw [ramRead_spec hslots]
  by_cases hpipe : t < latency
  · rw [if_pos hpipe, if_pos (by omega : t < slots + latency)]
  · rw [if_neg hpipe]

/-- The delivered tagged event at every source clock has exactly one delivery
clock, independent of the payload values. -/
theorem ramRead_tag_delivery_iff {slots : Nat} (hslots : 0 < slots)
    (latency n t : Nat) (input : Nat → α) :
    ramRead slots latency none (fun _ => none) (fun k => some (k, input k)) t =
        some (n, input n) ↔ t = n + (slots + latency) := by
  rw [ramRead_tagged hslots]
  by_cases hfill : t < slots + latency
  · rw [if_pos hfill]
    constructor
    · intro h
      cases h
    · intro h
      omega
  · rw [if_neg hfill]
    constructor
    · intro h
      have hevent : t - (slots + latency) = n := by
        exact congrArg Prod.fst (Option.some.inj h)
      omega
    · intro h
      subst t
      simp

theorem delivery_order (totalDelay a b : Nat) :
    a + totalDelay < b + totalDelay ↔ a < b := by omega

theorem delivery_injective (totalDelay a b : Nat) :
    a + totalDelay = b + totalDelay ↔ a = b := by omega

end Casper.AutoTap.Delay
