import Std

/-!
# The read-before-write circular RAM used by `dsp48e_bram_vacc`

The source child has an always-enabled counter and RAM.  `K = vec_len - 4`
addresses are visited, although the allocated RAM is larger.  The two RAM
output registers are represented in the parent model, not hidden here.
All addresses outside the active ring remain observable through `slots`.
-/

namespace Casper.Dsp48eBramVacc

universe u

/-- Physical memory cells and the source's free-running limited counter. -/
structure Ring (α : Type u) where
  slots : Nat → α
  cursor : Nat

namespace Ring

variable {α : Type u}

def initial (zero : α) : Ring α := ⟨fun _ => zero, 0⟩

/-- Combinational old-data read: the parent clocks this value into its first
RAM output register before performing the simultaneous write. -/
def read (K : Nat) (s : Ring α) : α := s.slots (s.cursor % K)

def step (K : Nat) (s : Ring α) (input : α) : Ring α :=
  { slots := fun a => if a = s.cursor % K then input else s.slots a
    cursor := (s.cursor + 1) % K }

/-- A logical view beginning at the current physical read/write address. -/
def view (K : Nat) (s : Ring α) (i : Nat) : α :=
  s.slots ((s.cursor + i) % K)

theorem read_eq_view_zero (K : Nat) (s : Ring α) :
    read K s = view K s 0 := by
  simp [read, view]

theorem initial_cursor (zero : α) : (initial zero).cursor = 0 := rfl

theorem initial_view (K i : Nat) (zero : α) :
    view K (initial zero) i = zero := rfl

theorem initial_read (K : Nat) (zero : α) :
    read K (initial zero) = zero := rfl

theorem step_cursor_lt (K : Nat) (hK : 0 < K) (s : Ring α) (input : α) :
    (step K s input).cursor < K := by
  exact Nat.mod_lt _ hK

theorem step_written (K : Nat) (s : Ring α) (input : α) :
    (step K s input).slots (s.cursor % K) = input := by
  simp [step]

theorem step_slots_other (K : Nat) (s : Ring α) (input : α) (a : Nat)
    (ha : a ≠ s.cursor % K) :
    (step K s input).slots a = s.slots a := by
  simp [step, ha]

/-- The physically allocated but unvisited cells are never modified. -/
theorem step_slots_inactive (K : Nat) (hK : 0 < K)
    (s : Ring α) (input : α) (a : Nat) (ha : K ≤ a) :
    (step K s input).slots a = s.slots a := by
  apply step_slots_other
  have hm := Nat.mod_lt s.cursor hK
  omega

private theorem shift_address (K c i : Nat) :
    (((c + 1) % K + i) % K) = (c + (i + 1)) % K := by
  calc
    ((c + 1) % K + i) % K = (((c + 1) % K) % K + i % K) % K :=
      Nat.add_mod _ _ _
    _ = ((c + 1) % K + i % K) % K := by rw [Nat.mod_mod]
    _ = (c + 1 + i) % K := (Nat.add_mod _ _ _).symm
    _ = (c + (i + 1)) % K := by congr 1 <;> omega

/-- Moving a positive number of positions strictly less than the ring size
cannot alias the current cell. -/
private theorem offset_ne_cursor (K c j : Nat)
    (hc : c < K) (hj0 : 0 < j) (hjK : j < K) :
    (c + j) % K ≠ c := by
  by_cases hsmall : c + j < K
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hwrap : K ≤ c + j := by omega
    have hrest : c + j - K < K := by omega
    have heq : c + j = (c + j - K) + K := by omega
    have hmod : (c + j) % K = c + j - K := by
      calc
        (c + j) % K = ((c + j - K) + K) % K := congrArg (fun a => a % K) heq
        _ = ((c + j - K) % K + K % K) % K := Nat.add_mod _ _ _
        _ = c + j - K := by simp [Nat.mod_eq_of_lt hrest]
    rw [hmod]
    omega

/-- The exact read-before-write ring law.  After one clock, every future read
advances by one position and the final position contains this clock's write.
No RAM correctness assumption occurs in the hypotheses. -/
theorem view_step (K : Nat) (hK : 0 < K) (s : Ring α) (input : α)
    (i : Nat) (hc : s.cursor < K) (hi : i < K) :
    view K (step K s input) i =
      if i + 1 < K then view K s (i + 1) else input := by
  have hcmod : s.cursor % K = s.cursor := Nat.mod_eq_of_lt hc
  change (if (((s.cursor + 1) % K + i) % K) = s.cursor % K
    then input else s.slots (((s.cursor + 1) % K + i) % K)) = _
  simp only [shift_address, hcmod]
  by_cases hnext : i + 1 < K
  · have hn : (s.cursor + (i + 1)) % K ≠ s.cursor :=
      offset_ne_cursor K s.cursor (i + 1) hc (by omega) hnext
    simp [hnext, hn, view]
  · have hlast : i + 1 = K := by omega
    have hreturn : (s.cursor + (i + 1)) % K = s.cursor := by
      rw [hlast, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hK), hcmod]
    simp [hnext, hreturn]

end Ring

end Casper.Dsp48eBramVacc
