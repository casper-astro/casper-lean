import CasperLean.Blocks.NegedgeDelayComplete

namespace Casper.Blocks.NegedgeDelay
open Casper.HW

/-- Every nonwrapping resolved drawing has an input-only interval contract,
including thresholds one below the maximum, negative raw constants, and the
two positive dialog-marked mask lengths. No recurrence appears on the right. -/
theorem resolved_nonwrapping_contract (w : ℕ) (raw : ℤ)
    (hK : limit w raw+1 < 2^w) (x : ℕ → Bool) (t : ℕ) :
    execute w raw (fun u => some (bit (x u))) t = some (bit true) ↔
      Window (limit w raw+2) x t := by
  rw [boolean_contract]
  simp only [Option.some.injEq,bit_injective]
  rw [level_eventWindow w (limit w raw) x t hK]
  have hsub : limit w raw+2-1=limit w raw+1 := by omega
  simpa only [hsub] using mixed_window_iff (limit w raw+2) x t (by omega)

/-- Unconditional history contract for every represented width and signed raw
constant. The full-capacity threshold is the always-high class; every other
configuration has exactly its startup/input interval union. -/
theorem resolved_history_contract (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (t : ℕ) :
    execute w raw (fun u => some (bit (x u))) t = some (bit true) ↔
      limit w raw=2^w-1 ∨ Window (limit w raw+2) x t := by
  rcases resolved_partition w raw with hn | hw
  · rw [resolved_nonwrapping_contract w raw hn x t]
    have hm := Nat.two_pow_pos w
    have hne : limit w raw≠2^w-1 := by omega
    simp [hne]
  · simp [wrapping_output w raw hw x t,hw]

/-- A positive-width threshold-zero drawing has a two-clock extension and one
startup-high clock. This includes both dialog-marked integer lengths 1 and 2. -/
theorem level_threshold_zero (w : ℕ) (hw : 0 < w) (x : ℕ → Bool) (t : ℕ) :
    level w 0 x t = true ↔ Window 2 x t := by
  have hm : 0+1 < 2^w := by
    cases w with
    | zero => omega
    | succ w =>
      simp only [pow_succ]
      have := Nat.two_pow_pos w
      omega
  rw [level_eventWindow w 0 x t hm]
  simpa using mixed_window_iff 2 x t (by decide)

theorem zero_threshold_contract (w : ℕ) (raw : ℤ) (hw : 0 < w)
    (hK : limit w raw = 0) (x : ℕ → Bool) (t : ℕ) :
    execute w raw (fun u => some (bit (x u))) t = some (bit true) ↔ Window 2 x t := by
  rw [boolean_contract,hK]
  simp only [Option.some.injEq,bit_injective]
  exact level_threshold_zero w hw x t

/-- The source dialog does not erase the width-zero drawing. Its represented
Boolean output is high at every clock for every Boolean input history. -/
theorem zero_configuration_contract (x : ℕ → Bool) (t : ℕ) :
    execute (width 0) ((0:ℤ)-2) (fun u => some (bit (x u))) t = some (bit true) := by
  rw [show width 0 = 0 from rfl, show (0 : ℤ) - 2 = -2 by norm_num]
  exact zero_width (-2) x t

/-- Raw length one is retained with its source dialog: constant -1 saturates
to zero, so its actual extension is two clocks rather than one. -/
theorem one_configuration_contract (x : ℕ → Bool) (t : ℕ) :
    execute (width 1) ((1:ℤ)-2) (fun u => some (bit (x u))) t = some (bit true) ↔
      Window 2 x t :=
  zero_threshold_contract (width 1) ((1:ℤ)-2) (by decide) (by decide) x t

/-- Raw length two also has the dialog, and the same Boolean output contract
as length one despite its different counter width. -/
theorem two_configuration_contract (x : ℕ → Bool) (t : ℕ) :
    execute (width 2) ((2:ℤ)-2) (fun u => some (bit (x u))) t = some (bit true) ↔
      Window 2 x t :=
  zero_threshold_contract (width 2) ((2:ℤ)-2) (by decide) (by decide) x t

theorem short_configuration_contract (L : ℕ) (hL : L=1 ∨ L=2)
    (x : ℕ → Bool) (t : ℕ) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) t = some (bit true) ↔
      Window 2 x t := by
  rcases hL with rfl | rfl
  · exact one_configuration_contract x t
  · exact two_configuration_contract x t

/-- On the present canonical Boolean domain, output failure and absence cannot
hide a timing boundary: not-high means the actual output is present-low. -/
theorem boolean_low_iff (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (t : ℕ) :
    execute w raw (fun u => some (bit (x u))) t = some (bit false) ↔
      execute w raw (fun u => some (bit (x u))) t ≠ some (bit true) := by
  simp only [boolean_contract,Option.some.injEq,bit_injective]
  cases level w (limit w raw) x t <;> decide

theorem short_single_high (L : ℕ) (hL : L=1 ∨ L=2) (i t : ℕ) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (decide (u=i)))) t = some (bit true) ↔
      t=0 ∨ (i≤t ∧ t≤i+2) := by
  rw [short_configuration_contract L hL]
  unfold Window
  constructor
  · rintro (hs | ⟨j,hjt,hj,hend⟩)
    · exact Or.inl (by omega)
    · have hji : j=i := by simpa using hj
      subst j
      exact Or.inr ⟨hjt,hend⟩
  · rintro (hs | ⟨hit,hend⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨i,hit,by simp,hend⟩

/-- All-low histories in both short positive configurations are high exactly
at clock zero; the next and every later clock has a present-low output. -/
theorem short_startup (L : ℕ) (hL : L=1 ∨ L=2) (t : ℕ) :
    execute (width L) ((L:ℤ)-2) (fun _ => some (bit false)) t = some (bit true) ↔ t=0 := by
  rw [short_configuration_contract L hL]
  simp [Window,Nat.lt_one_iff]

theorem short_after_startup (L : ℕ) (hL : L=1 ∨ L=2) (t : ℕ) (ht : 0<t) :
    execute (width L) ((L:ℤ)-2) (fun _ => some (bit false)) t = some (bit false) := by
  rw [boolean_low_iff]
  intro h
  rw [short_startup L hL] at h
  omega

/-- Both short configurations have a parameterized productive pulse with an
exact end after startup, rather than merely an empty or always-high witness. -/
theorem short_productive_witness (L : ℕ) (hL : L=1 ∨ L=2) (i : ℕ) (hi : 1≤i) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (decide (u=i)))) (i+2) = some (bit true) ∧
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (decide (u=i)))) (i+3) = some (bit false) := by
  constructor
  · exact (short_single_high L hL i (i+2)).mpr (Or.inr ⟨by omega,le_rfl⟩)
  · rw [boolean_low_iff]
    intro h
    rw [short_single_high L hL] at h
    omega

/-- Each real falling edge supplies both low-input clocks of the short
configuration's extension, without any restriction on later input events. -/
theorem short_falling_delivery (L : ℕ) (hL : L=1 ∨ L=2) (x : ℕ → Bool) (r k : ℕ)
    (he : falling x r=true) (hk : k<2) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) (r+k) = some (bit true) := by
  obtain ⟨hr,_,hp⟩ := falling_identity x r he
  apply (short_configuration_contract L hL x (r+k)).mpr
  exact Or.inr ⟨r-1,by omega,hp,by omega⟩

/-- The two dialog-marked positive lengths both stay high on the falling
clock and the next clock, then fall when no new high arrives through r+2. -/
theorem short_falling_interval (L : ℕ) (hL : L=1 ∨ L=2) (x : ℕ → Bool) (r : ℕ)
    (he : falling x r=true)
    (quiet : ∀ i, r≤i → i≤r+2 → x i=false) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) r = some (bit true) ∧
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) (r+1) = some (bit true) ∧
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) (r+2) = some (bit false) := by
  refine ⟨?_,short_falling_delivery L hL x r 1 he (by decide),?_⟩
  · simpa using short_falling_delivery L hL x r 0 he (by decide)
  · rw [boolean_low_iff]
    intro h
    rw [short_configuration_contract L hL] at h
    rcases h with hs | ⟨i,hit,hi,hend⟩
    · omega
    · have hf := quiet i (by omega) hit
      simp [hi] at hf

/-- Exact last startup-high and first startup-low clocks for every ordinary
integer length. No input pulse is required to obtain the startup high. -/
theorem startup_boundary (L : ℕ) (hL : 3≤L) :
    execute (width L) ((L:ℤ)-2) (fun _ => some (bit false)) (L-2) = some (bit true) ∧
    execute (width L) ((L:ℤ)-2) (fun _ => some (bit false)) (L-1) = some (bit false) := by
  constructor
  · exact (startup L hL (L-2)).mpr (by omega)
  · rw [boolean_low_iff]
    intro h
    rw [startup L hL] at h
    omega

/-- Counterexample to an input-only extension contract that omits startup.
It uses a legal configuration and a present, all-low input stream. -/
theorem startup_obstruction (L : ℕ) (hL : 3≤L) :
    execute (width L) ((L:ℤ)-2) (fun _ => some (bit false)) 0 = some (bit true) ∧
      ¬∃ i : ℕ, i≤0 ∧ (false : Bool)=true ∧ 0≤i+L := by
  constructor
  · exact (startup L hL 0).mpr (by omega)
  · simp

/-- Same old state and disabled feedback enable: an actual reset clears the
counter, while no reset holds it. The guard exactly states comparator expiry. -/
theorem reset_over_disabled (w K c : ℕ) (hc : K<c) :
    (counter w).stepState (some ⟨{w:=w},c⟩)
      [some (bit true),some (bit (decide (c≤K)))] = some ⟨{w:=w},0⟩ ∧
    (counter w).stepState (some ⟨{w:=w},c⟩)
      [some (bit false),some (bit (decide (c≤K)))] = some ⟨{w:=w},c⟩ := by
  have hn : ¬ c≤K := by omega
  simp [counter,Prim.stepState,bit,edgeBit,hn]

/-- A real late pulse distinguishes reset priority after comparator expiry:
the counter is held at two on the falling-edge clock five, then resets to zero
at six; the final extension clock seven is high and clock eight is low. -/
theorem expired_retrigger_witness :
    wordCount 2 1 (fun u => some (bit (decide (u=4)))) 5 = some 2 ∧
    wordCount 2 1 (fun u => some (bit (decide (u=4)))) 6 = some 0 ∧
    execute 2 1 (fun u => some (bit (decide (u=4)))) 7 = some (bit true) ∧
    execute 2 1 (fun u => some (bit (decide (u=4)))) 8 = some (bit false) := by
  simp only [boolean_count,boolean_contract]
  decide

/-- The actual flattened child is quiet at a rise and high at the following
fall. This exposes accidental use of its stored Rising/NOR library default. -/
theorem child_falling_witness (w : ℕ) (raw : ℤ) :
    (drawing w raw).eval (fun _ u => some (bit (decide (u=4)))) 3 4 .edge 1 = some (bit false) ∧
    (drawing w raw).eval (fun _ u => some (bit (decide (u=4)))) 3 5 .edge 1 = some (bit true) := by
  constructor
  · rw [child_contract w raw _ 0 4,edge_boolean]
    decide
  · rw [child_contract w raw _ 0 5,edge_boolean]
    decide

end Casper.Blocks.NegedgeDelay
