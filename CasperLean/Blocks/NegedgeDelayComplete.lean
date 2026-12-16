import CasperLean.Blocks.NegedgeDelayValues

namespace Casper.Blocks.NegedgeDelay
open Casper.HW

/-- Principal behavioral contract: the actual public executable returns high
exactly on the startup interval or an input sample's inclusive extension window.
All input histories and all clocks are quantified, with no output assumption. -/
theorem legal_contract (L : ℕ) (hL : 3≤L) (x : ℕ → Bool) (t : ℕ) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) t=some (bit true) ↔
      Window L x t := by
  rw [boolean_contract,integer_limit L (by omega)]
  simp only [Option.some.injEq,bit_injective]
  exact level_window L (width L) x t hL (width_fits L)

theorem legal_run_contract (L : ℕ) (hL : 3≤L) (x : ℕ → Bool) (T t : ℕ) (ht : t≤T) :
    (((run (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) T)[0]?.bind (·[t]?)).getD none)
      =some (bit true) ↔ Window L x t := by
  rw [boolean_run_contract (width L) ((L:ℤ)-2) x T t ht,
    integer_limit L (by omega)]
  simp only [Option.some.injEq,bit_injective]
  exact level_window L (width L) x t hL (width_fits L)

/-- Exact state as the age of the latest genuine input falling edge, capped at
L-1. The finite word never wraps in a legal integer-mask configuration. -/
theorem legal_state (L : ℕ) (hL : 3≤L) (x : ℕ → Bool) (t f : ℕ) (hf : 2*t+4≤f) :
    (drawing (width L) ((L:ℤ)-2)).eval (fun _ u => some (bit (x u))) f t .counter 1 =
      some ⟨{w:=width L},min (age (falling x) t) (L-1)⟩ := by
  simp only [state_contract (width L) ((L:ℤ)-2) (fun _ u => some (bit (x u))) t f hf,
    boolean_count,integer_limit L (by omega),
    count_nonwrapping (width L) (L-2) (falling x) t (by have := width_fits L; omega),
    Option.map_some,show L-2+1=L-1 by omega]

/-- Exact state for the other resolved class: the saturated threshold permits
every increment and the counter wraps modulo its width. -/
theorem wrapping_state (w : ℕ) (raw : ℤ) (hraw : limit w raw=2^w-1)
    (x : ℕ → Bool) (t f : ℕ) (hf : 2*t+4≤f) :
    (drawing w raw).eval (fun _ u => some (bit (x u))) f t .counter 1 =
      some ⟨{w:=w},age (falling x) t % 2^w⟩ := by
  simp only [state_contract w raw (fun _ u => some (bit (x u))) t f hf,
    boolean_count,hraw,count_wrapping,Option.map_some]

theorem resolved_partition (w : ℕ) (raw : ℤ) :
    limit w raw+1<2^w ∨ limit w raw=2^w-1 := by
  have := limit_lt w raw
  omega

theorem wrapping_output (w : ℕ) (raw : ℤ) (hraw : limit w raw=2^w-1)
    (x : ℕ → Bool) (t : ℕ) :
    execute w raw (fun u => some (bit (x u))) t=some (bit true) := by
  rw [boolean_contract,hraw,level_saturated]

/-- The zero-width drawing is retained honestly as an always-high Boolean
model extension, rather than falsely called an empty configuration. -/
theorem zero_width (raw : ℤ) (x : ℕ → Bool) (t : ℕ) :
    execute 0 raw (fun u => some (bit (x u))) t=some (bit true) := by
  rw [boolean_contract,level_zero_width]

theorem startup (L : ℕ) (hL : 3≤L) (t : ℕ) :
    execute (width L) ((L:ℤ)-2) (fun _ => some (bit false)) t=some (bit true) ↔ t<L-1 := by
  rw [legal_contract L hL]
  simp [Window]

/-- A present high input immediately produces a high output, in every resolved
drawing. There is no enable, stall, reset or ready input to assume. -/
theorem immediate_delivery (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (i : ℕ) (hi : x i=true) :
    execute w raw (fun u => some (bit (x u))) i=some (bit true) := by
  rw [boolean_contract,level_high w (limit w raw) x i hi]

/-- Each input high delivers its entire L-clock extension, even when other
events occur simultaneously with an active extension. -/
theorem delivery (L : ℕ) (hL : 3≤L) (x : ℕ → Bool) (i t : ℕ)
    (hi : x i=true) (hit : i≤t) (hend : t≤i+L) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) t=some (bit true) :=
  (legal_contract L hL x t).mpr (Or.inr ⟨i,hit,hi,hend⟩)

theorem falling_delivery (L : ℕ) (hL : 3≤L) (x : ℕ → Bool) (r k : ℕ)
    (he : falling x r=true) (hk : k<L) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (x u))) (r+k)=some (bit true) := by
  obtain ⟨hr,_,hp⟩ := falling_identity x r he
  exact delivery L hL x (r-1) (r+k) hp (by omega) (by omega)

/-- Counter reset wins even when its feedback enable was low. The hypothesis
is solely the real input edge, never a desired state/output contract. -/
theorem falling_reset (w : ℕ) (raw : ℤ) (x : ℕ → Bool) (r : ℕ)
    (he : falling x r=true) :
    wordCount w raw (fun u => some (bit (x u))) (r+1)=some 0 := by
  rw [boolean_count]
  simp [count,he]

theorem held_high (w : ℕ) (raw : ℤ) (t : ℕ) :
    execute w raw (fun _ => some (bit true)) t=some (bit true) := by
  rw [boolean_contract,level_held_high]

/-- A parameterized useful-operation witness with an exact, bounded end.
For i≥L the startup interval is disjoint from the pulse, exposing off-by-one errors. -/
theorem single_high (L : ℕ) (hL : 3≤L) (i t : ℕ) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (decide (u=i)))) t=some (bit true) ↔
      t<L-1 ∨ (i≤t ∧ t≤i+L) := by
  rw [boolean_contract,integer_limit L (by omega)]
  simp only [Option.some.injEq,bit_injective]
  exact level_single L (width L) i t hL (width_fits L)

theorem productive_witness (L : ℕ) (hL : 3≤L) :
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (decide (u=L)))) (2*L)=some (bit true) ∧
    execute (width L) ((L:ℤ)-2) (fun u => some (bit (decide (u=L)))) (2*L+1)=some (bit false) := by
  constructor
  · exact (single_high L hL L (2*L)).mpr (Or.inr ⟨by omega,by omega⟩)
  · have hh : ¬execute (width L) ((L:ℤ)-2)
        (fun u => some (bit (decide (u=L)))) (2*L+1)=some (bit true) := by
      rw [single_high L hL]
      omega
    rw [boolean_contract] at hh ⊢
    cases hlv : level (width L) (limit (width L) ((L:ℤ)-2)) (fun u => decide (u=L)) (2*L+1)
    · rfl
    · rw [hlv] at hh; exact False.elim (hh rfl)

/-- Unbounded input-side service yields unbounded actual output production. -/
theorem unbounded_delivery (w : ℕ) (raw : ℤ) (x : ℕ → Bool)
    (service : ∀ bound, ∃ i, bound≤i ∧ x i=true) :
    ∀ bound, ∃ t, bound≤t ∧ execute w raw (fun u => some (bit (x u))) t=some (bit true) := by
  intro bound
  obtain ⟨i,hi,hx⟩ := service bound
  exact ⟨i,hi,immediate_delivery w raw x i hx⟩

/-- A nonconstant, indefinitely productive legal environment. -/
theorem service_satisfiable :
    ∀ bound, ∃ i, bound≤i ∧ (decide (i%2=0) : Bool)=true := by
  intro bound
  refine ⟨2*bound,by omega,?_⟩
  simp

end Casper.Blocks.NegedgeDelay
