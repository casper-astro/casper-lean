import Std

/-!
# Arithmetic and event identity for the square transposer

These theorems describe the index algebra independently of a circuit evaluator.
They apply to any positive lane count.  A source-sized configuration instantiates
`N` with `2 ^ n`.  No statement in this module assumes a payload equality or an
implementation/specification equivalence.
-/

namespace Casper.Blocks.SquareTransposer

/-- Negation modulo the lane count, including the zero residue. -/
def negResidue (N k : Nat) : Nat := (N - k % N) % N

/-- The source lane after a barrel selection by the down-counter phase. -/
def lineageLane (N o k : Nat) : Nat :=
  negResidue N (o + negResidue N k)

/-- Barrel event which supplies output lane `o` at output-service event `j`. -/
def barrelEvent (N o j : Nat) : Nat := j - (N - 1 - o)

/-- Payload event supplying the selected front delay. -/
def lineageEvent (N o j : Nat) : Nat :=
  barrelEvent N o j - lineageLane N o (barrelEvent N o j)

theorem negResidue_lt {N k : Nat} (hN : 0 < N) : negResidue N k < N :=
  Nat.mod_lt _ hN

theorem negResidue_zero (N : Nat) : negResidue N 0 = 0 := by
  simp [negResidue]

theorem negResidue_mod (N k : Nat) : negResidue N (k % N) = negResidue N k := by
  simp [negResidue]

theorem negResidue_of_pos_lt {N k : Nat} (hk : 0 < k) (hkN : k < N) :
    negResidue N k = N - k := by
  rw [negResidue, Nat.mod_eq_of_lt hkN, Nat.mod_eq_of_lt (by omega)]

theorem negResidue_involution {N k : Nat} (hN : 0 < N) :
    negResidue N (negResidue N k) = k % N := by
  have hlt := Nat.mod_lt k hN
  by_cases hz : k % N = 0
  · simp [negResidue, hz]
  · have hp : 0 < k % N := by omega
    have hnp : 0 < N - k % N := by omega
    have hnl : N - k % N < N := by omega
    rw [← negResidue_mod N k, negResidue_of_pos_lt hp hlt]
    rw [negResidue_of_pos_lt hnp hnl]
    omega

theorem negResidue_injective {N a b : Nat} (hN : 0 < N)
    (ha : a < N) (hb : b < N) (heq : negResidue N a = negResidue N b) : a = b := by
  have h := congrArg (negResidue N) heq
  rw [negResidue_involution hN, negResidue_involution hN,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

theorem add_negResidue_mod {N : Nat} (hN : 0 < N) (k : Nat) :
    (k + negResidue N k) % N = 0 := by
  have hk : k % N ≤ N := Nat.le_of_lt (Nat.mod_lt k hN)
  simp only [negResidue, Nat.add_mod_mod]
  rw [← Nat.mod_add_mod, Nat.add_sub_of_le hk, Nat.mod_self]

theorem negResidue_eq_of_sum_mod_zero {N a b : Nat}
    (_hN : 0 < N) (ha : a < N) (hb : b < N) (hz : (a + b) % N = 0) :
    negResidue N a = b := by
  by_cases hs : a + b < N
  · rw [Nat.mod_eq_of_lt hs] at hz
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0, negResidue_zero]
  · have hs' : N ≤ a + b := by omega
    have hl : a + b - N < N := by omega
    rw [Nat.mod_eq_sub_mod hs', Nat.mod_eq_of_lt hl] at hz
    have hab : a + b = N := by omega
    have hap : 0 < a := by omega
    rw [negResidue_of_pos_lt hap ha]
    omega

theorem lineageLane_add {N o r : Nat} (hN : 0 < N) (_ho : o < N) (hr : r < N) :
    lineageLane N o (r + o) = r := by
  have hz : (((o + negResidue N (r + o)) % N) + r) % N = 0 := by
    rw [Nat.mod_add_mod]
    have he : o + negResidue N (r + o) + r = r + o + negResidue N (r + o) := by omega
    rw [he]
    exact add_negResidue_mod hN (r + o)
  have hl : (o + negResidue N (r + o)) % N < N := Nat.mod_lt _ hN
  have ht := negResidue_eq_of_sum_mod_zero hN hl hr hz
  simpa [lineageLane, negResidue_mod] using ht

theorem negResidue_periodic (N k f : Nat) :
    negResidue N (f * N + k) = negResidue N k := by
  simp [negResidue]

/-- One enabled down-counter transition, with wrap at zero. -/
def decrementResidue (N c : Nat) : Nat := if c = 0 then N - 1 else c - 1

theorem negResidue_succ {N : Nat} (hN : 0 < N) (k : Nat) :
    negResidue N (k + 1) = decrementResidue N (negResidue N k) := by
  have hk : k % N < N := Nat.mod_lt k hN
  have hs : (k + 1) % N = (k % N + 1) % N := (Nat.mod_add_mod k N 1).symm
  by_cases hz : k % N = 0
  · have hnz : negResidue N k = 0 := by simp [negResidue, hz]
    rw [hnz]
    simp only [decrementResidue, ↓reduceIte]
    by_cases hN1 : N = 1
    · subst N
      simp only [negResidue, Nat.mod_one]
    · have h1 : 1 < N := by omega
      simp only [negResidue, hs, hz, Nat.zero_add, Nat.mod_eq_of_lt h1]
      rw [Nat.mod_eq_of_lt (by omega)]
  · have hp : 0 < k % N := by omega
    have hv : negResidue N k = N - k % N := by
      rw [← negResidue_mod N k, negResidue_of_pos_lt hp hk]
    rw [hv]
    have hnp : N - k % N ≠ 0 := by omega
    simp only [decrementResidue, hnp, ↓reduceIte]
    by_cases hlast : k % N + 1 = N
    · simp only [negResidue, hs, hlast, Nat.mod_self, Nat.sub_zero]
      omega
    · have hsl : k % N + 1 < N := by omega
      simp only [negResidue, hs, Nat.mod_eq_of_lt hsl]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem decrementResidue_eq_mod {N c : Nat} (hN : 0 < N) (hc : c < N) :
    decrementResidue N c = (c + N - 1) % N := by
  by_cases hz : c = 0
  · simp only [decrementResidue, hz, ↓reduceIte, Nat.zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have hl : c + N - 1 - N < N := by omega
    have hg : N ≤ c + N - 1 := by omega
    simp only [decrementResidue, hz, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt hl]
    omega

theorem negResidue_succ_mod {N : Nat} (hN : 0 < N) (k : Nat) :
    (negResidue N k + N - 1) % N = negResidue N (k + 1) := by
  rw [negResidue_succ hN, decrementResidue_eq_mod hN (negResidue_lt hN)]

theorem lineageLane_frame {N o r : Nat} (hN : 0 < N)
    (ho : o < N) (hr : r < N) (f : Nat) :
    lineageLane N o (f * N + r + o) = r := by
  have hp : negResidue N (f * N + r + o) = negResidue N (r + o) := by
    rw [Nat.add_assoc, negResidue_periodic]
  unfold lineageLane
  rw [hp]
  exact lineageLane_add hN ho hr

theorem barrelEvent_frame {N o r : Nat} (hN : 0 < N)
    (ho : o < N) (f : Nat) :
    barrelEvent N o (N - 1 + f * N + r) = f * N + r + o := by
  unfold barrelEvent
  omega

theorem lineageEvent_frame {N o r : Nat} (hN : 0 < N)
    (ho : o < N) (hr : r < N) (f : Nat) :
    lineageEvent N o (N - 1 + f * N + r) = f * N + o := by
  unfold lineageEvent
  rw [barrelEvent_frame hN ho f, lineageLane_frame hN ho hr f]
  omega

/-- A full-origin statement: both event identity and lane identity, before any
    payloads are read.  This cannot be made true merely by equal payloads. -/
theorem lineage_frame {N o r : Nat} (hN : 0 < N)
    (ho : o < N) (hr : r < N) (f : Nat) :
    (lineageEvent N o (N - 1 + f * N + r),
      lineageLane N o (barrelEvent N o (N - 1 + f * N + r))) =
      (f * N + o, r) := by
  rw [lineageEvent_frame hN ho hr f, barrelEvent_frame hN ho f,
    lineageLane_frame hN ho hr f]

/-- Within a frame, output row/lane becomes input lane/row. -/
def transposeCoordinates {N : Nat} (p : Fin N × Fin N) : Fin N × Fin N :=
  (p.2, p.1)

theorem transposeCoordinates_involution {N : Nat} (p : Fin N × Fin N) :
    transposeCoordinates (transposeCoordinates p) = p := by
  cases p
  rfl

theorem transposeCoordinates_injective {N : Nat} (p q : Fin N × Fin N)
    (heq : transposeCoordinates p = transposeCoordinates q) : p = q := by
  have h := congrArg transposeCoordinates heq
  simpa only [transposeCoordinates_involution] using h

theorem transposeCoordinates_surjective {N : Nat} (q : Fin N × Fin N) :
    ∃ p, transposeCoordinates p = q :=
  ⟨transposeCoordinates q, transposeCoordinates_involution q⟩

/-- Every input cell has exactly one output coordinate in the same frame. -/
theorem transposeCoordinates_unique {N : Nat} (q : Fin N × Fin N) :
    ∃ p, transposeCoordinates p = q ∧
      ∀ p', transposeCoordinates p' = q → p' = p := by
  refine ⟨transposeCoordinates q, transposeCoordinates_involution q, ?_⟩
  intro p' hp'
  exact transposeCoordinates_injective p' (transposeCoordinates q)
    (hp'.trans (transposeCoordinates_involution q).symm)

/-- Data, widths, signedness, binary points and event tags can all be carried
    inside `α`; the matrix contract copies that payload without arithmetic. -/
theorem frame_payload {α : Type u} {N o r : Nat} (hN : 0 < N)
    (ho : o < N) (hr : r < N) (f : Nat) (input : Nat → Nat → α) :
    input (lineageEvent N o (N - 1 + f * N + r))
      (lineageLane N o (barrelEvent N o (N - 1 + f * N + r))) =
      input (f * N + o) r := by
  rw [lineageEvent_frame hN ho hr f, barrelEvent_frame hN ho f,
    lineageLane_frame hN ho hr f]

/-- Different frame/lane/event coordinates cannot be concealed by equal data. -/
theorem frame_origins_injective {N o₁ o₂ r₁ r₂ f₁ f₂ : Nat}
    (hN : 0 < N) (ho₁ : o₁ < N) (ho₂ : o₂ < N)
    (hr₁ : r₁ < N) (hr₂ : r₂ < N)
    (heq :
      (lineageEvent N o₁ (N - 1 + f₁ * N + r₁),
        lineageLane N o₁ (barrelEvent N o₁ (N - 1 + f₁ * N + r₁))) =
      (lineageEvent N o₂ (N - 1 + f₂ * N + r₂),
        lineageLane N o₂ (barrelEvent N o₂ (N - 1 + f₂ * N + r₂)))) :
    f₁ = f₂ ∧ o₁ = o₂ ∧ r₁ = r₂ := by
  rw [lineage_frame hN ho₁ hr₁ f₁, lineage_frame hN ho₂ hr₂ f₂] at heq
  have htime := congrArg Prod.fst heq
  have hrow := congrArg Prod.snd heq
  have hmod := congrArg (fun x => x % N) htime
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ho₁,
    Nat.mod_eq_of_lt ho₂] at hmod
  have hmul : f₁ * N = f₂ * N := by omega
  have hf : f₁ = f₂ := Nat.eq_of_mul_eq_mul_right hN hmul
  exact ⟨hf, hmod, hrow⟩

end Casper.Blocks.SquareTransposer
