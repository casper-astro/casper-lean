/-
An exhaustive structural partition for the numeric-resolved source generator.

The resolved natural-number fanouts are inspected, and every possible result
is covered, without any assumptions about an external numeric resolver.  In particular, a positive replication count does not silently stand
in for the original generator's internal tree-validity obligation.
-/
import CasperLean.Blocks.BusReplicateResolved.Structure

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- All and only the resolved fanout conditions used before the final stage.
The last stage is forced to `replication`, so latency one needs neither machine
fanout and latency two only needs the first one. -/
def P.ResolvedFanoutsValid (p : P) : Prop :=
  0 < p.replication ∧ 0 < p.latency ∧
    (p.latency ≤ 1 ∨ 0 < p.firstFanout) ∧
    (p.latency ≤ 2 ∨ 0 < p.laterFanout)

instance (p : P) : Decidable p.ResolvedFanoutsValid :=
  inferInstanceAs (Decidable (0 < p.replication ∧ 0 < p.latency ∧
    (p.latency ≤ 1 ∨ 0 < p.firstFanout) ∧
    (p.latency ≤ 2 ∨ 0 < p.laterFanout)))

/-- No generated delay layer exceeds the requested replication count,
including machine-resolution failures with empty intermediate layers. -/
theorem busReplicate_treeCount_le (p : P) (s : ℕ) :
    busReplicateTreeCount p (s + 1) ≤ p.replication := by
  simp only [busReplicateTreeCount, busReplicateTreeReq]
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

/-- The legacy tree-validity premise reduces exactly to a finite parameter
partition, including latency one and two.  This is an equivalence, not an
assumption about an opaque floating-point library. -/
theorem busReplicate_treeValid_iff_resolvedFanouts (p : P) :
    p.TreeValid ↔ p.ResolvedFanoutsValid := by
  constructor
  · rintro ⟨hR, hL, hstage⟩
    refine ⟨hR, hL, ?_, ?_⟩
    · by_cases hL1 : p.latency ≤ 1
      · exact Or.inl hL1
      · right
        have hfirst := hstage 0 hL
        have hnotlast : (0 : ℕ) ≠ p.latency - 1 := by omega
        simp only [busReplicateTreeCount, busReplicateTreeReq, hnotlast, ↓reduceIte,
          busReplicateTreeFanout, Nat.one_mul] at hfirst
        exact lt_of_lt_of_le hfirst (Nat.min_le_left _ _)
    · by_cases hL2 : p.latency ≤ 2
      · exact Or.inl hL2
      · right
        have hsecond := hstage 1 (by omega)
        have hnotlast : (1 : ℕ) ≠ p.latency - 1 := by omega
        simp only [busReplicateTreeCount, busReplicateTreeReq, hnotlast, ↓reduceIte,
          busReplicateTreeFanout] at hsecond
        by_cases h : 0 < p.laterFanout
        · exact h
        · have hz : p.laterFanout = 0 := Nat.eq_zero_of_not_pos h
          simp [hz] at hsecond
  · rintro ⟨hR, hL, hF, hC⟩
    refine ⟨hR, hL, ?_⟩
    intro s hs
    induction s with
    | zero =>
      by_cases hlast : (0 : ℕ) = p.latency - 1
      · simpa [busReplicateTreeCount, busReplicateTreeReq, hlast] using hR
      · have hf : 0 < p.firstFanout := by
          rcases hF with hsmall | hf
          · omega
          · exact hf
        simpa [busReplicateTreeCount, busReplicateTreeReq, hlast,
          busReplicateTreeFanout] using (lt_min hf hR)
    | succ s ih =>
      by_cases hlast : s + 1 = p.latency - 1
      · simpa [busReplicateTreeCount, busReplicateTreeReq, hlast] using hR
      · have hc : 0 < p.laterFanout := by
          rcases hC with hsmall | hc
          · omega
          · exact hc
        have hprev : 0 < busReplicateTreeCount p (s + 1) := ih (by omega)
        simpa only [busReplicateTreeCount, busReplicateTreeReq, hlast, ↓reduceIte,
          busReplicateTreeFanout, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ite_false] using (lt_min (Nat.mul_pos hprev hc) hR)

/-- An empty stage stays empty until the source's final-stage override. -/
theorem busReplicate_treeCount_zero_until_final (p : P)
    (a b : ℕ) (ha : busReplicateTreeCount p a = 0)
    (hab : a ≤ b) (hb : b < p.latency) :
    busReplicateTreeCount p b = 0 := by
  induction b with
  | zero =>
    have haz : a = 0 := by omega
    simpa [haz] using ha
  | succ b ih =>
    by_cases hab' : a ≤ b
    · have hz := ih hab' (by omega)
      have hnotlast : b ≠ p.latency - 1 := by omega
      simp [busReplicateTreeCount, busReplicateTreeReq, hnotlast, hz]
    · have heq : a = b + 1 := by omega
      simpa [heq] using ha

/-- For positive latency and replication, the penultimate layer is nonempty
exactly when every generated layer is nonempty.  This also includes latency
one, whose predecessor is the public input. -/
theorem busReplicate_treeValid_iff_last_parent (p : P)
    (hR : 0 < p.replication) (hL : 0 < p.latency) :
    p.TreeValid ↔ 0 < busReplicateTreeCount p (p.latency - 1) := by
  constructor
  · intro hv
    by_cases hL1 : p.latency = 1
    · simp [hL1, busReplicateTreeCount]
    · have hs : p.latency - 2 < p.latency := by omega
      have heq : p.latency - 2 + 1 = p.latency - 1 := by omega
      simpa [heq] using hv.2.2 (p.latency - 2) hs
  · intro hparent
    refine ⟨hR, hL, ?_⟩
    intro s hs
    by_cases hlast : s + 1 = p.latency
    · rw [hlast, busReplicateTree_final_count p hL]
      exact hR
    · by_cases h : 0 < busReplicateTreeCount p (s + 1)
      · exact h
      · have hz : busReplicateTreeCount p (s + 1) = 0 := Nat.eq_zero_of_not_pos h
        have hzlast := busReplicate_treeCount_zero_until_final p (s + 1)
          (p.latency - 1) hz (by omega) (by omega)
        omega

/-- Every failing resolved-fanout case has a missing parent at the final
forced-replication stage.  This is a model obstruction, not a MATLAB error. -/
theorem busReplicate_invalid_tree_last_parent (p : P)
    (hR : 0 < p.replication) (hL : 0 < p.latency) (hv : ¬p.TreeValid) :
    2 ≤ p.latency ∧ busReplicateTreeCount p (p.latency - 1) = 0 := by
  have hz : busReplicateTreeCount p (p.latency - 1) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact hv ((busReplicate_treeValid_iff_last_parent p hR hL).mpr hp)
  refine ⟨?_, hz⟩
  by_cases h : 2 ≤ p.latency
  · exact h
  · have heq : p.latency = 1 := by omega
    simp [heq, busReplicateTreeCount] at hz

/-- In every invalid positive configuration there is no actual primitive at
any final-stage parent identifier, despite the final-stage incoming wire. -/
theorem busReplicate_invalid_tree_parent_absent (p : P)
    (hR : 0 < p.replication) (hL : 0 < p.latency) (hv : ¬p.TreeValid)
    (i : ℕ) (q : Prim) :
    (BR.din (p.latency - 2) i, q) ∉ (busReplicateTreeDrawing p).blocks := by
  obtain ⟨hL2, hz⟩ := busReplicate_invalid_tree_last_parent p hR hL hv
  intro hm
  rcases (brt_mem_blocks p _).mp hm with h | ⟨_, h⟩ | ⟨s, hs, j, hj, h⟩ |
    ⟨_, h⟩ | h | h | ⟨_, h⟩
  · cases h
  · cases h
  · have hsj : p.latency - 2 = s := (BR.din.inj (congrArg Prod.fst h)).1
    have heq : s + 1 = p.latency - 1 := by omega
    rw [heq, hz] at hj
    omega
  · cases h
  · cases h
  · cases h
  · cases h

private theorem brt_clean_blocks_subset (nl : Netlist BR) (v : BR × Prim) :
    v ∈ nl.clean.blocks → v ∈ nl.blocks := by
  let step : Netlist BR → BR × Prim → Netlist BR := fun m (b, p) =>
    let undriven := (List.range p.arity).any fun j => (m.driver b (j + 1)).isNone
    let connected := m.wires.any fun w => w.src = b ∨ w.dst = b
    if p.arity + p.outPorts = 0 then m
    else if undriven ∨ ¬connected then m.remove b else m
  have hstep (m : Netlist BR) (bp : BR × Prim) (v : BR × Prim) :
      v ∈ (step m bp).blocks → v ∈ m.blocks := by
    rcases bp with ⟨b, p⟩
    dsimp [step]
    split
    · exact id
    · split
      · intro hm
        exact (List.mem_filter.mp hm).1
      · exact id
  have hfold (todo : List (BR × Prim)) : ∀ (m : Netlist BR) (v : BR × Prim),
      v ∈ (todo.foldl step m).blocks → v ∈ m.blocks := by
    induction todo with
    | nil => intro m v; exact id
    | cons bp todo ih =>
      intro m v hm
      exact hstep m bp v (ih (step m bp) v hm)
  exact hfold nl.blocks nl v

/-- Cleanup cannot repair a missing parent by creating a primitive. Thus the
obstruction also holds in every actual raw-generator result, not only in the
pre-clean drawing. -/
theorem busReplicate_invalid_generated_parent_absent (p : P)
    (hR : 0 < p.replication) (hL : 0 < p.latency) (hv : ¬p.TreeValid)
    (nl : Netlist BR) (hgen : generate p = .ok nl) (i : ℕ) (q : Prim) :
    (BR.din (p.latency - 2) i, q) ∉ nl.blocks := by
  rw [busReplicate_tree_generate p hR hL] at hgen
  cases hgen
  intro hm
  exact busReplicate_invalid_tree_parent_absent p hR hL hv i q
    (brt_clean_blocks_subset _ _ hm)

/-- A parameterized productive topology witness for the resolved model. This
does not claim that every such fanout pair was obtained from MATLAB's root
calculation; source numeric resolution remains a separate boundary. -/
theorem busReplicate_unit_fanouts_valid (R L : ℕ) (misc behavioral : Bool)
    (hR : 0 < R) (hL : 0 < L) :
    (⟨R, L, misc, behavioral, 1, 1⟩ : P).TreeValid := by
  apply (busReplicate_treeValid_iff_resolvedFanouts _).mpr
  exact ⟨hR, hL, Or.inr (by change 0 < (1 : ℕ); decide),
    Or.inr (by change 0 < (1 : ℕ); decide)⟩

set_option maxRecDepth 10000 in
/-- A concrete preserved legacy-style defect: a zero first fanout leaves the
data output absent, while the independent misc delay still produces its
startup zero. This is computed by the actual `Netlist.run` path. -/
theorem busReplicate_zero_fanout_obstruction :
    Netlist.sem 0
      (generate (⟨1, 2, true, false, 0, 1⟩ : P))
      #[#[some (⟨{w := 4}, 7⟩ : TV)], #[some (⟨{w := 1}, 1⟩ : TV)]] 0 =
      #[#[none], #[some (⟨{w := 1}, 0⟩ : TV)]] := by
  decide +kernel

end Casper.Blocks.BusReplicateResolved
