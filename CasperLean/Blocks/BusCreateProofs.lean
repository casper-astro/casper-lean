/-
  Universal correctness of the generated `bus_create` drawing under the reference
  `Netlist.eval` semantics. No equivalence with the optimized `Netlist.run` is asserted.
  Raw concatenation is arithmetic on natural numbers and does not require `Fits`;
  recovering each field from the result does require a width bound on its bits.
-/
import CasperLean.Core.EvalLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Blocks.Bus

namespace Casper.Blocks
open Casper.HW

private def bcName (_N : ℕ) : BC → String
  | .busOut => "bus_out"
  | .concat => "concatenate"
  | .inp k => s!"in{k}"
  | .reint k => s!"reinterpret{k}"

/-- Structural drawing shared by reference and optimized-runner proofs. -/
def bcBase (N : ℕ) : Netlist BC :=
  { blocks := [(.busOut, .outport 1)] ++
      (if N > 1 then [(.concat, .concat N)] else []) ++
      (List.range N).flatMap (fun q => [(.inp (q+1), .inport (q+1)),
        (.reint (q+1), .reinterpret .unsigned 0)])
    wires := (if N > 1 then [⟨.concat, 1, .busOut, 1⟩] else []) ++
      (List.range N).flatMap (fun q => [⟨.inp (q+1), 1, .reint (q+1), 1⟩,
        if N > 1 then ⟨.reint (q+1), 1, .concat, q+1⟩
        else ⟨.reint (q+1), 1, .busOut, 1⟩])
    name := bcName N }

private theorem foldl_pair_append {α β γ : Type} (l : List α) (a : List β) (b : List γ)
    (f : α → List β) (g : α → List γ) :
    l.foldl (fun s x => (s.1 ++ f x, s.2 ++ g x)) (a,b) =
      (a ++ l.flatMap f, b ++ l.flatMap g) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

theorem busCreate_eq (N : ℕ) :
    busCreate N = .ok ((bcBase N).clean) := by
  have hgt : ((N : ℤ) > 1) = (N > 1) := by simp
  simp only [busCreate, show (N : ℤ).toNat = N by simp, hgt]
  split_ifs with hN <;>
    simp [List.forIn_pure_yield_eq_foldl, foldl_pair_append, bcBase, hN] <;> rfl

theorem bc_mem_blocks (N : ℕ) (v : BC × Prim) :
    v ∈ (bcBase N).blocks ↔
      v = (.busOut, .outport 1) ∨
      (N > 1 ∧ v = (.concat, .concat N)) ∨
      ∃ q < N, v = (.inp (q+1), .inport (q+1)) ∨
        v = (.reint (q+1), .reinterpret .unsigned 0) := by
  by_cases hN : N > 1 <;> simp [bcBase, hN, List.mem_flatMap, List.mem_range]

theorem bc_mem_wires (N : ℕ) (w : Wire BC) :
    w ∈ (bcBase N).wires ↔
      (N > 1 ∧ w = ⟨.concat, 1, .busOut, 1⟩) ∨
      ∃ q < N, w = ⟨.inp (q+1), 1, .reint (q+1), 1⟩ ∨
        w = (if N > 1 then ⟨.reint (q+1), 1, .concat, q+1⟩
          else ⟨.reint (q+1), 1, .busOut, 1⟩) := by
  by_cases hN : N > 1 <;> simp [bcBase, hN, List.mem_flatMap, List.mem_range]

theorem bc_driver_reint (N q : ℕ) (hq : q < N) :
    (bcBase N).driver (.reint (q+1)) 1 = some (.inp (q+1), 1) := by
  apply Netlist.driver_of_unique
  · exact (bc_mem_wires N _).mpr (Or.inr ⟨q, hq, Or.inl rfl⟩)
  · intro w hw hdst hdp
    rcases (bc_mem_wires N w).mp hw with ⟨_, rfl⟩ | ⟨i, hi, heq | heq⟩
    · cases hdst
    · cases heq
      simp at hdst
      have : i = q := by omega
      subst i
      rfl
    · split at heq <;> cases heq <;> cases hdst

theorem bc_driver_concat (N q : ℕ) (hN : N > 1) (hq : q < N) :
    (bcBase N).driver .concat (q+1) = some (.reint (q+1), 1) := by
  apply Netlist.driver_of_unique
  · exact (bc_mem_wires N _).mpr (Or.inr ⟨q, hq, Or.inr (by simp [hN])⟩)
  · intro w hw hdst hdp
    rcases (bc_mem_wires N w).mp hw with ⟨_, rfl⟩ | ⟨i, hi, heq | heq⟩
    · cases hdst
    · cases heq; cases hdst
    · simp only [hN, ↓reduceIte] at heq
      cases heq
      simp at hdp
      have : i = q := by omega
      subst i
      rfl

theorem bc_driver_out_many (N : ℕ) (hN : N > 1) :
    (bcBase N).driver .busOut 1 = some (.concat, 1) := by
  apply Netlist.driver_of_unique
  · exact (bc_mem_wires N _).mpr (Or.inl ⟨hN, rfl⟩)
  · intro w hw hdst hdp
    rcases (bc_mem_wires N w).mp hw with ⟨_, rfl⟩ | ⟨i, hi, heq | heq⟩
    · rfl
    · cases heq; cases hdst
    · simp only [hN, ↓reduceIte] at heq
      cases heq; cases hdst

theorem bc_driver_out_one :
    (bcBase 1).driver .busOut 1 = some (.reint 1, 1) := by
  apply Netlist.driver_of_unique
  · exact (bc_mem_wires 1 _).mpr (Or.inr ⟨0, by omega, Or.inr (by rfl)⟩)
  · intro w hw hdst hdp
    rcases (bc_mem_wires 1 w).mp hw with ⟨hN, _⟩ | ⟨i, hi, heq | heq⟩
    · omega
    · cases heq; cases hdst
    · have hi0 : i = 0 := by omega
      subst i
      simp at heq
      cases heq
      rfl

theorem bc_prim_inp (N q : ℕ) (hq : q < N) :
    (bcBase N).prim (.inp (q+1)) = some (.inport (q+1)) := by
  apply Netlist.prim_of_unique
  · exact (bc_mem_blocks N _).mpr (Or.inr (Or.inr ⟨q, hq, Or.inl rfl⟩))
  · intro v hv heq
    rcases (bc_mem_blocks N v).mp hv with h | h | ⟨i, hi, h | h⟩
    · cases h; cases heq
    · rcases h with ⟨_, h⟩; cases h; cases heq
    · cases h
      simp at heq
      have : i = q := by omega
      subst i
      rfl
    · cases h; cases heq

theorem bc_prim_reint (N q : ℕ) (hq : q < N) :
    (bcBase N).prim (.reint (q+1)) = some (.reinterpret .unsigned 0) := by
  apply Netlist.prim_of_unique
  · exact (bc_mem_blocks N _).mpr (Or.inr (Or.inr ⟨q, hq, Or.inr rfl⟩))
  · intro v hv heq
    rcases (bc_mem_blocks N v).mp hv with h | h | ⟨i, hi, h | h⟩
    · cases h; cases heq
    · rcases h with ⟨_, h⟩; cases h; cases heq
    · cases h; cases heq
    · cases h; rfl

theorem bc_prim_concat (N : ℕ) (hN : N > 1) :
    (bcBase N).prim .concat = some (.concat N) := by
  apply Netlist.prim_of_unique
  · exact (bc_mem_blocks N _).mpr (Or.inr (Or.inl ⟨hN, rfl⟩))
  · intro v hv heq
    rcases (bc_mem_blocks N v).mp hv with h | h | ⟨i, hi, h | h⟩
    · cases h; cases heq
    · rcases h with ⟨_, h⟩; cases h; rfl
    · cases h; cases heq
    · cases h; cases heq

theorem bc_prim_out (N : ℕ) :
    (bcBase N).prim .busOut = some (.outport 1) := by
  apply Netlist.prim_of_unique
  · exact (bc_mem_blocks N _).mpr (Or.inl rfl)
  · intro v hv heq
    rcases (bc_mem_blocks N v).mp hv with h | h | ⟨i, hi, h | h⟩
    · cases h; rfl
    · rcases h with ⟨_, h⟩; cases h; cases heq
    · cases h; cases heq
    · cases h; cases heq

theorem bc_clean (N : ℕ) (hN₀ : 1 ≤ N) : (bcBase N).clean = bcBase N := by
  apply Netlist.clean_eq_self
  · intro b p hb j hj
    rcases (bc_mem_blocks N (b,p)).mp hb with h | h | ⟨q, hq, h | h⟩
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      by_cases hN : N > 1
      · simp [bc_driver_out_many N hN]
      · have hN1 : N = 1 := by omega
        subst N
        simp [bc_driver_out_one]
    · rcases h with ⟨hN, h⟩
      cases h
      have hjq : j < N := by simpa [Prim.arity] using hj
      simp [bc_driver_concat N j hN hjq]
    · cases h
      simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simp [Prim.arity] at hj; omega
      subst j
      simp [bc_driver_reint N q hq]
  · intro b p hb
    rcases (bc_mem_blocks N (b,p)).mp hb with h | h | ⟨q, hq, h | h⟩
    · cases h
      by_cases hN : N > 1
      · refine ⟨⟨.concat, 1, .busOut, 1⟩, ?_, ?_⟩
        · exact (bc_mem_wires N _).mpr (Or.inl ⟨hN, rfl⟩)
        · simp
      · have hN1 : N = 1 := by omega
        subst N
        refine ⟨⟨.reint 1, 1, .busOut, 1⟩, ?_, ?_⟩
        · exact (bc_mem_wires 1 _).mpr (Or.inr ⟨0, by omega, Or.inr (by rfl)⟩)
        · simp
    · rcases h with ⟨hN, h⟩
      cases h
      refine ⟨⟨.concat, 1, .busOut, 1⟩, ?_, ?_⟩
      · exact (bc_mem_wires N _).mpr (Or.inl ⟨hN, rfl⟩)
      · simp
    · cases h
      refine ⟨⟨.inp (q+1), 1, .reint (q+1), 1⟩, ?_, ?_⟩
      · exact (bc_mem_wires N _).mpr (Or.inr ⟨q, hq, Or.inl rfl⟩)
      · simp
    · cases h
      refine ⟨⟨.inp (q+1), 1, .reint (q+1), 1⟩, ?_, ?_⟩
      · exact (bc_mem_wires N _).mpr (Or.inr ⟨q, hq, Or.inl rfl⟩)
      · simp

def bcUnsigned (v : TV) : TV := ⟨{ w := v.ty.w }, v.bits⟩

private theorem bc_eval_reint (N q : ℕ) (hq : q < N)
    (inp : ℕ → ℕ → Option TV) (v : TV) (t g : ℕ)
    (hv : inp (q+1) t = some v) :
    (bcBase N).eval inp (g+2) t (.reint (q+1)) 1 = some (bcUnsigned v) := by
  rw [(bcBase N).eval_unary0 inp (bc_prim_reint N q hq)
    (bc_driver_reint N q hq) rfl rfl rfl rfl (by intro n h; cases h)]
  rw [(bcBase N).eval_inport inp (bc_prim_inp N q hq), hv]
  rfl

theorem bc_mapM_some {α β : Type} (l : List α) (f : α → Option β)
    (g : α → β) (h : ∀ i ∈ l, f i = some (g i)) :
    l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, List.map_cons, h a (by simp)]
    rw [ih (fun i hi => h i (by simp [hi]))]
    rfl

/-- The leftmost pair occupies the most significant bits. This identity holds even
when a pair's value exceeds its declared width; field recovery needs `Fits`. -/
theorem bc_foldl_concat (l : List (ℕ × ℕ)) (a : ℕ) :
    l.foldl (fun acc p => acc * 2 ^ p.2 + p.1) a =
      a * 2 ^ (l.map Prod.snd).sum + Casper.concat l := by
  induction l generalizing a with
  | nil => simp [Casper.concat]
  | cons p r ih =>
    obtain ⟨v, w⟩ := p
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, Casper.concat]
    rw [ih]
    rw [pow_add]
    ring

private theorem bc_eval_concat (N : ℕ) (hN : N > 1)
    (inp : ℕ → ℕ → Option TV) (v : ℕ → TV) (t g : ℕ)
    (hv : ∀ q < N, inp (q+1) t = some (v q)) :
    (bcBase N).eval inp (g+3) t .concat 1 =
      some ⟨{ w := ((List.range N).map fun q => (v q).ty.w).sum },
        Casper.concat ((List.range N).map fun q => ((v q).bits, (v q).ty.w))⟩ := by
  rw [(bcBase N).eval_comb0 inp (bc_prim_concat N hN) rfl rfl rfl
    (by intro n h; cases h)]
  have ha : (bcBase N).inputsAll inp (g+2) .concat N t =
      some ((List.range N).map fun q => bcUnsigned (v q)) := by
    unfold Netlist.inputsAll
    apply bc_mapM_some
    intro q hq
    rw [bc_driver_concat N q hN (List.mem_range.mp hq)]
    exact bc_eval_reint N q (List.mem_range.mp hq) inp (v q) t g (hv q (List.mem_range.mp hq))
  change ((bcBase N).inputsAll inp (g+2) .concat N t).bind _ = _
  rw [ha]
  simp only [Option.bind_some]
  simp [Prim.evalComb, Prim.concatOk, bcUnsigned, List.map_map,
    Function.comp_def]
  constructor
  · omega
  · simpa [List.foldl_map, List.map_map, Function.comp_def, bcUnsigned,
      Prim.concatOk] using (bc_foldl_concat
        ((List.range N).map fun q => ((v q).bits, (v q).ty.w)) 0)

/-- The actual `busCreate` generator succeeds for every positive input count and packs
input 1 into the most significant field. Signedness, binary point, and Boolean tags of
the input values are erased by the drawing's reinterprets. -/
theorem busCreate_correct (N : ℕ) (hN : 1 ≤ N)
    (inp : ℕ → ℕ → Option TV) (v : ℕ → TV) (t f : ℕ)
    (hv : ∀ q < N, inp (q+1) t = some (v q)) (hf : 4 ≤ f) :
    ∃ nl, busCreate (N : ℤ) = .ok nl ∧
      nl.eval inp f t .busOut 1 =
        some ⟨{ w := ((List.range N).map fun q => (v q).ty.w).sum },
          Casper.concat ((List.range N).map fun q => ((v q).bits, (v q).ty.w))⟩ := by
  refine ⟨bcBase N, ?_, ?_⟩
  · rw [busCreate_eq, bc_clean N hN]
  obtain ⟨g, rfl⟩ : ∃ g, f = g+4 := ⟨f-4, by omega⟩
  by_cases hm : N > 1
  · rw [(bcBase N).eval_outport inp (bc_prim_out N) (bc_driver_out_many N hm)]
    exact bc_eval_concat N hm inp v t g hv
  · have hN1 : N = 1 := by omega
    subst N
    rw [(bcBase 1).eval_outport inp (bc_prim_out 1) bc_driver_out_one]
    rw [bc_eval_reint 1 0 (by omega) inp (v 0) t (g+1) (hv 0 (by omega))]
    simp [bcUnsigned, Casper.concat]

end Casper.Blocks
