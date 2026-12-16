import CasperLean.Blocks.PipelineRunProofs

namespace Casper.Blocks
open Casper.HW

/-- Independent total-data hardware interface: stage k stores the sample k
clocks old, or typed zero before that sample has arrived. -/
def PipelineContract (L t : ℕ) (ty : Ty) (x : ℕ → ℕ) (y : Option TV) : Prop :=
  y = some ⟨ty, if t < L then 0 else x (t-L)⟩

/-- All latencies and clocks, including bypass, startup, and arbitrary unbounded
histories interpreted through a finite prefix. Presence is an input condition. -/
theorem pipeline_complete (L fuel T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) :
    PipelineContract L t ty x
      (((Netlist.sem fuel (pipeline (L : ℤ))
        #[(List.range (T+1)).toArray.map (fun s => some (⟨ty,x s⟩ : TV))]
        T)[0]?.bind (·[t]?)).getD none) := by
  rw [pipeline_sem_fixed L fuel T t _ ty x ht]
  · unfold PipelineContract
    congr 2
    simp only [delayed]
    split_ifs <;> omega
  · intro s hs
    simp [show s < T+1 by omega]

/-- Every input sample is delivered at its unique fixed clock; delivery needs
no downstream premise, fairness, enable, valid, or reset assumption. -/
theorem pipeline_delivery (L fuel n : ℕ) (ty : Ty) (x : ℕ → ℕ) :
    (pipelineDrawing L).out (fun _ s => some ⟨ty,x s⟩) fuel 1 (n+L) =
      some ⟨ty,x n⟩ := by
  rw [pipeline_out_fixed L fuel (n+L) _ ty x (by intros; rfl)]
  simp [delayed]

/-- Every register stage has its own exact historical state, including the
unobservable intermediate stages and all startup cycles. -/
theorem pipeline_stage_state (k T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) :
    pipelineSamples #[(List.range (T+1)).toArray.map
      (fun s => some (⟨ty,x s⟩ : TV))] k t =
        some ⟨ty,if t < k then 0 else x (t-k)⟩ := by
  rw [pipelineSamples_fixed k T _ ty x (by
    intro s hs
    simp [show s < T+1 by omega]) t ht]
  congr 2
  simp only [delayed]
  split_ifs <;> omega

/-- Source parameter partition is exhaustive: negative values reject, every
nonnegative integer has the all-natural-latency drawing. -/
theorem pipeline_parameter_partition (z : ℤ) :
    (z < 0 ∧ pipeline z = .error
      "pipeline_init.m: Latency setting must be greater than or equal to 0") ∨
    (0 ≤ z ∧ pipeline z = .ok (pipelineDrawing z.toNat)) := by
  by_cases h : z < 0
  · exact Or.inl ⟨h,by simp only [pipeline,h,↓reduceIte]; rfl⟩
  · refine Or.inr ⟨by omega,?_⟩
    have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    simpa only [hz] using pipeline_nat z.toNat

/-- Latency shifts preserve sample ordering and distinct input identities. -/
theorem pipeline_identity_order (L n m : ℕ) :
    (n+L = m+L ↔ n = m) ∧ (n+L < m+L ↔ n < m) := by omega

/-- Canonical finite-width input domains are nonempty at every positive width. -/
theorem pipeline_admissible (ty : Ty) (hw : 0 < ty.w) :
    ∃ x : ℕ → ℕ, (∀ t, x t < 2^ty.w) ∧ x 0 = 1 := by
  exact ⟨fun _ => 1,fun _ => Nat.one_lt_two_pow (by omega),rfl⟩

/-- A one-valued productive trace separates startup from delivery for every
positive latency, establishing that the contract is not an identity wire. -/
theorem pipeline_nonidentity (L : ℕ) (hL : 0 < L) (fuel : ℕ) :
    (pipelineDrawing L).out (fun _ _ => some ⟨{w:=1},1⟩) fuel 1 0 =
        some ⟨{w:=1},0⟩ ∧
    (pipelineDrawing L).out (fun _ _ => some ⟨{w:=1},1⟩) fuel 1 L =
        some ⟨{w:=1},1⟩ := by
  constructor
  · rw [pipeline_out_fixed L fuel 0 _ {w:=1} (fun _ => 1) (by intros; rfl)]
    simp [delayed,show ¬ L ≤ 0 by omega]
  · simpa using pipeline_delivery L fuel 0 {w:=1} (fun _ => 1)

end Casper.Blocks
