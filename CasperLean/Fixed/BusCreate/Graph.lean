import CasperLean.Blocks.BusCreateComplete

/-! Generate the nonnegative drawing independently, then transport the frozen
runner proofs by equality. No negative Int is coerced to a drawing size. -/
namespace Casper.Fixed.BusCreate
open Casper.HW Casper.Blocks

abbrev Node := BC × Prim

def nodeName : BC → String
  | .busOut => "bus_out"
  | .concat => "concatenate"
  | .inp p => s!"in{p}"
  | .reint p => s!"reinterpret{p}"

def generatedNodes (n : ℕ) : List Node :=
  [(.busOut, .outport 1)] ++
  (if n > 1 then [(.concat, .concat n)] else []) ++
  (List.range n).flatMap fun i =>
    let p := i + 1
    [(.inp p, .inport p), (.reint p, .reinterpret .unsigned 0)]

def generatedWires (n : ℕ) : List (Wire BC) :=
  (if n > 1 then [⟨.concat, 1, .busOut, 1⟩] else []) ++
  (List.range n).flatMap fun i =>
    let p := i + 1
    [⟨.inp p, 1, .reint p, 1⟩,
     if n > 1 then ⟨.reint p, 1, .concat, p⟩ else ⟨.reint p, 1, .busOut, 1⟩]

def proposed (n : ℕ) : Netlist BC :=
  ⟨generatedNodes n, generatedWires n, nodeName⟩

def drawing (n : ℕ) : Netlist BC := (proposed n).clean

/-- Equality before cleanup includes request order, multiplicity,
primitive parameters, both endpoint numbers and rendered block names. -/
theorem proposed_exact (n : ℕ) : proposed n = bcBase n := by
  rfl

theorem drawing_exact (n : ℕ) (hn : 0 < n) : drawing n = bcBase n := by
  rw [drawing, proposed_exact, bc_clean n hn]

theorem runner_bridge (n : ℕ) : busCreate (n : ℤ) = .ok (drawing n) := by
  rw [busCreate_eq, drawing, proposed_exact]

theorem zero_cleanup : (proposed 0).blocks = [(.busOut, .outport 1)] ∧
    (drawing 0).blocks = [] ∧ (drawing 0).wires = [] := by
  exact ⟨rfl, rfl, rfl⟩

theorem nodes_iff (n : ℕ) (hn : 0 < n) (v : Node) :
    v ∈ (drawing n).blocks ↔
      v = (.busOut, .outport 1) ∨ (1 < n ∧ v = (.concat, .concat n)) ∨
      ∃ i < n, v = (.inp (i+1), .inport (i+1)) ∨
        v = (.reint (i+1), .reinterpret .unsigned 0) := by
  rw [drawing_exact n hn]
  exact bc_mem_blocks n v

theorem wires_iff (n : ℕ) (hn : 0 < n) (w : Wire BC) :
    w ∈ (drawing n).wires ↔
      (1 < n ∧ w = ⟨.concat, 1, .busOut, 1⟩) ∨
      ∃ i < n, w = ⟨.inp (i+1), 1, .reint (i+1), 1⟩ ∨
        w = (if 1 < n then ⟨.reint (i+1), 1, .concat, i+1⟩
             else ⟨.reint (i+1), 1, .busOut, 1⟩) := by
  rw [drawing_exact n hn]
  exact bc_mem_wires n w

theorem interface (n : ℕ) (hn : 0 < n) :
    ((drawing n).blocks.map Prod.fst).Nodup ∧
    (drawing n).prim .busOut = some (.outport 1) ∧
    (∀ b k, (b, .outport k) ∈ (drawing n).blocks ↔ b = .busOut ∧ k = 1) ∧
    (∀ b k, (b, .inport k) ∈ (drawing n).blocks ↔ b = .inp k ∧ 1 ≤ k ∧ k ≤ n) ∧
    (∀ b p, (b,p) ∈ (drawing n).blocks →
      p.stateful = false ∧ p.latency = 0 ∧ ∀ ty, p ≠ .assertTy ty) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [drawing_exact n hn]
    by_cases h : 1 < n
    · exact bcBase_ids_nodup n h
    · obtain rfl : n = 1 := by omega
      simp [bcBase]
  · rw [drawing_exact n hn]
    exact bc_prim_out n
  · intro b k
    simp [nodes_iff n hn]
  · intro b k
    simp [nodes_iff n hn]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨rfl, h, hk⟩
      exact ⟨k-1, by omega, by rw [Nat.sub_add_cancel h], by omega⟩
  · intro b p hp
    rcases (nodes_iff n hn _).mp hp with h | ⟨_, h⟩ | ⟨_, _, h|h⟩ <;>
      cases h <;> exact ⟨rfl, rfl, fun _ h => by cases h⟩

theorem lane_route (n i : ℕ) (hi : i < n) :
    (drawing n).prim (.inp (i+1)) = some (.inport (i+1)) ∧
    (drawing n).prim (.reint (i+1)) = some (.reinterpret .unsigned 0) ∧
    (drawing n).driver (.reint (i+1)) 1 = some (.inp (i+1), 1) ∧
    (drawing n).driver (if n > 1 then .concat else .busOut) (i+1) =
      some (.reint (i+1), 1) := by
  rw [drawing_exact n (by omega)]
  refine ⟨bc_prim_inp n i hi, bc_prim_reint n i hi, bc_driver_reint n i hi, ?_⟩
  split
  · exact bc_driver_concat n i (by omega) hi
  · obtain rfl : n = 1 := by omega
    obtain rfl : i = 0 := by omega
    exact bc_driver_out_one

theorem output_route (n : ℕ) (hn : 0 < n) :
    (drawing n).driver .busOut 1 = some (if n > 1 then .concat else .reint 1, 1) ∧
    (1 < n → (drawing n).prim .concat = some (.concat n)) := by
  rw [drawing_exact n hn]
  refine ⟨?_, bc_prim_concat n⟩
  split
  · exact bc_driver_out_many n (by omega)
  · obtain rfl : n = 1 := by omega
    exact bc_driver_out_one

theorem primitive_parameters (n : ℕ) :
    (Prim.concat n).params = [("num_inputs", toString n)] ∧
    (Prim.reinterpret .unsigned 0).params =
      [("force_arith_type", "on"), ("arith_type", "Unsigned"),
       ("force_bin_pt", "on"), ("bin_pt", "0")] ∧
    (∀ v : TV, (Prim.reinterpret .unsigned 0).evalComb [v] =
      some ⟨{w := v.ty.w}, v.bits⟩) := by
  exact ⟨rfl, rfl, fun _ => rfl⟩

end Casper.Fixed.BusCreate
