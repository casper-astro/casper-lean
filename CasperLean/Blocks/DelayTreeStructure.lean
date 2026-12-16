import CasperLean.Blocks.DelayTree

namespace Casper.Blocks.DelayTree
open Casper.HW

theorem terminal_injective (s : Shape) : Function.Injective (terminal s) := by
  intro a b h
  by_cases ha : a < s.fanout <;> by_cases hb : b < s.fanout <;>
    simp_all [terminal]

theorem blocks_mem (s : Shape) (rt : Bool) (v : Vertex × Prim) :
    v ∈ (drawing s rt).blocks ↔
      v = (.input, .inport 1) ∨
      (∃ c ≤ s.columns, ∃ r < s.bfac^c, v = (.reg c r, .delay 1 rt)) ∨
      (∃ r < s.leaves, v = (terminal s r, terminalPrim s r)) := by
  simp only [drawing, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_map, List.mem_range]
  constructor
  · rintro ((h | ⟨c,hc,r,hr,hv⟩) | ⟨r,hr,hv⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, by omega, r, hr, hv.symm⟩)
    · exact Or.inr (Or.inr ⟨r,hr,hv.symm⟩)
  · rintro (h | ⟨c,hc,r,hr,hv⟩ | ⟨r,hr,hv⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨c,by omega,r,hr,hv.symm⟩)
    · exact Or.inr ⟨r,hr,hv.symm⟩

theorem wires_mem (s : Shape) (rt : Bool) (w : Wire Vertex) :
    w ∈ (drawing s rt).wires ↔
      (∃ c ≤ s.columns, ∃ r < s.bfac^c, w = ⟨parent s c r, 1, .reg c r, 1⟩) ∨
      (∃ r < s.leaves, w = ⟨.reg s.columns r, 1, terminal s r, 1⟩) := by
  simp only [drawing, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨c,hc,r,hr,hv⟩ | ⟨r,hr,hv⟩)
    · exact Or.inl ⟨c,by omega,r,hr,hv.symm⟩
    · exact Or.inr ⟨r,hr,hv.symm⟩
  · rintro (⟨c,hc,r,hr,hv⟩ | ⟨r,hr,hv⟩)
    · exact Or.inl ⟨c,by omega,r,hr,hv.symm⟩
    · exact Or.inr ⟨r,hr,hv.symm⟩

theorem prim_input (s : Shape) (rt : Bool) :
    (drawing s rt).prim .input = some (.inport 1) := by
  apply Netlist.prim_of_unique
  · exact (blocks_mem s rt _).mpr (Or.inl rfl)
  · rintro ⟨v,p⟩ h he
    rcases (blocks_mem s rt _).mp h with h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
    · cases h; rfl
    · cases h; cases he
    · cases h
      by_cases hk : r < s.fanout <;> simp [terminal,hk] at he

theorem prim_reg (s : Shape) (rt : Bool) (c r : ℕ)
    (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    (drawing s rt).prim (.reg c r) = some (.delay 1 rt) := by
  apply Netlist.prim_of_unique
  · exact (blocks_mem s rt _).mpr (Or.inr (Or.inl ⟨c,hc,r,hr,rfl⟩))
  · rintro ⟨v,p⟩ h he
    rcases (blocks_mem s rt _).mp h with h | ⟨d,hd,k,hk,h⟩ | ⟨k,hk,h⟩
    · cases h; cases he
    · cases h; rfl
    · cases h
      by_cases hkr : k < s.fanout <;> simp [terminal,hkr] at he

theorem prim_terminal (s : Shape) (rt : Bool) (r : ℕ) (hr : r < s.leaves) :
    (drawing s rt).prim (terminal s r) = some (terminalPrim s r) := by
  apply Netlist.prim_of_unique
  · exact (blocks_mem s rt _).mpr (Or.inr (Or.inr ⟨r,hr,rfl⟩))
  · rintro ⟨v,p⟩ h he
    rcases (blocks_mem s rt _).mp h with h | ⟨d,hd,k,hk,h⟩ | ⟨k,hk,h⟩
    · cases h
      by_cases hkr : r < s.fanout <;> simp [terminal,hkr] at he
    · cases h
      by_cases hkr : r < s.fanout <;> simp [terminal,hkr] at he
    · cases h
      have hkr : k = r := terminal_injective s he
      subst k; rfl

theorem prim_output (s : Shape) (rt : Bool) (r : ℕ)
    (hr : r < s.fanout) (hf : s.fanout ≤ s.leaves) :
    (drawing s rt).prim (.output r) = some (.outport (r+1)) := by
  simpa [terminal,terminalPrim,hr] using prim_terminal s rt r (Nat.lt_of_lt_of_le hr hf)

theorem prim_terminator (s : Shape) (rt : Bool) (r : ℕ)
    (hf : s.fanout ≤ r) (hr : r < s.leaves) :
    (drawing s rt).prim (.terminator r) = some (.sink "built-in/terminator" []) := by
  simpa [terminal,terminalPrim,show ¬ r < s.fanout by omega] using prim_terminal s rt r hr

theorem driver_reg (s : Shape) (rt : Bool) (c r : ℕ)
    (hc : c ≤ s.columns) (hr : r < s.bfac^c) :
    (drawing s rt).driver (.reg c r) 1 = some (parent s c r, 1) := by
  apply Netlist.driver_of_unique
  · exact (wires_mem s rt _).mpr (Or.inl ⟨c,hc,r,hr,rfl⟩)
  · intro w hw hd hp
    rcases (wires_mem s rt w).mp hw with ⟨d,hd',k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · simp only [Vertex.reg.injEq] at hd
      rcases hd with ⟨rfl,rfl⟩; rfl
    · by_cases hkr : k < s.fanout <;> simp [terminal,hkr] at hd

theorem driver_terminal (s : Shape) (rt : Bool) (r : ℕ) (hr : r < s.leaves) :
    (drawing s rt).driver (terminal s r) 1 = some (.reg s.columns r, 1) := by
  apply Netlist.driver_of_unique
  · exact (wires_mem s rt _).mpr (Or.inr ⟨r,hr,rfl⟩)
  · intro w hw hd hp
    rcases (wires_mem s rt w).mp hw with ⟨d,hd',k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · by_cases hkr : r < s.fanout <;> simp [terminal,hkr] at hd
    · have hkr : k = r := terminal_injective s hd
      subst k; rfl

theorem driver_output (s : Shape) (rt : Bool) (r : ℕ)
    (hr : r < s.fanout) (hf : s.fanout ≤ s.leaves) :
    (drawing s rt).driver (.output r) 1 = some (.reg s.columns r, 1) := by
  simpa [terminal,hr] using driver_terminal s rt r (Nat.lt_of_lt_of_le hr hf)

theorem parent_valid (s : Shape) (hb : 0 < s.bfac) (c r : ℕ)
    (hr : r < s.bfac^(c+1)) : r / s.bfac < s.bfac^c := by
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  simpa [Nat.pow_succ, Nat.mul_comm] using hr

/-- The division-based drawing has exactly the source parent/group wiring. -/
theorem source_group_wire (s : Shape) (rt : Bool) (c r g : ℕ)
    (hc : c < s.columns) (hr : r < s.bfac^c) (hg : g < s.bfac) :
    (drawing s rt).driver (.reg (c+1) (r*s.bfac+g)) 1 = some (.reg c r, 1) := by
  have hb : 0 < s.bfac := by omega
  have hrow : r*s.bfac+g < s.bfac^(c+1) := by
    calc
      r*s.bfac+g < r*s.bfac+s.bfac := Nat.add_lt_add_left hg _
      _ = (r+1)*s.bfac := by rw [Nat.add_mul]; simp
      _ ≤ s.bfac^c*s.bfac := Nat.mul_le_mul_right _ (by omega)
      _ = s.bfac^(c+1) := (Nat.pow_succ _ _).symm
  rw [driver_reg s rt (c+1) _ (by omega) hrow]
  have hdiv : (r*s.bfac+g) / s.bfac = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hg, Nat.zero_add]
  simp [parent, hdiv]

/-- Conversely, each child has precisely the unique parent/group pair used by
the source nested loops, including all terminated final leaves. -/
theorem source_child_partition (s : Shape) (c r : ℕ) (hb : 0 < s.bfac)
    (hr : r < s.bfac^(c+1)) :
    r / s.bfac < s.bfac^c ∧ r % s.bfac < s.bfac ∧
      r = (r / s.bfac)*s.bfac + r % s.bfac := by
  exact ⟨parent_valid s hb c r hr, Nat.mod_lt _ hb, (Nat.div_add_mod' r s.bfac).symm⟩

theorem clean_drawing (s : Shape) (rt : Bool) : (drawing s rt).clean = drawing s rt := by
  apply Netlist.clean_eq_self
  · intro v p hv j hj
    rcases (blocks_mem s rt _).mp hv with h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
    · cases h; simp [Prim.arity] at hj
    · cases h
      have hj0 : j = 0 := by simpa [Prim.arity] using hj
      subst j; simp [driver_reg s rt c r hc hr]
    · cases h
      have hj0 : j = 0 := by
        by_cases hrf : r < s.fanout <;> simpa [terminalPrim,hrf,Prim.arity] using hj
      subst j; simp [driver_terminal s rt r hr]
  · intro v p hv
    rcases (blocks_mem s rt _).mp hv with h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
    · cases h
      refine ⟨⟨.input,1,.reg 0 0,1⟩,?_,Or.inl rfl⟩
      exact (wires_mem s rt _).mpr (Or.inl ⟨0,by omega,0,by simp,by simp [parent]⟩)
    · cases h
      exact ⟨_,(wires_mem s rt _).mpr (Or.inl ⟨c,hc,r,hr,rfl⟩),Or.inr rfl⟩
    · cases h
      exact ⟨_,(wires_mem s rt _).mpr (Or.inr ⟨r,hr,rfl⟩),Or.inr rfl⟩

/-- All output ports, and no sidebands or controls, are represented by this
exact source-derived public interface. -/
theorem output_membership (s : Shape) (rt : Bool) (r n : ℕ) :
    (.output r, .outport n) ∈ (drawing s rt).blocks ↔
      r < s.leaves ∧ r < s.fanout ∧ n = r+1 := by
  rw [blocks_mem]
  constructor
  · rintro (h | ⟨c,hc,k,hk,h⟩ | ⟨k,hk,h⟩)
    · cases h
    · cases h
    · by_cases hkr : k < s.fanout
      · simp [terminal,terminalPrim,hkr] at h
        rcases h with ⟨rfl,rfl⟩; exact ⟨hk,hkr,rfl⟩
      · simp [terminal,hkr] at h
  · rintro ⟨hr,hf,rfl⟩
    exact Or.inr (Or.inr ⟨r,hr,by simp [terminal,terminalPrim,hf]⟩)

theorem input_membership (s : Shape) (rt : Bool) (v : Vertex) (n : ℕ) :
    (v, .inport n) ∈ (drawing s rt).blocks ↔ v = .input ∧ n = 1 := by
  rw [blocks_mem]
  constructor
  · rintro (h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩)
    · simpa using h
    · cases h
    · by_cases hf : r < s.fanout <;> simp [terminalPrim,hf] at h
  · rintro ⟨rfl,rfl⟩; exact Or.inl rfl

/-- Every output primitive is exactly a numbered public leaf; no other block
can silently expose a sideband port. -/
theorem outport_membership (s : Shape) (rt : Bool) (v : Vertex) (n : ℕ) :
    (v, .outport n) ∈ (drawing s rt).blocks ↔
      ∃ r, r < s.leaves ∧ r < s.fanout ∧ v = .output r ∧ n = r+1 := by
  constructor
  · intro hv
    rcases (blocks_mem s rt _).mp hv with h | ⟨c,hc,r,hr,h⟩ | ⟨r,hr,h⟩
    · cases h
    · cases h
    · by_cases hf : r < s.fanout
      · simp [terminal,terminalPrim,hf] at h
        exact ⟨r,hr,hf,h.1,h.2⟩
      · simp [terminalPrim,hf] at h
  · rintro ⟨r,hr,hf,rfl,rfl⟩
    exact (output_membership s rt r (r+1)).mpr ⟨hr,hf,rfl⟩

/-- All data edges use primitive port one; no enable/reset edge exists. -/
theorem wire_ports (s : Shape) (rt : Bool) (w : Wire Vertex)
    (hw : w ∈ (drawing s rt).wires) : w.sp = 1 ∧ w.dp = 1 := by
  rcases (wires_mem s rt w).mp hw with ⟨c,hc,r,hr,rfl⟩ | ⟨r,hr,rfl⟩ <;>
    exact ⟨rfl,rfl⟩

/-- Every generated edge has an actual destination block, including terminators. -/
theorem wire_destination_exists (s : Shape) (rt : Bool) (w : Wire Vertex)
    (hw : w ∈ (drawing s rt).wires) :
    ∃ p, (w.dst,p) ∈ (drawing s rt).blocks := by
  rcases (wires_mem s rt w).mp hw with ⟨c,hc,r,hr,rfl⟩ | ⟨r,hr,rfl⟩
  · exact ⟨.delay 1 rt,(blocks_mem s rt _).mpr (Or.inr (Or.inl ⟨c,hc,r,hr,rfl⟩))⟩
  · exact ⟨terminalPrim s r,(blocks_mem s rt _).mpr (Or.inr (Or.inr ⟨r,hr,rfl⟩))⟩

/-- Legal generated trees have no dangling source, including discarded leaves. -/
theorem wire_source_exists (s : Shape) (rt : Bool) (hv : s.Valid) (w : Wire Vertex)
    (hw : w ∈ (drawing s rt).wires) :
    ∃ p, (w.src,p) ∈ (drawing s rt).blocks := by
  rcases (wires_mem s rt w).mp hw with ⟨c,hc,r,hr,rfl⟩ | ⟨r,hr,rfl⟩
  · cases c with
    | zero => exact ⟨.inport 1,(blocks_mem s rt _).mpr (Or.inl (by simp [parent]))⟩
    | succ c =>
      have hb : 0 < s.bfac := by have := hv.1; omega
      refine ⟨.delay 1 rt,(blocks_mem s rt _).mpr (Or.inr (Or.inl ?_))⟩
      exact ⟨c,by omega,r/s.bfac,parent_valid s hb c r hr,by simp [parent]⟩
  · exact ⟨.delay 1 rt,(blocks_mem s rt _).mpr
      (Or.inr (Or.inl ⟨s.columns,le_rfl,r,hr,rfl⟩))⟩

theorem block_count (s : Shape) (rt : Bool) :
    (drawing s rt).blocks.length =
      1 + ((List.range (s.columns+1)).map (fun c => s.bfac^c)).sum + s.leaves := by
  simp [drawing, List.length_flatMap, Nat.add_assoc, Nat.add_comm]

theorem wire_count (s : Shape) (rt : Bool) :
    (drawing s rt).wires.length =
      ((List.range (s.columns+1)).map (fun c => s.bfac^c)).sum + s.leaves := by
  simp [drawing, List.length_flatMap]

end Casper.Blocks.DelayTree
