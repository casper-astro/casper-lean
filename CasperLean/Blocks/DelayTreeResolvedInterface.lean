import CasperLean.Blocks.DelayTreeResolvedSemantics
import CasperLean.Blocks.DelayTreeResolvedOperations

/-! The public array rows enumerate surviving outport blocks in block-list
order. Their resolved port numbers are explicit metadata, not an assumption
that array row r has physical port number r+1. -/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

def outputPortNumber (nl : Netlist Node) (r : Fin (outputPorts nl).size) : ℕ :=
  ((outputPorts nl)[r]).2

/-- Exact soundness and completeness of the public outport enumeration. -/
theorem outputPorts_mem_iff (nl : Netlist Node) (n : Node) (port : ℕ) :
    (n,port) ∈ outputPorts nl ↔ (n,.outport port) ∈ nl.blocks := by
  simp only [outputPorts, List.mem_toArray, List.mem_filterMap]
  constructor
  · rintro ⟨⟨m,p⟩,hm,he⟩
    cases p <;> simp at he
    rcases he with ⟨rfl,rfl⟩
    exact hm
  · intro hm
    exact ⟨(n,.outport port),hm,rfl⟩

theorem output_entry_mem (nl : Netlist Node) (r : Fin (outputPorts nl).size) :
    (outputNode nl r, .outport (outputPortNumber nl r)) ∈ nl.blocks := by
  apply (outputPorts_mem_iff nl _ _).mp
  simp [outputNode, outputPortNumber]

/-- Every surviving outport has an array row with precisely its node identity
and port metadata; none is lost when names alias or cleanup changes the list. -/
theorem outputPorts_complete_iff (nl : Netlist Node) (n : Node) (port : ℕ) :
    (n,.outport port) ∈ nl.blocks ↔
      ∃ r : Fin (outputPorts nl).size,
        outputNode nl r = n ∧ outputPortNumber nl r = port := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp ((outputPorts_mem_iff nl n port).mpr h)
    exact ⟨⟨i,hi⟩,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨r,hn,hp⟩
    simpa [hn,hp] using output_entry_mem nl r

/-- Uniqueness of stored node keys identifies the primitive at every actual
block occurrence, independently of any data or behavior. -/
theorem block_primitive_unique (bs : List (Node × Prim)) (h : (bs.map Prod.fst).Nodup)
    (n : Node) (p q : Prim) (hp : (n,p) ∈ bs) (hq : (n,q) ∈ bs) : p = q := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j,hj,hf⟩ := List.mem_iff_getElem.mp hq
  have hi' : i < (bs.map Prod.fst).length := by simpa using hi
  have hj' : j < (bs.map Prod.fst).length := by simpa using hj
  have he' : (bs.map Prod.fst)[i]'hi' = n := by simpa using congrArg Prod.fst he
  have hf' : (bs.map Prod.fst)[j]'hj' = n := by simpa using congrArg Prod.fst hf
  have hij := h.eq_of_getElem_eq hi' hj' (he'.trans hf'.symm)
  subst j
  exact (Prod.mk.inj (he.symm.trans hf)).2

theorem primitive_of_mem_unique (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup)
    (n : Node) (p : Prim) (hp : (n,p) ∈ nl.blocks) : nl.prim n = some p := by
  apply Netlist.prim_of_unique nl n p hp
  rintro ⟨m,q⟩ hq hm
  change m = n at hm
  subst m
  exact block_primitive_unique nl.blocks h n q p hq hp

theorem output_primitive (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup)
    (r : Fin (outputPorts nl).size) :
    nl.prim (outputNode nl r) = some (.outport (outputPortNumber nl r)) :=
  primitive_of_mem_unique nl h _ _ (output_entry_mem nl r)

theorem output_role (nl : Netlist Node) (wf : WellFormed nl)
    (r : Fin (outputPorts nl).size) : ∃ key, outputNode nl r = .output key := by
  have hf := wf.blocks _ _ (output_entry_mem nl r)
  cases hn : outputNode nl r <;> simp_all [Fits]

/-- Public node keys occur in their original order as a sublist of block keys. -/
theorem output_keys_sublist (nl : Netlist Node) :
    List.Sublist ((outputPorts nl).toList.map Prod.fst) (nl.blocks.map Prod.fst) := by
  unfold outputPorts
  rw [List.toList_toArray]
  generalize nl.blocks = bs
  induction bs with
  | nil => exact .slnil
  | cons b bs ih =>
    rcases b with ⟨n,p⟩
    cases p <;> simp only [List.filterMap_cons, List.map_cons] <;>
      first | exact List.Sublist.cons n ih | exact List.Sublist.cons_cons n ih

theorem output_keys_nodup (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup) :
    ((outputPorts nl).toList.map Prod.fst).Nodup :=
  List.Nodup.sublist (output_keys_sublist nl) h

/-- Distinct array rows identify distinct surviving physical nodes. Port-number
values need not be consecutive and are not confused with array row indices. -/
theorem outputNode_injective (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup) :
    Function.Injective (outputNode nl) := by
  intro i j he
  have hi : i.val < ((outputPorts nl).toList.map Prod.fst).length := by simp
  have hj : j.val < ((outputPorts nl).toList.map Prod.fst).length := by simp
  have hget : ((outputPorts nl).toList.map Prod.fst)[i.val]'hi =
      ((outputPorts nl).toList.map Prod.fst)[j.val]'hj := by
    simpa [outputNode] using he
  exact Fin.ext ((output_keys_nodup nl h).eq_of_getElem_eq hi hj hget)

/-- Exact interpretation of numbered metadata in the actual primitive lookup. -/
theorem numbered_metadata (nl : Netlist Node) (h : (nl.blocks.map Prod.fst).Nodup)
    (n : Node) (port : ℕ) :
    (∃ r : Fin (outputPorts nl).size,
      outputNode nl r = n ∧ outputPortNumber nl r = port) ↔ nl.prim n = some (.outport port) := by
  constructor
  · intro hm
    exact primitive_of_mem_unique nl h n (.outport port) ((outputPorts_complete_iff nl n port).mpr hm)
  · intro hp
    exact (outputPorts_complete_iff nl n port).mp (prim_mem hp)

theorem outputPorts_empty_iff (nl : Netlist Node) :
    outputPorts nl = #[] ↔ ∀ n port, (n,.outport port) ∉ nl.blocks := by
  rw [Array.eq_empty_iff_forall_not_mem]
  constructor
  · intro h n port hm
    exact h (n,port) ((outputPorts_mem_iff nl n port).mpr hm)
  · intro h pair hm
    exact h pair.1 pair.2 ((outputPorts_mem_iff nl pair.1 pair.2).mp hm)

theorem execute_empty_interface (nl : Netlist Node) (x : ℕ → Option TV) (T : ℕ)
    (h : outputPorts nl = #[]) : execute nl x T = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  simp [execute,h]

theorem execute_empty_iff (nl : Netlist Node) (x : ℕ → Option TV) (T : ℕ) :
    execute nl x T = #[] ↔ outputPorts nl = #[] := by
  simp only [← Array.size_eq_zero_iff, execute, Array.size_ofFn]

theorem sample_empty_interface (nl : Netlist Node) (x : ℕ → Option TV) (T r t : ℕ)
    (h : outputPorts nl = #[]) : sample nl x T r t = none := by
  simp [sample,execute_empty_interface nl x T h]

theorem contract_empty_interface (nl : Netlist Node) (x : ℕ → Option TV) (T : ℕ)
    (h : outputPorts nl = #[]) : contract nl x T = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  simp [contract,h]

end Casper.Blocks.DelayTree.Resolved
