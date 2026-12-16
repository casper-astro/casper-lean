/- Cleanup and branch equations for the actual hierarchical complex_conj drawing. -/
import CasperLean.Blocks.ComplexConj
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

/-- Every drawn port has a driver, so cleanup preserves the nonempty drawing. -/
theorem complexConjRaw_clean (p : ComplexConjP) (o : ℤ) :
    (complexConjRaw p o).clean = complexConjRaw p o := by
  apply Netlist.clean_eq_self
  · intro blk prim hb j hj
    simp only [complexConjRaw,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h <;> cases h
    all_goals simp only [complexConjMunge,complexConjSplit,complexConjNegate,
      complexConjJoin,Prim.arity] at hj
    all_goals have hj2 : j < 2 := by omega
    all_goals interval_cases j <;> simp [complexConjRaw,Netlist.driver] at *
  · intro blk prim hb
    simp only [complexConjRaw,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h | h | h | h | h | h <;> cases h <;>
      simp [complexConjRaw]

/-- Generator equation for the source's Wrap branch. -/
theorem complexConj_generate_wrap (p : ComplexConjP) (hn : 0 < p.nInputs)
    (ho : p.overflow = "Wrap") : complexConj p = .ok (complexConjRaw p 0) := by
  simp [complexConj,hn.ne',ho,complexConjRaw_clean]
  rfl

/-- Generator equation for the source's Saturate branch. -/
theorem complexConj_generate_saturate (p : ComplexConjP) (hn : 0 < p.nInputs)
    (ho : p.overflow = "Saturate") : complexConj p = .ok (complexConjRaw p 1) := by
  simp [complexConj,hn.ne',ho,complexConjRaw_clean]
  rfl

/-- The initializer also passes code 2 for Flag as error; the existing nested
bus_negate model does not implement that child's error behavior. -/
theorem complexConj_generate_flag (p : ComplexConjP) (hn : 0 < p.nInputs)
    (ho : p.overflow = "Flag as error") : complexConj p = .ok (complexConjRaw p 2) := by
  simp [complexConj,hn.ne',ho,complexConjRaw_clean]
  rfl

end Casper.Blocks
