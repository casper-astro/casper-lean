/- Source order-two low address and bank-selector slices refine the HW state. -/
import CasperLean.Blocks.ReorderRunOrder2Slices

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

theorem reorderO2Slice2_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    (rdoSlice2 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.cnt t).val⟩ := by
  rw [rdoSlice2_value map ml bl fl bramMap ins T c.sync c.en hs he t ht,
    rdoPhase_hw c map hLen hpow hv t]
  have hp : 2^(Nat.log2 (map.length-1)+1)=N := by simpa [hLen] using hpow
  rw [hp,c.ctr2_eq]
  have hc := (c.cnt t).isLt
  cases c.sel t <;> simp [Nat.mod_eq_of_lt hc]

theorem reorderO2Slice1_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    (rdoSlice1 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=1},if c.sel t then 1 else 0⟩ := by
  rw [rdoSlice1_value map ml bl fl bramMap ins T c.sync c.en hs he t ht,
    rdoPhase_hw c map hLen hpow hv t]
  have hp : 2^(Nat.log2 (map.length-1)+1)=N := by simpa [hLen] using hpow
  rw [hp,c.ctr2_eq]
  have hc := (c.cnt t).isLt
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  cases c.sel t <;> simp [Nat.div_eq_of_lt hc]
  rw [Nat.add_div_left _ hN, Nat.div_eq_of_lt hc]

end Casper.Blocks
