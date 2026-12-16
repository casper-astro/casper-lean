/- Exact startup and initial-map reads of the source writable map RAM. -/
import CasperLean.Blocks.ReorderCurrentMapInit
import CasperLean.Blocks.ReorderBusDpramTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Both current-map output registers start at zero, independently of all
input samples and of the stored saturated image. -/
theorem reorderCurrentMapSem_startup (w ml T q t : ℕ)
    (ins : Array (Array (Option TV))) (hq : q < 2) (ht : t ≤ T) (hl : t < ml) :
    ((busDpramSem (reorderCm0 (2^w)) {w:=w} ml (1+ml+1) ins T)[q]?.bind
      (·[t]?)).getD none = some ⟨{w:=w},0⟩ := by
  rw [busDpramSem_sample _ _ _ _ _ _ _ _ hq ht]
  simp [reorderDpramOutput,hl]

/-- Before a delayed write can change memory, port B reads the literal
saturated source image. A's three inputs may be absent or change type. -/
theorem reorderCurrentMapSem_readB_early (w ml T t : ℕ)
    (ins : Array (Array (Option TV))) (b : TV) (ht : t ≤ T) (hl : ml ≤ t)
    (hearly : t-ml ≤ 1+ml+1)
    (hb : reorderDpramInput ins 3 (t-ml) = some b) :
    ((busDpramSem (reorderCm0 (2^w)) {w:=w} ml (1+ml+1) ins T)[1]?.bind
      (·[t]?)).getD none =
      some ⟨{w:=w},min (b.bits % 2^w) (2^w / 2 - 1)⟩ := by
  rw [busDpramSem_sample _ _ _ _ _ _ _ _ (by omega) ht]
  simp only [reorderDpramOutput,show ¬ t < ml by omega,↓reduceIte,
    show ¬ (1:ℕ) = 0 by omega,reorderDpramReadB,reorderDpramReadBFrom]
  rw [reorderDpramMemory_fan_startup _ _ _ _ _ hearly,hb]
  have hm : b.bits % 2^w < 2^w := Nat.mod_lt _ (by positivity)
  simp [reorderCm0,Array.getD_eq_getD_getElem?,hm]

/-- A missing B address remains missing after the read latency, even while
the output registers previously supplied their startup zeros. -/
theorem reorderCurrentMapSem_readB_missing (w ml T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) (hl : ml ≤ t)
    (hb : reorderDpramInput ins 3 (t-ml) = none) :
    ((busDpramSem (reorderCm0 (2^w)) {w:=w} ml (1+ml+1) ins T)[1]?.bind
      (·[t]?)).getD none = none := by
  rw [busDpramSem_sample _ _ _ _ _ _ _ _ (by omega) ht]
  simp [reorderDpramOutput,show ¬ t < ml by omega,reorderDpramReadB,
    reorderDpramReadBFrom,hb]

/-- The same early physical RAM read in the finite-address model used by
the in-place correctness and hazard theorems. -/
theorem reorderCurrentMapSem_readB_genCm0 (w ml T t : ℕ)
    (ins : Array (Array (Option TV))) (aty : Ty) (a : Fin (2^w))
    (ht : t ≤ T) (hl : ml ≤ t) (hearly : t-ml ≤ 1+ml+1)
    (hb : reorderDpramInput ins 3 (t-ml) = some ⟨aty,a.val⟩) :
    ((busDpramSem (reorderCm0 (2^w)) {w:=w} ml (1+ml+1) ins T)[1]?.bind
      (·[t]?)).getD none = some ⟨{w:=w},(Reorder.HW.genCm0 (2^w) a).val⟩ := by
  rw [reorderCurrentMapSem_readB_early w ml T t ins ⟨aty,a.val⟩ ht hl hearly hb]
  simp [Reorder.HW.genCm0,Nat.mod_eq_of_lt a.isLt]

end Casper.Blocks
