/- The original registered address mux has the HW model's exact selection. -/
import CasperLean.Blocks.ReorderRunOrder2AddressValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

private theorem rdoSelectorBool {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (ml t : ℕ) :
    rdoSelectorBits c ml t = if Reorder.HW.dly ml false c.sel t then 1 else 0 := by
  by_cases h : ml≤t
  · simp [rdoSelectorBits,delayed,Reorder.HW.dly,h]
  · simp [rdoSelectorBits,delayed,Reorder.HW.dly,h]

private theorem rdoFinDly {N : ℕ} [NeZero N] (L t : ℕ) (f : ℕ → Fin N) :
    (Reorder.HW.dly L 0 f t).val = delayed L 0 (fun u => (f u).val) t := by
  by_cases h : L≤t
  · simp [Reorder.HW.dly,delayed,h]
  · simp [Reorder.HW.dly,delayed,h]

theorem rdoMuxBits_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (t : ℕ) : rdoMuxBits c c.ml t=(c.o2Mux t).val := by
  have hlocal (u : ℕ) :
      (if rdoSelectorBits c c.ml u=0 then
        delayed c.ml 0 (fun v => (c.cnt v).val) u
        else delayed c.ml 0 (fun v => (c.map (c.cnt v)).val) u) =
      ((if Reorder.HW.dly c.ml false c.sel u then
        Reorder.HW.dly c.ml 0 (fun v => c.map (c.cnt v)) u
        else Reorder.HW.dly c.ml 0 c.cnt u) : Fin N).val := by
    rw [rdoSelectorBool c c.ml u,← rdoFinDly c.ml u c.cnt,
      ← rdoFinDly c.ml u (fun v => c.map (c.cnt v))]
    cases Reorder.HW.dly c.ml false c.sel u <;> rfl
  calc
    rdoMuxBits c c.ml t = delayed 1 0 (fun u =>
      ((if Reorder.HW.dly c.ml false c.sel u then
        Reorder.HW.dly c.ml 0 (fun v => c.map (c.cnt v)) u
        else Reorder.HW.dly c.ml 0 c.cnt u) : Fin N).val) t := by
      unfold rdoMuxBits
      congr 1
      funext u
      exact hlocal u
    _ = (c.o2Mux t).val := by
      symm
      exact rdoFinDly 1 t (fun u => if Reorder.HW.dly c.ml false c.sel u then
        Reorder.HW.dly c.ml 0 (fun v => c.map (c.cnt v)) u
        else Reorder.HW.dly c.ml 0 c.cnt u)

/-- The actual source mux output is the unreplicated HW address word. -/
theorem reorderO2Mux_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (hmap : RdoMapMatches c map)
    (ml bl fl : ℕ) (hml : ml=c.ml) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoMux map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.o2Mux t).val⟩ := by
  rw [hml,rdoMux_hw c map hLen hpow hv hmap c.ml bl fl bramMap ins T t hs he ht,
    rdoMuxBits_hw]

end Casper.Blocks
