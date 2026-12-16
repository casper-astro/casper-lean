/- Actual order-two source ROM read, including startup and current-input gating. -/
import CasperLean.Blocks.ReorderRunOrder2Address

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

/-- The source table values agree with the selected HW permutation on valid addresses. -/
def RdoMapMatches {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) : Prop :=
  ∀ i : Fin N, (map.map Int.toNat).getD i.val 0=(c.map i).val

private theorem rdoRom_comb (tbl : List ℕ) (ty : Ty) (L : ℕ)
    (ps : List (String × String)) (v : TV) :
    (Prim.romLoop tbl ty L ps).evalComb [v] =
      some ⟨ty,tbl.getD (v.bits % tbl.length) 0⟩ := by rfl

private theorem rdoRom_value (ins : Array (Array (Option TV))) (T t L : ℕ) (tbl : List ℕ)
    (ty tyIn : Ty) (ps : List (String × String)) (src : Array (Option TV))
    (x : ℕ → ℕ) (hx : ∀u≤T, src[u]?.getD none=some ⟨tyIn,x u⟩)
    (ht : t≤T) :
    ((runBlockStreams ins T (.romLoop tbl ty L ps) [src])[0]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 (fun u => tbl.getD (x u % tbl.length) 0) t⟩ := by
  by_cases hz : L=0
  · subst L
    simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
      hx t ht,rdoRom_comb,delayed]
  · by_cases hl : L≤t
    · simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
        hx t ht,hx (t-L) (by omega),rdoRom_comb,delayed,hz,hl]
    · simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
        hx t ht,rdoRom_comb,delayed,hz,hl]

theorem rdoMap1_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (hmap : RdoMapMatches c map)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (t : ℕ) (ht : t≤T) :
    (rdoMap1 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},
        delayed ml 0 (fun u => (c.map (c.cnt u)).val) t⟩ := by
  have hx (u : ℕ) (hu : u≤T) :
      (rdoSlice2 map ml bl fl bramMap ins T)[u]?.getD none =
        some ⟨{w:=Nat.log2 (map.length-1)+1},(c.cnt u).val⟩ :=
    reorderO2Slice2_hw c map hLen hpow hv ml bl fl bramMap ins T hs he u hu
  have hget (u : ℕ) : (map.map Int.toNat).getD ((c.cnt u).val %
      (map.map Int.toNat).length) 0=(c.map (c.cnt u)).val := by
    simp only [List.length_map,hLen,Nat.mod_eq_of_lt (c.cnt u).isLt]
    exact hmap (c.cnt u)
  rw [rdoMap1_stream]
  change (((runBlockStreams ins T
    (.romLoop (map.map Int.toNat) {w:=Nat.log2 (map.length-1)+1} ml
      [("depth",toString map.length),("initVector",mat2str map),
        ("latency",toString ml),("arith_type","Unsigned"),
        ("n_bits",toString (Nat.log2 (map.length-1)+1)),("bin_pt","0"),
        ("distributed_mem",if bramMap then "Block RAM" else "Distributed memory")])
    [rdoSlice2 map ml bl fl bramMap ins T])[0]?.bind (·[t]?)).getD none) = _
  have hr := rdoRom_value ins T t ml (map.map Int.toNat)
    {w:=Nat.log2 (map.length-1)+1} {w:=Nat.log2 (map.length-1)+1}
    [("depth",toString map.length),("initVector",mat2str map),
      ("latency",toString ml),("arith_type","Unsigned"),
      ("n_bits",toString (Nat.log2 (map.length-1)+1)),("bin_pt","0"),
      ("distributed_mem",if bramMap then "Block RAM" else "Distributed memory")]
    (rdoSlice2 map ml bl fl bramMap ins T) (fun u => (c.cnt u).val) hx ht
  have hf : (fun u => (map.map Int.toNat).getD ((c.cnt u).val %
      (map.map Int.toNat).length) 0) = (fun u => (c.map (c.cnt u)).val) :=
    funext hget
  simpa only [hf] using hr

end Casper.Blocks
