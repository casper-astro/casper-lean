/- Finite-prefix values of the real order-two selector, ROM, and address mux. -/
import CasperLean.Blocks.ReorderRunOrder2Rom
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

theorem rdoDelay_value (ins : Array (Array (Option TV))) (T L : ℕ)
    (src : Array (Option TV)) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ u≤T, src[u]?.getD none=some ⟨ty,x u⟩)
    (t : ℕ) (ht : t≤T) :
    (reorderO2First T (runBlockStreams ins T (.delay L true) [src]))[t]?.getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [reorderO2First,run_sample_default]
  by_cases hl : L≤t
  · simp [runBlockStreams,show t<T+1 by omega,hx t ht,hx (t-L) (by omega),delayed,hl]
  · simp [runBlockStreams,show t<T+1 by omega,hx t ht,delayed,hl]

theorem rdoDelaySel_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoDelaySel map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=1},delayed ml 0 (fun u => if c.sel u then 1 else 0) t⟩ := by
  rw [rdoDelaySel_stream]
  exact rdoDelay_value ins T ml _ {w:=1} _
    (fun u hu => reorderO2Slice1_hw c map hLen hpow hv ml bl fl bramMap ins T hs he u hu) t ht

theorem rdoDelayD0_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoDelayD0 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},delayed ml 0 (fun u => (c.cnt u).val) t⟩ := by
  rw [rdoDelayD0_stream]
  exact rdoDelay_value ins T ml _ {w:=Nat.log2 (map.length-1)+1} _
    (fun u hu => reorderO2Slice2_hw c map hLen hpow hv ml bl fl bramMap ins T hs he u hu) t ht

theorem rdoDelayMap1_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (hmap : RdoMapMatches c map)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoDelayMap1 map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},
        delayed ml 0 (fun u => (c.map (c.cnt u)).val) t⟩ := by
  rw [rdoDelayMap1_stream]
  have h := rdoDelay_value ins T 0 (rdoMap1 map ml bl fl bramMap ins T)
    {w:=Nat.log2 (map.length-1)+1}
    (delayed ml 0 (fun u => (c.map (c.cnt u)).val))
    (fun u hu => rdoMap1_hw c map hLen hpow hv hmap ml bl fl bramMap ins T hs he u hu)
    t ht
  simpa [delayed] using h

def rdoSelectorBits {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ) (ml t : ℕ) : ℕ :=
  delayed ml 0 (fun u => if c.sel u then 1 else 0) t

theorem rdoSelectorBits_lt {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ) (ml t : ℕ) :
    rdoSelectorBits c ml t<2 := by
  by_cases h : ml≤t
  · simp [rdoSelectorBits,delayed,h]
    cases c.sel (t-ml) <;> decide
  · simp [rdoSelectorBits,delayed,h]

def rdoMuxBits {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ) (ml t : ℕ) : ℕ :=
  delayed 1 0 (fun u => if rdoSelectorBits c ml u=0 then
    delayed ml 0 (fun v => (c.cnt v).val) u
    else delayed ml 0 (fun v => (c.map (c.cnt v)).val) u) t

private theorem rdoMux_comb (ty : Ty) (sel x y : ℕ) (hsel : sel<2) :
    (Prim.mux 2 1).evalComb [⟨{w:=1},sel⟩,⟨ty,x⟩,⟨ty,y⟩] =
      some ⟨ty,if sel=0 then x else y⟩ := by
  interval_cases sel <;> simp [Prim.evalComb]

theorem rdoMux_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (hmap : RdoMapMatches c map)
    (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoMux map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},rdoMuxBits c ml t⟩ := by
  rw [rdoMux_stream,reorderO2First,run_sample_default]
  unfold rdoMuxBits
  apply run_comb_delayed ins T (.mux 2 1) _ rfl rfl (by intro n hn; cases hn)
    (fun u => [⟨{w:=1},rdoSelectorBits c ml u⟩,
      ⟨{w:=Nat.log2 (map.length-1)+1},delayed ml 0 (fun v => (c.cnt v).val) u⟩,
      ⟨{w:=Nat.log2 (map.length-1)+1},delayed ml 0 (fun v => (c.map (c.cnt v)).val) u⟩])
    {w:=Nat.log2 (map.length-1)+1}
    (fun u => if rdoSelectorBits c ml u=0 then
      delayed ml 0 (fun v => (c.cnt v).val) u
      else delayed ml 0 (fun v => (c.map (c.cnt v)).val) u)
    (by
      intro u hu
      simp [rdoDelaySel_hw c map hLen hpow hv ml bl fl bramMap ins T u hs he hu,
        rdoDelayD0_hw c map hLen hpow hv ml bl fl bramMap ins T u hs he hu,
        rdoDelayMap1_hw c map hLen hpow hv hmap ml bl fl bramMap ins T u hs he hu,
        rdoSelectorBits])
    (by intro u hu; exact rdoMux_comb _ _ _ _ (rdoSelectorBits_lt c ml u)) t ht

end Casper.Blocks
