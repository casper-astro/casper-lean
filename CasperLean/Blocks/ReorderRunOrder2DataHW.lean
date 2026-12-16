/- The original order-two initialized RAM and physical data output. -/
import CasperLean.Blocks.ReorderRunOrder2InitMemHW
import CasperLean.Blocks.ReorderRunOrder2Write
import CasperLean.Blocks.ReorderRunOrder2Proofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rdoBufInputs (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[rdoAddrExpand map ml bl fl bramMap ins T,
    rdoDin map ml bl fl bramMap ins T,
    rdoWe map ml bl fl bramMap ins T]

theorem rdoBuf_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoTableAt map ml bl fl bramMap ins T 23 =
      reorderO2First T (spramInitSem (2^(Nat.log2 (map.length-1)+1))
        (bl+fl) (spramDefaultInit (2^(Nat.log2 (map.length-1)+1)))
        (rdoBufInputs map ml bl fl bramMap ins T) T) := by
  simp [rdoTableAt,rdoBufInputs,rdoAddrExpand,rdoDin,rdoWe,
    reorderO2Table,reorderO2First,runPrim,reorderSyncO2Raw,runBlockStreams]

private theorem rdoBuf_addr {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (hv : c.v=.stock) (hmap : RdoMapMatches c map) (hrep : c.rep=0)
    (ml bl fl : ℕ) (hml : ml=c.ml) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T s : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : s≤T) :
    spramInput (rdoBufInputs map ml bl fl bramMap ins T) 0 s =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.o2Addr s).val⟩ := by
  simpa [rdoBufInputs,spramInput_eq_sample] using
    rdoAddrExpand_hw c map hLen hpow hv hmap hrep ml bl fl hml bramMap ins T s hs he ht

private theorem rdoBuf_data {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hml : ml=c.ml) (hrep : c.rep=0) (hz : c.z=0)
    (ins : Array (Array (Option TV))) (T s : ℕ) (ty : Ty)
    (hd : ∀ u≤T, (ins[2]?.bind (·[u]?)).getD none=some ⟨ty,c.din 0 u⟩)
    (ht : s≤T) :
    spramInput (rdoBufInputs map ml bl fl bramMap ins T) 1 s =
      some ⟨ty,c.o2Din 0 s⟩ := by
  have h := rdoDin_value map ml bl fl bramMap ins T ty (c.din 0) hd s ht
  have heq : c.o2Din 0 s=delayed (ml+1) 0 (c.din 0) s := by
    simp [Reorder.HW.Cfg.o2Din,Reorder.HW.Cfg.o2P,hml,hrep,hz,
      Reorder.HW.dly,delayed]
  simpa [rdoBufInputs,spramInput_eq_sample,heq] using h

private theorem rdoBuf_we {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hml : ml=c.ml) (hrep : c.rep=0)
    (ins : Array (Array (Option TV))) (T s : ℕ)
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : s≤T) :
    spramInput (rdoBufInputs map ml bl fl bramMap ins T) 2 s =
      some ⟨{w:=1,bool:=true},reorderBit (c.o2We s)⟩ := by
  have h := rdoWe_value map ml bl fl bramMap ins T c.en he s ht
  have heq : c.o2We s=Reorder.HW.dly (ml+1) false c.en s := by
    simp [Reorder.HW.Cfg.o2We,hml,hrep,Reorder.HW.dly]
  simpa [rdoBufInputs,spramInput_eq_sample,syncTV,reorderBit,heq] using h

theorem rdoBuf_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (hv : c.v=.stock) (hmap : RdoMapMatches c map)
    (hrep : c.rep=0) (hz : c.z=0) (hnb : c.nbits0=true)
    (ml bl fl : ℕ) (hml : ml=c.ml) (hbl : bl=c.bl) (hfl : fl=c.fl)
    (bramMap : Bool) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ty : Ty)
    (hinit : ∀ a : Fin N, (spramDefaultInit N ty).getD a.val 0=c.ram0 a)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (hd : ∀ u≤T, (ins[2]?.bind (·[u]?)).getD none=some ⟨ty,c.din 0 u⟩)
    (ht : t≤T) :
    (rdoTableAt map ml bl fl bramMap ins T 23)[t]?.getD none =
      some ⟨ty,c.o2Dout 0 t⟩ := by
  rw [rdoBuf_stream,reorderO2First,run_sample_default]
  have hN : 2^(Nat.log2 (map.length-1)+1)=N := hpow.trans hLen
  have hr := spramInitSem_hw (N:=N) (spramDefaultInit N)
    (rdoBufInputs map ml bl fl bramMap ins T) T (bl+fl) t ty
    {w:=Nat.log2 (map.length-1)+1} {w:=1,bool:=true}
    c.ram0 c.o2Addr (c.o2Din 0) c.o2We hinit
    (fun s hs' => rdoBuf_addr c map hLen hpow hv hmap hrep ml bl fl hml bramMap ins T s hs he hs')
    (fun s hs' => rdoBuf_data c map ml bl fl bramMap hml hrep hz ins T s ty hd hs')
    (fun s hs' => rdoBuf_we c map ml bl fl bramMap hml hrep ins T s he hs') ht
  simpa [hN,hbl,hfl,Reorder.HW.Cfg.o2Dout,Reorder.HW.Cfg.bufRam,hnb,hz] using hr

theorem rdoPhysicalData_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderO2Outputs map ml bl fl bramMap ins T)[2]? =
      some (rdoTableAt map ml bl fl bramMap ins T 23) := by
  simp [reorderO2Outputs,rdoTableAt,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw,runBlockStreams]

theorem reorderSyncO2_data_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N) (hN : 2 ≤ map.length)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length)
    (horder : computeOrder (map.map Int.toNat)=some 2)
    (hv : c.v=.stock) (hmap : RdoMapMatches c map)
    (hrep : c.rep=0) (hz : c.z=0) (hnb : c.nbits0=true)
    (ml bl fl : ℕ) (hml : ml=c.ml) (hbl : bl=c.bl) (hfl : fl=c.fl)
    (bramMap : Bool) (fuel : ℕ) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ty : Ty)
    (hinit : ∀ a : Fin N, (spramDefaultInit N ty).getD a.val 0=c.ram0 a)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (hd : ∀ u≤T, (ins[2]?.bind (·[u]?)).getD none=some ⟨ty,c.din 0 u⟩)
    (ht : t≤T) :
    (((Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T)[2]?).bind
      (·[t]?)).getD none = some ⟨ty,c.o2Dout 0 t⟩ := by
  rw [reorderSyncO2_sem map ml bl fl bramMap hN hpow horder,
    rdoPhysicalData_stream]
  simpa [Option.bind_some] using
    rdoBuf_hw c map hLen hpow hv hmap hrep hz hnb ml bl fl hml hbl hfl bramMap ins T t ty
      hinit hs he hd ht

end Casper.Blocks
