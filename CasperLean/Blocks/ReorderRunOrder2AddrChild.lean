/- The source one-copy address replicator and equal-field splitter. -/
import CasperLean.Blocks.ReorderRunOrder2MuxHW
import CasperLean.Blocks.BusReplicateRunProofs
import CasperLean.Blocks.BusExpandEqualRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

theorem rdoAddrRep_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoAddrRep map ml bl fl bramMap ins T =
      reorderO2First T (Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩)
        #[rdoMux map ml bl fl bramMap ins T] T) := by
  simp [rdoAddrRep,rdoMux,rdoTableAt,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw,runBlockStreams]

theorem rdoAddrExpand_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoAddrExpand map ml bl fl bramMap ins T =
      reorderO2First T (Netlist.sem 64
        (busExpand ⟨true,1,[Nat.log2 (map.length-1)+1],[0],[0]⟩)
        #[rdoAddrRep map ml bl fl bramMap ins T] T) := by
  simp [rdoAddrExpand,rdoAddrRep,rdoTableAt,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw,runBlockStreams]

theorem rdoAddrRep_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (hmap : RdoMapMatches c map)
    (ml bl fl : ℕ) (hml : ml=c.ml) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoAddrRep map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.o2Mux t).val⟩ := by
  rw [rdoAddrRep_stream,reorderO2First,run_sample_default]
  apply busReplicate_one_sem_value false 64 T t
    #[rdoMux map ml bl fl bramMap ins T]
    ⟨{w:=Nat.log2 (map.length-1)+1},(c.o2Mux t).val⟩ ht
  simpa using reorderO2Mux_hw c map hLen hpow hv hmap ml bl fl hml bramMap ins T t hs he ht

theorem rdoAddrExpand_hw {N : ℕ} [NeZero N] (c : Reorder.HW.Cfg N 1 ℕ)
    (map : List ℤ) (hLen : map.length=N)
    (hpow : 2^(Nat.log2 (map.length-1)+1)=map.length) (hv : c.v=.stock)
    (hmap : RdoMapMatches c map) (hrep : c.rep=0)
    (ml bl fl : ℕ) (hml : ml=c.ml) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ)
    (hs : ∀ u≤T, (ins[0]?.bind (·[u]?)).getD none=some (syncTV (c.sync u)))
    (he : ∀ u≤T, (ins[1]?.bind (·[u]?)).getD none=some (syncTV (c.en u)))
    (ht : t≤T) :
    (rdoAddrExpand map ml bl fl bramMap ins T)[t]?.getD none =
      some ⟨{w:=Nat.log2 (map.length-1)+1},(c.o2Addr t).val⟩ := by
  rw [rdoAddrExpand_stream,reorderO2First,run_sample_default]
  let w := Nat.log2 (map.length-1)+1
  have hM := rdoAddrRep_hw c map hLen hpow hv hmap ml bl fl hml bramMap ins T t hs he ht
  have h := busExpandEqual_sem_value 1 w 0 false (by omega) (by dsimp [w]; omega)
    (by omega) 0 64 T t (by omega) ht
    #[rdoAddrRep map ml bl fl bramMap ins T] ⟨{w:=w},(c.o2Mux t).val⟩
    (by simp [w]) (by simpa [run_sample_default] using hM)
  have hp : 2^w=N := by simpa [w,hLen] using hpow
  have hbits : (c.o2Mux t).val % 2^w=(c.o2Mux t).val := by
    rw [hp]
    exact Nat.mod_eq_of_lt (c.o2Mux t).isLt
  have haddr : c.o2Addr t=c.o2Mux t := by simp [Reorder.HW.Cfg.o2Addr,hrep,Reorder.HW.dly]
  simpa [w,field,hbits,haddr] using h

end Casper.Blocks
