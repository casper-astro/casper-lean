/- Original source order and compiled drivers for enabled bus_delay. -/
import CasperLean.Blocks.BusDelayEnabledComplexProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def bdeRunNodes (ws : List ℕ) (m : Bool) : List BusDelayV :=
  [.din,.en] ++ (if m then [.misci] else []) ++ [.dinExpand,.enExpand] ++
    (List.range ws.length).map (fun i => .del (i+1)) ++
    (if m then [.dmisc] else []) ++ [.doutCompress,.dout] ++ (if m then [.misco] else [])

def bdeRunPrim (ws : List ℕ) (L : ℕ) (r : Bool) : BusDelayV → Prim
  | .din => .inport 1 | .en => .inport 2 | .misci => .inport 3
  | .dinExpand => debusPrim (ws.map (fun w => (w : ℤ))) (List.replicate ws.length 0)
      (List.replicate ws.length 0) bracketNum
  | .enExpand => .lib "casper_library_flow_control/bus_expand"
      [("mode","divisions of equal size"),("outputNum",toString ws.length),
       ("outputWidth","1"),("outputBinaryPt","0"),("outputArithmeticType","2")]
      1 ws.length (Netlist.sem 64 (busExpand ⟨true,ws.length,[1],[0],[2]⟩))
  | .del _ => .lib "xbsIndex_r4/Delay" [("latency",toString L),("en","on"),
      ("reg_retiming",Prim.onOff r)] 2 1 (delayEnLSem L)
  | .dmisc => .delay L true | .doutCompress => bussifyPrim ws.length
  | .dout => .outport 1 | .misco => .outport 2

def bdeRunDeps (ws : List ℕ) : BusDelayV → List (BusDelayV × ℕ)
  | .dinExpand => [(.din,1)] | .enExpand => [(.en,1)]
  | .del k => [(.dinExpand,k),(.enExpand,k)]
  | .dmisc => [(.misci,1)]
  | .doutCompress => (List.range ws.length).map (fun i => (.del (i+1),1))
  | .dout => [(.doutCompress,1)] | .misco => [(.dmisc,1)]
  | _ => []

def bdeRunIndex (ws : List ℕ) (m : Bool) : BusDelayV → ℕ :=
  let e := if m then 1 else 0
  fun k => match k with
  | .din => 0 | .en => 1 | .misci => 2 | .dinExpand => 2+e | .enExpand => 3+e
  | .del k => 4+e+(k-1) | .dmisc => 4+e+ws.length
  | .doutCompress => 4+2*e+ws.length | .dout => 5+2*e+ws.length
  | .misco => 6+2*e+ws.length

theorem bdeRun_blocks (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).blocks =
      (bdeRunNodes ws m).map (fun k => (k,bdeRunPrim ws L r k)) := by
  cases m <;> simp [busDelayEnabledDrawing,bdeRunNodes,bdeRunPrim,
    busDelayEnabledSplit_eq,busDelayEnabledEnSplit_eq,busDelayEnabledDelay_eq,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def]

theorem bdeRun_length (ws : List ℕ) (m : Bool) :
    (bdeRunNodes ws m).length=6+3*(if m then 1 else 0)+ws.length := by
  cases m <;> simp [bdeRunNodes] <;> omega

theorem bdeRun_nodup (ws : List ℕ) (m : Bool) : (bdeRunNodes ws m).Nodup := by
  have hi : Function.Injective (fun i : ℕ => BusDelayV.del (i+1)) := by
    intro i j h; have := BusDelayV.del.inj h; omega
  have hn := List.Nodup.map hi (List.nodup_range (n:=ws.length))
  cases m <;> simp [bdeRunNodes,List.nodup_append,hn]

theorem bdeRun_index_get (ws : List ℕ) (m : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) : (bdeRunNodes ws m)[bdeRunIndex ws m k]?=some k := by
  cases m <;> cases k <;> simp_all [bdeRunNodes,bdeRunIndex]
  all_goals first
    | (obtain ⟨i,hi,rfl⟩ := hk; rw [Nat.add_comm]; simp [List.getElem?_append,hi])
    | (rw [Nat.add_comm]; simp)

theorem bdeRun_node_index (ws : List ℕ) (m : Bool) (i : ℕ)
    (hi : i<(bdeRunNodes ws m).length) : bdeRunIndex ws m (bdeRunNodes ws m)[i]=i := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp
    (bdeRun_index_get ws m (bdeRunNodes ws m)[i] (List.getElem_mem hi))
  exact (bdeRun_nodup ws m).getElem_inj_iff.mp he

theorem bdeRun_before (ws : List ℕ) (m : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) (d : BusDelayV × ℕ) (hd : d∈bdeRunDeps ws k) :
    d.1∈bdeRunNodes ws m ∧ bdeRunIndex ws m d.1<bdeRunIndex ws m k := by
  cases m <;> cases k <;> simp [bdeRunNodes,bdeRunDeps,List.mem_map,List.mem_range] at hk hd
  all_goals first
    | (obtain ⟨i,hi,rfl⟩ := hd; constructor
       · simp [bdeRunNodes,List.mem_map,List.mem_range,hi]
       · simp [bdeRunIndex]; omega)
    | (rcases hd with rfl | rfl <;> simp [bdeRunNodes,bdeRunIndex] <;> omega)

theorem bdeRun_arity (ws : List ℕ) (L : ℕ) (r : Bool) (k : BusDelayV) :
    (bdeRunDeps ws k).length=(bdeRunPrim ws L r k).arity := by
  cases k <;> simp [bdeRunDeps,bdeRunPrim,Prim.arity,debusPrim,bussifyPrim]

private theorem wire_spec (ws : List ℕ) (L : ℕ) (m r : Bool) (w : Wire BusDelayV)
    (hw : w∈(busDelayEnabledDrawing ws L m r).wires) :
    (bdeRunDeps ws w.dst)[w.dp-1]?=some (w.src,w.sp) := by
  cases m <;> simp [busDelayEnabledDrawing,List.mem_map,List.mem_range] at hw
  all_goals rcases hw with rfl | rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | h
  all_goals try simp [bdeRunDeps]
  · rcases h with ⟨i,hi,rfl⟩ | rfl <;> simp_all
  · rcases h with rfl | rfl | ⟨i,hi,rfl⟩ | rfl <;> simp_all

private theorem wire_mem (ws : List ℕ) (L : ℕ) (m r : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) (j : ℕ) (hj : j<(bdeRunDeps ws k).length) :
    let d := (bdeRunDeps ws k)[j]
    Wire.mk d.1 d.2 k (j+1) ∈ (busDelayEnabledDrawing ws L m r).wires := by
  cases m <;> cases k <;> simp [bdeRunNodes,bdeRunDeps] at hk hj
  all_goals simp [bdeRunDeps,busDelayEnabledDrawing,List.mem_map,List.mem_range]
  all_goals first
    | (obtain ⟨i,hi,rfl⟩ := hk; rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> simp [hi])
    | omega

theorem bdeRun_driver (ws : List ℕ) (L : ℕ) (m r : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) (j : ℕ) (hj : j<(bdeRunDeps ws k).length) :
    (busDelayEnabledDrawing ws L m r).driver k (j+1)=some (bdeRunDeps ws k)[j] := by
  apply Netlist.driver_of_unique _ _ _ _ _ (wire_mem ws L m r k hk j hj)
  intro w hw hd hp
  have h := wire_spec ws L m r w hw
  rw [hd,hp] at h
  simpa [List.getElem?_eq_getElem hj] using h.symm

theorem bdeRun_get (ws : List ℕ) (L : ℕ) (m r : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) :
    (busDelayEnabledDrawing ws L m r).blocks[bdeRunIndex ws m k]?=
      some (k,bdeRunPrim ws L r k) := by
  simp [bdeRun_blocks,bdeRun_index_get ws m k hk]

theorem bdeRun_find (ws : List ℕ) (L : ℕ) (m r : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) :
    (busDelayEnabledDrawing ws L m r).blocks.toArray.findIdx? (fun b => b.1=k)=
      some (bdeRunIndex ws m k) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (bdeRun_get ws L m r k hk)
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,?_,?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hm
    have hjn : j<(bdeRunNodes ws m).length := by rw [bdeRun_blocks] at hi; simp only [List.length_map] at hi; omega
    have heq : (bdeRunNodes ws m)[j]=k := by simpa [bdeRun_blocks] using hm
    have hh := bdeRun_node_index ws m j hjn
    rw [heq] at hh
    omega

theorem bdeRun_runPrim (ws : List ℕ) (L : ℕ) (m r : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) :
    runPrim (busDelayEnabledDrawing ws L m r) (bdeRunIndex ws m k)=bdeRunPrim ws L r k := by
  simp [runPrim,bdeRun_get ws L m r k hk]

theorem bdeRun_runDrivers (ws : List ℕ) (L : ℕ) (m r : Bool) (k : BusDelayV)
    (hk : k∈bdeRunNodes ws m) :
    (runDrivers (busDelayEnabledDrawing ws L m r))[bdeRunIndex ws m k]?=
      some ((bdeRunDeps ws k).toArray.map fun d => some (bdeRunIndex ws m d.1,d.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,bdeRun_get ws L m r k hk,Option.map_some]
  congr 1
  apply Array.ext
  · simpa using (bdeRun_arity ws L r k).symm
  · intro j hj hj'
    have hjd : j<(bdeRunDeps ws k).length := by simpa using hj'
    have hmem := (bdeRun_before ws m k hk (bdeRunDeps ws k)[j] (List.getElem_mem hjd)).1
    have hf : (busDelayEnabledDrawing ws L m r).blocks.findIdx?
        (fun b => b.1=(bdeRunDeps ws k)[j].1)=some (bdeRunIndex ws m (bdeRunDeps ws k)[j].1) := by
      simpa using bdeRun_find ws L m r _ hmem
    simp [bdeRun_driver ws L m r k hk j hjd,hf]

end Casper.Blocks
