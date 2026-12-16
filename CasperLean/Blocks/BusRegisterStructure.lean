import CasperLean.Blocks.BusRegister
-- Reuse the equation lemmas realized there instead of serializing duplicates.
import CasperLean.Blocks.BusRegisterChildren

namespace Casper.Blocks.BusRegister
open Casper.HW Casper.HW.Netlist

theorem nodes_length (ws : List ℕ) (r e m : Bool) :
    (nodes ws r e m).length = 4 + 2*(if r then 1 else 0) +
      2*(if e then 1 else 0) + 3*(if m then 1 else 0) + ws.length := by
  cases r <;> cases e <;> cases m <;> simp [nodes] <;> omega

theorem nodes_nodup (ws : List ℕ) (r e m : Bool) : (nodes ws r e m).Nodup := by
  have hi : Function.Injective Node.reg := by intro i j h; exact Node.reg.inj h
  have hn := List.Nodup.map hi (List.nodup_range (n:=ws.length))
  cases r <;> cases e <;> cases m <;> simp [nodes,List.nodup_append,hn]

theorem index_get (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) : (nodes ws r e m)[index ws r e m k]?=some k := by
  cases r <;> cases e <;> cases m <;> cases k <;> simp_all [nodes,index]
  all_goals first
    | (rw [Nat.add_comm]; simp [List.getElem?_append, hk])
    | (rw [Nat.add_comm]; simp)

theorem node_index (ws : List ℕ) (r e m : Bool) (i : ℕ)
    (hi : i<(nodes ws r e m).length) : index ws r e m (nodes ws r e m)[i]=i := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp
    (index_get ws r e m (nodes ws r e m)[i] (List.getElem_mem hi))
  exact (nodes_nodup ws r e m).getElem_inj_iff.mp he

theorem before (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) (d : Node × ℕ) (hd : d∈deps ws r e k) :
    d.1∈nodes ws r e m ∧ index ws r e m d.1 < index ws r e m k := by
  cases r <;> cases e <;> cases m <;> cases k <;>
    simp [nodes,deps,List.mem_map,List.mem_range] at hk hd
  all_goals first
    | (obtain ⟨i,hi,rfl⟩ := hd; constructor
       · simp [nodes,List.mem_map,List.mem_range,hi]
       · simp [index]; omega)
    | (rcases hd with rfl | rfl | rfl <;> simp [nodes,index] <;> omega)

theorem arity (ws : List ℕ) (r e : Bool) (k : Node) :
    (deps ws r e k).length=(prim ws r e k).arity := by
  -- Avoid simp traversal of the child `Netlist.sem` callbacks inside `prim`,
  -- which would realize a global congruence lemma in this family module.
  cases r <;> cases e <;> cases k <;>
    first | rfl | (simp only [deps,List.length_map,List.length_range]; rfl)

private theorem wire_spec (ws : List ℕ) (r e m : Bool) (w : Wire Node)
    (hw : w∈(drawing ws r e m).wires) :
    (deps ws r e w.dst)[w.dp-1]?=some (w.src,w.sp) := by
  simp only [drawing,List.mem_flatMap,List.mem_map,List.mem_range] at hw
  obtain ⟨k,hk,j,hj,rfl⟩ := hw
  simp [List.getD,List.getElem?_eq_getElem hj]

private theorem wire_mem (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) (j : ℕ) (hj : j<(deps ws r e k).length) :
    let d := (deps ws r e k)[j]
    Wire.mk d.1 d.2 k (j+1)∈(drawing ws r e m).wires := by
  simp only [drawing,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨k,hk,j,hj,?_⟩
  simp [List.getD,List.getElem?_eq_getElem hj]

theorem driver (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) (j : ℕ) (hj : j<(deps ws r e k).length) :
    (drawing ws r e m).driver k (j+1)=some (deps ws r e k)[j] := by
  apply Netlist.driver_of_unique _ _ _ _ _ (wire_mem ws r e m k hk j hj)
  intro w hw hd hp
  have h := wire_spec ws r e m w hw
  rw [hd,hp] at h
  simpa [List.getElem?_eq_getElem hj] using h.symm

theorem get_block (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) :
    (drawing ws r e m).blocks[index ws r e m k]?=some (k,prim ws r e k) := by
  simp [drawing,index_get ws r e m k hk]

theorem find_block (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) :
    (drawing ws r e m).blocks.toArray.findIdx? (fun b => b.1=k)=
      some (index ws r e m k) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (get_block ws r e m k hk)
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,?_,?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hm
    have hjn : j<(nodes ws r e m).length := by simpa [drawing] using Nat.lt_trans hj hi
    have heq : (nodes ws r e m)[j]=k := by simpa [drawing] using hm
    have hh := node_index ws r e m j hjn
    rw [heq] at hh
    omega

theorem runPrim_eq (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) :
    runPrim (drawing ws r e m) (index ws r e m k)=prim ws r e k := by
  simp [runPrim,get_block ws r e m k hk]

theorem runDrivers_eq (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) :
    (runDrivers (drawing ws r e m))[index ws r e m k]?=
      some ((deps ws r e k).toArray.map fun d => some (index ws r e m d.1,d.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,get_block ws r e m k hk,Option.map_some]
  congr 1
  apply Array.ext
  · simpa using (arity ws r e k).symm
  · intro j hj hj'
    have hjd : j<(deps ws r e k).length := by simpa using hj'
    have hmem := (before ws r e m k hk (deps ws r e k)[j] (List.getElem_mem hjd)).1
    have hf : (drawing ws r e m).blocks.findIdx? (fun b => b.1=(deps ws r e k)[j].1)=
        some (index ws r e m (deps ws r e k)[j].1) := by
      simpa using find_block ws r e m _ hmem
    simp [driver ws r e m k hk j hjd,hf]

/-- No combinational/state feedback scheduling obligation is assumed. Each
actual generated edge points to an earlier existing node. -/
theorem topological (ws : List ℕ) (r e m : Bool) :
    RunTopological (drawing ws r e m) := by
  intro i hi j hj s q hd
  have hiN : i<(nodes ws r e m).length := by simpa [drawing] using hi
  let key := (nodes ws r e m)[i]
  have hk : key∈nodes ws r e m := List.getElem_mem hiN
  have hidx : index ws r e m key=i := node_index ws r e m i hiN
  rw [←hidx,runPrim_eq ws r e m key hk] at hj
  have hjd : j<(deps ws r e key).length := by rwa [arity ws r e]
  have hb := (before ws r e m key hk (deps ws r e key)[j] (List.getElem_mem hjd)).2
  rw [←hidx] at hd
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    runDrivers_eq ws r e m key hk,Option.getD_some,Array.getElem?_map,
    List.getElem?_toArray,List.getElem?_eq_getElem hjd,Option.map_some,
    Option.some.injEq,Prod.mk.injEq] at hd
  omega

private theorem connected_input (ws : List ℕ) (r e m : Bool) (k : Node)
    (hk : k∈nodes ws r e m) (hp : 0<(deps ws r e k).length) :
    ∃ w∈(drawing ws r e m).wires, w.src=k ∨ w.dst=k := by
  let d := (deps ws r e k)[0]
  exact ⟨⟨d.1,d.2,k,1⟩,wire_mem ws r e m k hk 0 hp,Or.inr rfl⟩

/-- The generated nonempty drawing is already clean: no missing driver,
unconnected child, or disappearing lane is hidden in the operational contract. -/
theorem clean_drawing (ws : List ℕ) (hn : 0<ws.length) (r e m : Bool) :
    (drawing ws r e m).clean=drawing ws r e m := by
  apply Netlist.clean_eq_self
  · intro k p hkp j hj
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hkp
    cases he
    rw [driver ws r e m k hb j (by simpa [arity] using hj)]
    rfl
  · intro k p hkp
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hkp
    cases he
    cases k with
    | din =>
      exact ⟨⟨.din,1,.dinExpand,1⟩,
        wire_mem ws r e m .dinExpand (by simp [nodes]) 0 (by simp [deps]),Or.inl rfl⟩
    | rst =>
      have hr : r=true := by cases r <;> simp_all [nodes]
      subst r
      exact ⟨⟨.rst,1,.rstExpand,1⟩,
        wire_mem ws true e m .rstExpand (by simp [nodes]) 0 (by simp [deps]),Or.inl rfl⟩
    | en =>
      have he : e=true := by cases e <;> simp_all [nodes]
      subst e
      exact ⟨⟨.en,1,.enExpand,1⟩,
        wire_mem ws r true m .enExpand (by simp [nodes]) 0 (by simp [deps]),Or.inl rfl⟩
    | misci =>
      have hm : m=true := by cases m <;> simp_all [nodes]
      subst m
      exact ⟨⟨.misci,1,.dmisc,1⟩,
        wire_mem ws r e true .dmisc (by simp [nodes]) 0 (by simp [deps]),Or.inl rfl⟩
    | _ => apply connected_input ws r e m _ hb; simp [deps,hn]

end Casper.Blocks.BusRegister
