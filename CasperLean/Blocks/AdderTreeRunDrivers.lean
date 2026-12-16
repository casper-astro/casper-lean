/- Exact source lookup facts for the compiled adder-tree driver table. -/
import CasperLean.Blocks.AdderTreeRunEquations

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
local instance : Inhabited Prim := ⟨.inport 0⟩

/-- A present compiled driver came from this exact named source and port. -/
theorem atr_driver_spec {ι : Type} [DecidableEq ι] [Inhabited ι] (nl : Netlist ι)
    (i j s q : ℕ) (hi : i<nl.blocks.length) (hj : j<(runPrim nl i).arity)
    (hd : ((runDrivers nl)[i]!)[j]?.getD none=some (s,q)) :
    ∃ a, nl.driver (nl.blocks.toArray[i]!).1 (j+1)=some (a,q) ∧
      nl.blocks.toArray.findIdx? (·.1=a)=some s := by
  let b := (nl.blocks.toArray[i]!).1
  let p := (nl.blocks.toArray[i]!).2
  have hpi : runPrim nl i=p := by simp [runPrim,p,hi]
  have hjp : j<p.arity := by simpa [hpi] using hj
  have row := atr_driver_row nl b p i hi (Prod.eta _).symm
  rw [row] at hd
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range,hjp,
    Option.map_some,Option.getD_some] at hd
  cases hdriver : nl.driver b (j+1) with
  | none => simp [hdriver] at hd
  | some aq =>
    obtain ⟨a,q'⟩ := aq
    cases hf : nl.blocks.toArray.findIdx? (·.1=a) with
    | none =>
      have hf' : nl.blocks.findIdx? (·.1=a)=none := by simpa using hf
      simp [hdriver,hf'] at hd
    | some s' =>
      have hf' : nl.blocks.findIdx? (·.1=a)=some s' := by simpa using hf
      have he : s'=s ∧ q'=q := by simpa [hdriver,hf'] using hd
      rcases he with ⟨rfl,rfl⟩
      exact ⟨a,rfl,hf⟩

/-- Actual named driver lookups retain the corresponding drawn wire. -/
theorem atr_driver_wire {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (b a : ι) (j q : ℕ) (hd : nl.driver b j=some (a,q)) :
    ∃ w ∈ nl.wires, w.dst=b ∧ w.dp=j ∧ w.src=a ∧ w.sp=q := by
  unfold Netlist.driver at hd
  cases hf : nl.wires.find? (fun w=>decide (w.dst=b) && decide (w.dp=j)) with
  | none => simp [hf] at hd
  | some w =>
    have hm := List.mem_of_find?_eq_some hf
    have hh : w.dst=b ∧ w.dp=j := by simpa using List.find?_some hf
    have hv : w.src=a ∧ w.sp=q := by simpa [hf] using hd
    exact ⟨w,hm,hh.1,hh.2,hv⟩

/-- Physical index of a known row in a unique named drawing. -/
theorem atr_index_id {ι : Type} [DecidableEq ι] [Inhabited ι] (nl : Netlist ι)
    (hn : (nl.blocks.map Prod.fst).Nodup) (i : ℕ) (hi : i<nl.blocks.length) :
    (nl.blocks.map Prod.fst).idxOf (nl.blocks.toArray[i]!).1=i := by
  have hh := hn.idxOf_getElem i (by simpa using hi)
  simpa [hi] using hh

/-- A successful compiled source search has the same unique name index. -/
theorem atr_find_index {ι : Type} [DecidableEq ι] [Inhabited ι] (nl : Netlist ι)
    (hn : (nl.blocks.map Prod.fst).Nodup) (a : ι) (s : ℕ)
    (hf : nl.blocks.toArray.findIdx? (·.1=a)=some s) :
    s<nl.blocks.length ∧ (nl.blocks.map Prod.fst).idxOf a=s := by
  obtain ⟨hs,ha,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
  have hs' : s<nl.blocks.length := by simpa using hs
  have ha' : (nl.blocks.toArray[s]!).1=a := by simpa [hs'] using ha
  exact ⟨hs',ha' ▸ atr_index_id nl hn s hs'⟩

end Casper.Blocks
