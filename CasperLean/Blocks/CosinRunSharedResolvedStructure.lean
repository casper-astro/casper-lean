/- A shared-cosine circuit with an explicitly supplied dual-port ROM image.
   The source graph, address path, sign reconstruction and timing are unchanged.
   This is a resolved circuit, not a claim about the Float-generated source image. -/
import CasperLean.Blocks.CosinRunSharedProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A literal fixed-point expression for `initVector`. This metadata is an
    explicit resolved-model declaration, not hardware validation. The primitive
    receives the exact raw bit patterns in `words`. -/
def cosinRunSharedResolvedInitStr (p : CosinP) (words : Array ℕ) : String :=
  "[" ++ " ".intercalate
    (words.toList.map fun n => toString (ofBits true p.nBits n)) ++
    "]/2^" ++ toString p.binPt

/-- The only changed primitive is the shared dual-port RAM's initialization image. -/
def cosinRunSharedResolvedPrims (p : CosinP) (dist : Bool) (words : Array ℕ) : CS → Prim
  | .lookup => .dualPortRam (2^p.tableBits) p.bramLatency
      {w:=p.nBits,arith:=.signed,bp:=p.binPt} words s!"2^({p.tableBits})"
      (cosinRunSharedResolvedInitStr p words) dist
  | key => cosinRunSharedPrims p dist key

def cosinRunSharedResolvedRaw (p : CosinP) (dist : Bool) (words : Array ℕ) : Netlist CS :=
  ⟨(cosinRunSharedNodes dist).map (fun key => (key,cosinRunSharedResolvedPrims p dist words key)),
    cosinRunSharedWires dist,cosinRunPackedName p⟩

theorem cosinRunSharedResolvedRaw_wires (p : CosinP) (dist : Bool) (words : Array ℕ) :
    (cosinRunSharedResolvedRaw p dist words).wires = (cosinRunSharedRaw p dist).wires := rfl

theorem cosinRunSharedResolvedRaw_nodes (p : CosinP) (dist : Bool) (words : Array ℕ) :
    (cosinRunSharedResolvedRaw p dist words).blocks.map Prod.fst = cosinRunSharedNodes dist := by
  simp only [cosinRunSharedResolvedRaw,List.map_map]
  change (cosinRunSharedNodes dist).map (fun key => key) = cosinRunSharedNodes dist
  simp

theorem cosinRunSharedResolvedDeps_length (p : CosinP) (dist : Bool) (words : Array ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedDeps dist key).length=(cosinRunSharedResolvedPrims p dist words key).arity := by
  cases key <;>
    first
    | simpa [cosinRunSharedResolvedPrims] using
        cosinRunSharedDeps_length p dist _ hk
    | cases dist <;> simp [cosinRunSharedDeps,cosinRunSharedResolvedPrims,
        Prim.dualPortRam,Prim.arity]

theorem cosinRunSharedResolvedRaw_driver (p : CosinP) (dist : Bool) (words : Array ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) (j : ℕ)
    (hj : j<(cosinRunSharedDeps dist key).length) :
    (cosinRunSharedResolvedRaw p dist words).driver key (j+1) =
      (cosinRunSharedDeps dist key)[j]? := by
  simpa [Netlist.driver,cosinRunSharedResolvedRaw,cosinRunSharedRaw] using
    cosinRunSharedRaw_driver p dist key hk j hj

theorem cosinRunSharedResolvedRaw_get (p : CosinP) (dist : Bool) (words : Array ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedResolvedRaw p dist words).blocks[cosinRunSharedIndex dist key]? =
      some (key,cosinRunSharedResolvedPrims p dist words key) := by
  simp [cosinRunSharedResolvedRaw,cosinRunSharedIndex_node dist key hk]

theorem cosinRunSharedResolvedRaw_find (p : CosinP) (dist : Bool) (words : Array ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedResolvedRaw p dist words).blocks.toArray.findIdx? (·.1=key)=
      some (cosinRunSharedIndex dist key) := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes] at hk
  all_goals simp [cosinRunSharedResolvedRaw,cosinRunSharedNodes,cosinRunSharedIndex,
    List.findIdx?_cons]

theorem cosinRunSharedResolvedRaw_runPrim (p : CosinP) (dist : Bool) (words : Array ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    runPrim (cosinRunSharedResolvedRaw p dist words) (cosinRunSharedIndex dist key)=
      cosinRunSharedResolvedPrims p dist words key := by
  simp [runPrim,cosinRunSharedResolvedRaw_get p dist words key hk]

theorem cosinRunSharedResolvedRaw_runDrivers (p : CosinP) (dist : Bool) (words : Array ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (runDrivers (cosinRunSharedResolvedRaw p dist words))[cosinRunSharedIndex dist key]? =
      some ((cosinRunSharedDeps dist key).toArray.map fun v =>
        some (cosinRunSharedIndex dist v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,
    cosinRunSharedResolvedRaw_get p dist words key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [cosinRunSharedResolvedDeps_length p dist words key hk]
  · intro j hj hj'
    have hjd : j<(cosinRunSharedDeps dist key).length := by simpa using hj'
    have hmem := cosinRunSharedDeps_mem dist key hk
      (cosinRunSharedDeps dist key)[j] (List.getElem_mem hjd)
    have hf : (cosinRunSharedResolvedRaw p dist words).blocks.findIdx?
        (·.1=(cosinRunSharedDeps dist key)[j].1) =
        some (cosinRunSharedIndex dist (cosinRunSharedDeps dist key)[j].1) := by
      simpa using cosinRunSharedResolvedRaw_find p dist words _ hmem
    simp [cosinRunSharedResolvedRaw_driver p dist words key hk j hjd,
      List.getElem?_eq_getElem hjd,hf]

theorem cosinRunSharedResolvedRaw_clean (p : CosinP) (dist : Bool) (words : Array ℕ) :
    (cosinRunSharedResolvedRaw p dist words).clean=cosinRunSharedResolvedRaw p dist words := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [← cosinRunSharedResolvedDeps_length p dist words key hk] at hj
    rw [cosinRunSharedResolvedRaw_driver p dist words key hk j hj]
    simp [hj]
  · intro key prim hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    change ∃ w ∈ cosinRunSharedWires dist, w.src=key ∨ w.dst=key
    cases dist <;> cases key <;> simp [cosinRunSharedNodes] at hk
    all_goals simp [cosinRunSharedWires]

end Casper.Blocks
