/- The core initializer changes no wrapper indexing, arities or dependencies. -/
import CasperLean.Blocks.FftBiplexCoreSourceStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def fbsPrim (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (key : FftBiplexV) : Prim :=
  if key=.core then fftBiplexCoreSourcePrim p core else fbrPrim p key

theorem fbsPrim_arity (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (key : FftBiplexV) : (fbsPrim p core key).arity=(fbrPrim p key).arity := by
  cases key <;> simp [fbsPrim,fbrPrim,fftBiplexCoreSourcePrim,fftBiplexCorePrim,Prim.arity]

theorem fbsRaw_blocks (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) :
    (fftBiplexCoreSourceRaw p core).blocks=(fbrKeys p).map fun k => (k,fbsPrim p core k) := by
  cases hp : p.async <;>
    simp [fftBiplexCoreSourceRaw,fbrKeys,fbrLaneKeys,fftBiplexDataNodes,fbsPrim,fbrPrim,
      fbrDataPort,hp,List.map_flatMap]

theorem fbsRaw_length (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) :
    (fftBiplexCoreSourceRaw p core).blocks.length=(fftBiplexRaw p).blocks.length := by
  simp [fbsRaw_blocks,fbrRaw_blocks]

theorem fbsPrim_at (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (key : FftBiplexV) (hk : key∈fbrKeys p) :
    runPrim (fftBiplexCoreSourceRaw p core) (fbrIndex p key)=fbsPrim p core key := by
  simp [runPrim,fbsRaw_blocks,fbrKeys_index p key hk]

theorem fbsFind_eq (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (key : FftBiplexV) :
    (fftBiplexCoreSourceRaw p core).blocks.toArray.findIdx? (fun b => b.1=key)=
      (fftBiplexRaw p).blocks.toArray.findIdx? (fun b => b.1=key) := by
  simp [fbsRaw_blocks,fbrRaw_blocks,Function.comp_def]

theorem fbsDrivers_eq (p : FftBiplexP) (core : Except String (Netlist BiplexNode)) :
    runDrivers (fftBiplexCoreSourceRaw p core)=runDrivers (fftBiplexRaw p) := by
  unfold runDrivers
  simp only [fbsRaw_blocks,fbrRaw_blocks,List.map_toArray,List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro key hk
  simp only [Function.comp_apply,fbsPrim_arity]
  congr 2
  funext j
  simp [Netlist.driver,fftBiplexCoreSourceRaw_wires,Function.comp_def]

theorem fbsRunPrim_arity (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (i : ℕ) : (runPrim (fftBiplexCoreSourceRaw p core) i).arity=(runPrim (fftBiplexRaw p) i).arity := by
  simp only [runPrim,fbsRaw_blocks,fbrRaw_blocks,List.map_toArray,List.map_map,
    List.getElem?_toArray,List.getElem?_map]
  cases h : (fbrKeys p)[i]? <;> simp [Function.comp_def,fbsPrim_arity]

theorem fbsInputs_eq (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (T : ℕ) (st : RunState) (i : ℕ) :
    runInputs (fftBiplexCoreSourceRaw p core) T st i=runInputs (fftBiplexRaw p) T st i := by
  simp only [runInputs,fbsRunPrim_arity,fbsDrivers_eq]

theorem fbsValues_size (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T : ℕ) :
    (fbsValues p core ins T).size=(fftBiplexCoreSourceRaw p core).blocks.length := by
  simp [fbsValues]

theorem fbsValues_get (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T : ℕ) (key : FftBiplexV) (hk : key∈fbrKeys p) :
    (fbsValues p core ins T)[fbrIndex p key]?=some (fbsValue p core ins T key) := by
  simp [fbsValues,fbsRaw_blocks,fbrKeys_index p key hk]

end Casper.Blocks
