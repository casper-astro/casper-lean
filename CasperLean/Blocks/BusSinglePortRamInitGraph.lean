/- Initialized synchronous bank graph with exactly the translated source nodes,
wires and primitive metadata. Initial bank words are supplied explicitly; no
Float-to-word numerical correspondence is asserted. The existing zero-only
initializer and FFT-stage generator are unchanged. -/
import CasperLean.Blocks.BusSinglePortRamZeroRunProofs
import CasperLean.Blocks.ReorderRunOrder2InitMemHW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Arbitrary already-translated initial words, separately for every RAM bank.
The async branch is the existing zero model; initialized claims below are
restricted to synchronous operation. -/
def busSpramInitRam (p : BusSinglePortRamZeroP) (init : ℕ → Ty → List ℕ) (i : ℕ) : Prim :=
  if p.async then busSpramZeroRam p else
  .lib "xbsIndex_r4/Single Port RAM"
    [("UserDataPersistent","on"),("depth",toString p.depth),
      ("write_mode","Read Before Write"),("en",Prim.onOff p.async),
      ("optimize",p.optimization),("distributed_mem",p.memType),
      ("latency",toString p.bramLatency),
      ("initVector","getfield(get_param(gcb, 'UserData'), 'initVector')")]
    3 1 (spramInitSem p.depth p.bramLatency (init i))

def busSpramInitPrim (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) : BSR → Prim
  | .bram i => busSpramInitRam p init i
  | key => busSpramZeroPrim p word key

def busSpramInitRaw (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) : Netlist BSR :=
  ⟨(busSpramZeroNodes p word).map (fun key => (key,busSpramInitPrim p word init key)),
    busSpramZeroWires p word,busSpramZeroName⟩

theorem busSpramInitPrim_arity (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (key : BSR) :
    (busSpramInitPrim p word init key).arity=(busSpramZeroPrim p word key).arity := by
  cases key <;> cases ha : p.async <;>
    simp [busSpramInitPrim,busSpramInitRam,busSpramZeroPrim,busSpramZeroRam,Prim.arity,ha]

theorem busSpramInitRaw_get (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    (busSpramInitRaw p word init).blocks[busSpramZeroIndex p word key]?=
      some (key,busSpramInitPrim p word init key) := by
  simp [busSpramInitRaw,busSpramZeroIndex_get p word key hk]

theorem busSpramInitRaw_find (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    (busSpramInitRaw p word init).blocks.toArray.findIdx? (fun b => b.1=key)=
      some (busSpramZeroIndex p word key) := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (busSpramInitRaw_get p word init key hk)
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi,?_,?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hb := busSpramZeroIndex_bound p word key hk
    have hjn : j<(busSpramZeroNodes p word).length := by omega
    have hkey : (busSpramZeroNodes p word)[j]=key := by
      simpa [busSpramInitRaw] using hjmatch
    have hidx := busSpramZeroNode_index p word j hjn
    rw [hkey] at hidx
    omega

theorem busSpramInitRaw_runPrim (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    runPrim (busSpramInitRaw p word init) (busSpramZeroIndex p word key)=
      busSpramInitPrim p word init key := by
  simp [runPrim,busSpramInitRaw_get p word init key hk]

theorem busSpramInitRaw_runDrivers (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (key : BSR) (hk : key∈busSpramZeroNodes p word) :
    (runDrivers (busSpramInitRaw p word init))[busSpramZeroIndex p word key]?=
      some ((busSpramZeroDeps p word key).toArray.map fun d => some (busSpramZeroIndex p word d.1,d.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,
    busSpramInitRaw_get p word init key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [busSpramInitPrim_arity,busSpramZeroDeps_arity]
  · intro j hj hj'
    have hjd : j<(busSpramZeroDeps p word key).length := by simpa using hj'
    have hmem := (busSpramZeroDeps_before p word key hk
      (busSpramZeroDeps p word key)[j] (List.getElem_mem hjd)).1
    have hf : (busSpramInitRaw p word init).blocks.findIdx?
        (fun b => b.1=(busSpramZeroDeps p word key)[j].1)=
        some (busSpramZeroIndex p word (busSpramZeroDeps p word key)[j].1) := by
      simpa using busSpramInitRaw_find p word init _ hmem
    have hdr : (busSpramInitRaw p word init).driver key (j+1)=
        some (busSpramZeroDeps p word key)[j] :=
      busSpramZeroRaw_driver p word key hk j hjd
    simp [busSpramInitPrim_arity,hdr,hf]

end Casper.Blocks
