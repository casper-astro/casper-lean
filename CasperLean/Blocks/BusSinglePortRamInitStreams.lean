/- Actual initialized bank streams; the source control/data splitters and joiner
are unchanged, including their missing-input behavior. -/
import CasperLean.Blocks.BusSinglePortRamInitGraph

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busSpramInitBram (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T i : ℕ) : BszOutputs :=
  runBlockStreams ins T (busSpramInitRam p init i) (busSpramZeroBramInputs p word ins T i)

def busSpramInitBussify (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  busSpramZeroRun p word ins T .bussify
    ((List.range (busSpramZeroCount p word)).map fun i =>
      busSpramZeroPort T (busSpramInitBram p word init ins T i) 1)

def busSpramInitStreams (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T : ℕ) : BSR → BszOutputs
  | .bram i => busSpramInitBram p word init ins T i
  | .bussify => busSpramInitBussify p word init ins T
  | .dout => #[busSpramZeroPort T (busSpramInitBussify p word init ins T) 1]
  | key => busSpramZeroStreams p word ins T key

def busSpramInitTable (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T : ℕ) : Array BszOutputs :=
  (busSpramInitRaw p word init).blocks.toArray.map fun block =>
    busSpramInitStreams p word init ins T block.1

def busSpramInitOutputs (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T : ℕ) : BszOutputs :=
  #[busSpramZeroPort T (busSpramInitBussify p word init ins T) 1] ++
  (if p.async then #[busSpramZeroPort T (busSpramZeroDen p word ins T) 1] else #[]) ++
  (if p.misc then #[busSpramZeroPort T (busSpramZeroDmisc1 p word ins T) 1] else #[])

theorem busSpramInitStreams_equation (p : BusSinglePortRamZeroP) (word : ℕ)
    (init : ℕ → Ty → List ℕ) (ins : Array BszStream) (T : ℕ) (key : BSR) :
    busSpramInitStreams p word init ins T key =
      runBlockStreams ins T (busSpramInitPrim p word init key)
        ((busSpramZeroDeps p word key).map fun d =>
          busSpramZeroPort T (busSpramInitStreams p word init ins T d.1) d.2) := by
  cases key <;> try rfl
  case bram i =>
    cases ha : p.async <;>
      simp [busSpramInitStreams,busSpramInitBram,busSpramInitPrim,
        busSpramZeroBramInputs,busSpramZeroDeps,busSpramZeroStreams,ha]
  case bussify =>
    simp only [busSpramInitStreams,busSpramInitBussify,busSpramZeroRun,
      busSpramInitPrim,busSpramZeroDeps,List.map_map,Function.comp_def]

end Casper.Blocks
