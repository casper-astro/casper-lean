/- Candidate equations for the actual banked RAM scheduler. -/
import CasperLean.Blocks.BusSinglePortRamZeroStreams
import CasperLean.Blocks.BusSinglePortRamZeroStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Every per-key stream uses precisely the drawing's ordered drivers and original primitive. -/
theorem busSpramZeroStreams_equation (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) (key : BSR) :
    busSpramZeroStreams p word ins T key =
      runBlockStreams ins T (busSpramZeroPrim p word key)
        ((busSpramZeroDeps p word key).map fun d =>
          busSpramZeroPort T (busSpramZeroStreams p word ins T d.1) d.2) := by
  cases key with
  | addr => rfl
  | din => rfl
  | we => rfl
  | en => rfl
  | misci => rfl
  | repAddr => rfl
  | ddin => rfl
  | repWe => rfl
  | repEn => rfl
  | debusAddr => rfl
  | debusDin => rfl
  | debusWe => rfl
  | debusEn => rfl
  | dmisc0 => rfl
  | bram i =>
    have hsrc : busSpramZeroBramInputs p word ins T i =
        ((busSpramZeroDeps p word (.bram i)).map fun d =>
          busSpramZeroPort T (busSpramZeroStreams p word ins T d.1) d.2) := by
      cases ha : p.async <;>
        simp [busSpramZeroBramInputs,busSpramZeroDeps,busSpramZeroStreams,ha]
    rw [busSpramZeroStreams,busSpramZeroBram,busSpramZeroRun,hsrc]
  | den => rfl
  | dmisc1 => rfl
  | bussify =>
    have hsrc : ((List.range (busSpramZeroCount p word)).map fun i =>
        busSpramZeroPort T (busSpramZeroBram p word ins T i) 1) =
        ((busSpramZeroDeps p word .bussify).map fun d =>
          busSpramZeroPort T (busSpramZeroStreams p word ins T d.1) d.2) := by
      simp only [busSpramZeroDeps,List.map_map,Function.comp_def,busSpramZeroStreams]
    rw [busSpramZeroStreams,busSpramZeroBussify,busSpramZeroRun,hsrc]
  | dout => rfl
  | dvalid => rfl
  | misco => rfl

end Casper.Blocks
