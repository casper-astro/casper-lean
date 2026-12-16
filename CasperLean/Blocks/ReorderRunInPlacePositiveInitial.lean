/- The actual startup passes realize the independent causal cycle-zero record. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveSeed
import CasperLean.Blocks.ReorderRunInPlacePositiveEquations
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem prefix_zero (f : ℕ → Option TV) :
    reorderInPlaceSamplePrefix 0 f = #[f 0] := by
  simp [reorderInPlaceSamplePrefix,List.range_succ]

private theorem past_one (T : ℕ) (f : ℕ → Option TV) :
    sdrPast T 1 f = (Array.replicate (T+1) none).set! 0 (some (f 0)) := by
  simpa only [sdrPast_zero] using (sdrPast_set T 0 f (by omega)).symm

theorem reorderInPlaceSeedMuxValue_eq (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceSeedMuxValue map ml bl fl b ins T =
      (reorderInPlacePositiveAt map ml bl fl b ins T 0).mux := by
  exact (reorderInPlacePositive_mux_zero_positive map ml bl fl b ins T hml).symm

theorem reorderInPlaceSeedRepValue_eq (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceSeedRepValue map ml bl fl b ins T =
      (reorderInPlacePositiveAt map ml bl fl b ins T 0).addrRep := by
  rw [reorderInPlacePositive_addrRep]
  simp only [reorderInPlacePositiveFieldPrefix,prefix_zero,
    reorderInPlaceSeedRepValue,reorderInPlaceSeedMuxValue_eq map ml bl fl b ins T hml]

theorem reorderInPlaceSeedExpandValue_eq (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceSeedExpandValue map ml bl fl b ins T =
      (reorderInPlacePositiveAt map ml bl fl b ins T 0).addrExpand := by
  rw [reorderInPlacePositive_addrExpand]
  simp only [reorderInPlacePositiveFieldPrefix,prefix_zero,
    reorderInPlaceSeedExpandValue,reorderInPlaceSeedRepValue_eq map ml bl fl b ins T hml,
    Nat.cast_add,Nat.cast_one]

theorem reorderInPlaceSeedBufferValue_eq (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceSeedBufferValue map ml bl fl b ins T =
      (reorderInPlacePositiveAt map ml bl fl b ins T 0).buf := by
  rw [reorderInPlacePositive_buf]
  simp only [reorderInPlacePositiveBufferInputs,reorderInPlacePositiveFieldPrefix,prefix_zero,
    reorderInPlaceSeedBufferValue,reorderInPlaceSeedExpandValue_eq map ml bl fl b ins T hml]

/-- The actual initial residual pass result is the independent causal record,
including every computed missing cell and both current-map RAM ports. -/
theorem reorderInPlaceSeedFinal_expected (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceSeedFinal map ml bl fl b ins T =
      reorderInPlacePositiveExpected map ml bl fl b ins T 1 := by
  have hm := reorderInPlaceSeedMuxValue_eq map ml bl fl b ins T hml
  have hr := reorderInPlaceSeedRepValue_eq map ml bl fl b ins T hml
  have he := reorderInPlaceSeedExpandValue_eq map ml bl fl b ins T hml
  have hb := reorderInPlaceSeedBufferValue_eq map ml bl fl b ins T hml
  have hc := reorderInPlacePositive_current_zero map ml bl fl b ins T hml
  have ho := reorderInPlacePositive_rom_zero map ml bl fl b ins T hml
  have hd := reorderInPlacePositive_dnew_zero map ml bl fl b ins T hml
  have hout := reorderInPlacePositive_dout map ml bl fl b ins T 0
  cases b <;> simp [reorderInPlaceSeedFinal,reorderInPlaceSeedData,
    reorderInPlaceSeedMux,reorderInPlaceSeedMap,reorderInPlaceSeed,
    reorderInPlacePositiveExpected,past_one,sdrInitialTrace,
    reorderSyncInPlaceRaw_prim,reorderInPlacePrims,reorderInPlaceExtra,
    Prim.outPorts,List.range_succ,Array.replicate_succ,hm,hr,he,hb,hc,ho,hd,hout]

/-- Positive map latency executes the causal initial cycle through the actual
bounded residual scheduler, for arbitrary optional and varying-type inputs. -/
theorem reorderInPlaceTick_positive_zero (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceTick map ml bl fl b ins T 0
      (reorderInPlacePositiveExpected map ml bl fl b ins T 0) =
      reorderInPlacePositiveExpected map ml bl fl b ins T 1 := by
  rw [← reorderInPlacePositiveExpected_initial, reorderInPlaceTick_seed _ _ _ _ _ _ _ hml,
    reorderInPlaceSeedFinal_expected _ _ _ _ _ _ _ hml]

end Casper.Blocks
