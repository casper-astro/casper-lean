/- Positive-latency source recurrence realized by the actual enclosing runner. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveInitial
import CasperLean.Blocks.ReorderRunInPlaceReplay
import CasperLean.Blocks.ReorderRunInPlacePositiveSucc
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every cycle through the requested horizon is produced by the actual bounded
residual replay and equals the independently defined causal source trace. -/
theorem reorderInPlaceTrace_positive (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (hml : 0 < ml) (ht : t≤T+1) :
    reorderInPlaceTrace map ml bl fl b ins T t =
      reorderInPlacePositiveExpected map ml bl fl b ins T t := by
  induction t with
  | zero => exact reorderInPlacePositiveExpected_initial map ml bl fl b ins T
  | succ t ih =>
    rw [reorderInPlaceTrace,ih (by omega)]
    cases t with
    | zero => exact reorderInPlaceTick_positive_zero map ml bl fl b ins T hml
    | succ t => exact reorderInPlaceTick_positive_succ map ml bl fl b ins T t hml (by omega)

private theorem past_all (T : ℕ) (f : ℕ → Option TV) :
    (sdrPast T (T+1) f).map (·.getD none) = reorderInPlaceSamplePrefix T f := by
  apply Array.ext
  · simp [reorderInPlaceSamplePrefix]
  · intro i hi hi'
    have hi0 : i<T+1 := by simpa using hi
    simp [sdrPast,reorderInPlaceSamplePrefix,show i≤T by omega]

/-- Source physical sync, valid and data arrays. The data samples use the actual
causal RAM/mux/library recurrence; optional values and metadata are retained. -/
def reorderInPlacePositiveOutputs (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let st := reorderInPlaceStart map ml bl fl b ins T
  #[(st[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
    (st[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
    reorderInPlaceSamplePrefix T (fun t => (reorderInPlacePositiveAt map ml bl fl b ins T t).dout)]

/-- The original residual collector is the causal source output array. -/
theorem reorderInPlaceOutputs_positive (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    reorderInPlaceOutputs map ml bl fl b ins T =
      reorderInPlacePositiveOutputs map ml bl fl b ins T := by
  unfold reorderInPlaceOutputs
  rw [reorderInPlaceTrace_positive map ml bl fl b ins T (T+1) hml (by omega)]
  have hr := (reorderInPlacePositiveExpected_rows map ml bl fl b ins T (T+1)).1
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hr,
    reorderInPlacePositiveOutputs,past_all]


/-- Exact original graph execution for positive map latency, with no input
presence, fixed-type or arithmetic-fit premise. -/
theorem reorderSyncInPlaceRaw_run_positive (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    (reorderSyncInPlaceRaw map ml bl fl b).run ins T =
      reorderInPlacePositiveOutputs map ml bl fl b ins T := by
  rw [reorderSyncInPlaceRaw_run, reorderInPlaceOutputs_positive _ _ _ _ _ _ _ hml]

/-- Physical data port of the actual runner at any cycle in the finite horizon. -/
theorem reorderSyncInPlaceRaw_run_positive_data (map : List ℤ) (ml bl fl : ℕ) (b : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (hml : 0 < ml) (ht : t≤T) :
    (((reorderSyncInPlaceRaw map ml bl fl b).run ins T)[2]?.bind (·[t]?)).getD none =
      (reorderInPlacePositiveAt map ml bl fl b ins T t).dout := by
  rw [reorderSyncInPlaceRaw_run_positive _ _ _ _ _ _ _ hml]
  simp [reorderInPlacePositiveOutputs,reorderInPlaceSamplePrefix,show t<T+1 by omega]

end Casper.Blocks
