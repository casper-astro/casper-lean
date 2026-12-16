/- Actual stage-two data outputs are independent of synchronous reset metadata. -/
import CasperLean.Blocks.TwiddleStageTwoResetCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem ts2_reset_run_ambient (p : Prim)
    (hp : (match p with | .inport _ | .ext .. => false | _ => true)=true)
    (ins ins' : Array (Array (Option TV))) (T : ℕ) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T p srcs = runBlockStreams ins' T p srcs := by
  cases p <;> try rfl
  all_goals cases hp

private theorem ts2_reset_run_congr (prim : Prim)
    (hp : (match prim with | .inport _ | .ext .. => false | _ => true)=true)
    (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (srcs srcs' : List (Array (Option TV))) (h : srcs=srcs') :
    runBlockStreams ins T prim srcs = runBlockStreams ins' T prim srcs' := by
  subst srcs'
  exact ts2_reset_run_ambient prim hp ins ins' T srcs

private theorem ts2_reset_slice (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hcounter : twiddleStageTwoRunCounter p ins T = twiddleStageTwoRunCounter p ins' T)
    : twiddleStageTwoRunSlice p ins T = twiddleStageTwoRunSlice p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .slice) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunCounter p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunCounter p ins' T) T 0]
    (by rw [hcounter])

private theorem ts2_reset_munge (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hinput : twiddleStageTwoRunInput ins T 1 = twiddleStageTwoRunInput ins' T 1)
    : twiddleStageTwoRunMungeIn p ins T = twiddleStageTwoRunMungeIn p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .mungeIn) rfl ins ins' T
    [twiddleStageTwoRunInput ins T 1]
    [twiddleStageTwoRunInput ins' T 1]
    (by rw [hinput])

private theorem ts2_reset_halves (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hmunge : twiddleStageTwoRunMungeIn p ins T = twiddleStageTwoRunMungeIn p ins' T)
    : twiddleStageTwoRunHalves p ins T = twiddleStageTwoRunHalves p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .busExpand) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunMungeIn p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunMungeIn p ins' T) T 0]
    (by rw [hmunge])

private theorem ts2_reset_neg (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hhalves : twiddleStageTwoRunHalves p ins T = twiddleStageTwoRunHalves p ins' T)
    : twiddleStageTwoRunNeg p ins T = twiddleStageTwoRunNeg p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .negate) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins' T) T 0]
    (by rw [hhalves])

private theorem ts2_reset_pre5 (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hhalves : twiddleStageTwoRunHalves p ins T = twiddleStageTwoRunHalves p ins' T)
    : twiddleStageTwoRunPreDelay p ins T 5 = twiddleStageTwoRunPreDelay p ins' T 5 := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p (.delay 5)) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins' T) T 0]
    (by rw [hhalves])

private theorem ts2_reset_pre6 (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hhalves : twiddleStageTwoRunHalves p ins T = twiddleStageTwoRunHalves p ins' T)
    : twiddleStageTwoRunPreDelay p ins T 6 = twiddleStageTwoRunPreDelay p ins' T 6 := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p (.delay 6)) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 1]
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins' T) T 1]
    (by rw [hhalves])

private theorem ts2_reset_late2 (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hslice : twiddleStageTwoRunSlice p ins T = twiddleStageTwoRunSlice p ins' T)
    : twiddleStageTwoRunLateDelay p ins T 2 = twiddleStageTwoRunLateDelay p ins' T 2 := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p (.delay 2)) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins' T) T 0]
    (by rw [hslice])

private theorem ts2_reset_late3 (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hpre6 : twiddleStageTwoRunPreDelay p ins T 6 = twiddleStageTwoRunPreDelay p ins' T 6)
    : twiddleStageTwoRunLateDelay p ins T 3 = twiddleStageTwoRunLateDelay p ins' T 3 := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p (.delay 3)) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 6) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins' T 6) T 0]
    (by rw [hpre6])

private theorem ts2_reset_late4 (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hneg : twiddleStageTwoRunNeg p ins T = twiddleStageTwoRunNeg p ins' T)
    : twiddleStageTwoRunLateDelay p ins T 4 = twiddleStageTwoRunLateDelay p ins' T 4 := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p (.delay 4)) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunNeg p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunNeg p ins' T) T 0]
    (by rw [hneg])

private theorem ts2_reset_real (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hslice : twiddleStageTwoRunSlice p ins T = twiddleStageTwoRunSlice p ins' T)
    (hpre5 : twiddleStageTwoRunPreDelay p ins T 5 = twiddleStageTwoRunPreDelay p ins' T 5)
    (hpre6 : twiddleStageTwoRunPreDelay p ins T 6 = twiddleStageTwoRunPreDelay p ins' T 6)
    : twiddleStageTwoRunMuxReal p ins T = twiddleStageTwoRunMuxReal p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .mux0) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins T) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 5) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 6) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins' T) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins' T 5) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins' T 6) T 0]
    (by rw [hslice,hpre5,hpre6])

private theorem ts2_reset_imag (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hlate2 : twiddleStageTwoRunLateDelay p ins T 2 = twiddleStageTwoRunLateDelay p ins' T 2)
    (hlate3 : twiddleStageTwoRunLateDelay p ins T 3 = twiddleStageTwoRunLateDelay p ins' T 3)
    (hlate4 : twiddleStageTwoRunLateDelay p ins T 4 = twiddleStageTwoRunLateDelay p ins' T 4)
    : twiddleStageTwoRunMuxImag p ins T = twiddleStageTwoRunMuxImag p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .mux1) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 2) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 3) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 4) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins' T 2) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins' T 3) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins' T 4) T 0]
    (by rw [hlate2,hlate3,hlate4])

private theorem ts2_reset_pack (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hreal : twiddleStageTwoRunMuxReal p ins T = twiddleStageTwoRunMuxReal p ins' T)
    (himag : twiddleStageTwoRunMuxImag p ins T = twiddleStageTwoRunMuxImag p ins' T)
    : twiddleStageTwoRunPack p ins T = twiddleStageTwoRunPack p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .busCreate) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunMuxReal p ins T) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunMuxImag p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunMuxReal p ins' T) T 0,twiddleStageTwoRunAt (twiddleStageTwoRunMuxImag p ins' T) T 0]
    (by rw [hreal,himag])

private theorem ts2_reset_out (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hpack : twiddleStageTwoRunPack p ins T = twiddleStageTwoRunPack p ins' T)
    : twiddleStageTwoRunMungeOut p ins T = twiddleStageTwoRunMungeOut p ins' T := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p .mungeOut) rfl ins ins' T
    [twiddleStageTwoRunAt (twiddleStageTwoRunPack p ins T) T 0]
    [twiddleStageTwoRunAt (twiddleStageTwoRunPack p ins' T) T 0]
    (by rw [hpack])

/-- Reset retagging preserves the complete rotated-B stream. The physical B
stream must agree, while reset need agree only in presence and parity. -/
theorem twiddleStageTwoRunMungeOut_sync_reset_congr (p : TwiddleP) (ha : p.async=false)
    (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hb : twiddleStageTwoRunInput ins T 1 = twiddleStageTwoRunInput ins' T 1)
    (hr : ∀ s≤T,
      twiddleStageTwoResetBit ((ins[2]?.bind (·[s]?)).getD none) =
        twiddleStageTwoResetBit ((ins'[2]?.bind (·[s]?)).getD none)) :
    twiddleStageTwoRunMungeOut p ins T = twiddleStageTwoRunMungeOut p ins' T := by
  have hcounter := twiddleStageTwoRunCounter_sync_reset_congr p ha ins ins' T hr
  have hslice := ts2_reset_slice p ins ins' T hcounter
  have hmunge := ts2_reset_munge p ins ins' T hb
  have hhalves := ts2_reset_halves p ins ins' T hmunge
  have hneg := ts2_reset_neg p ins ins' T hhalves
  have hpre5 := ts2_reset_pre5 p ins ins' T hhalves
  have hpre6 := ts2_reset_pre6 p ins ins' T hhalves
  have hlate2 := ts2_reset_late2 p ins ins' T hslice
  have hlate3 := ts2_reset_late3 p ins ins' T hpre6
  have hlate4 := ts2_reset_late4 p ins ins' T hneg
  have hreal := ts2_reset_real p ins ins' T hslice hpre5 hpre6
  have himag := ts2_reset_imag p ins ins' T hlate2 hlate3 hlate4
  have hpack := ts2_reset_pack p ins ins' T hreal himag
  exact ts2_reset_out p ins ins' T hpack

private theorem ts2_reset_pre0 (p : TwiddleP) (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hinput : twiddleStageTwoRunInput ins T 0 = twiddleStageTwoRunInput ins' T 0) :
    twiddleStageTwoRunPreDelay p ins T 0 = twiddleStageTwoRunPreDelay p ins' T 0 := by
  exact ts2_reset_run_congr (twiddleStageTwoPrims p (.delay 0)) rfl ins ins' T
    [twiddleStageTwoRunInput ins T 0] [twiddleStageTwoRunInput ins' T 0] (by rw [hinput])

private theorem ts2_reset_stream_port0 (p : TwiddleP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (twiddleStageTwoRunStreams p ins T)[0]? =
      some (twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 0) T 0) := by
  cases h : p.async <;>
    simp only [twiddleStageTwoRunStreams,h,Bool.false_eq_true,↓reduceIte,Array.append_empty] <;> rfl

private theorem ts2_reset_stream_port1 (p : TwiddleP)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (twiddleStageTwoRunStreams p ins T)[1]? =
      some (twiddleStageTwoRunAt (twiddleStageTwoRunMungeOut p ins T) T 0) := by
  cases h : p.async <;>
    simp only [twiddleStageTwoRunStreams,h,Bool.false_eq_true,↓reduceIte,Array.append_empty] <;> rfl

/-- Both actual data output streams survive reset retagging. Sync is deliberately
excluded: its delay retains the original reset metadata. -/
theorem twiddleStageTwoRunStreams_sync_reset_data_congr (p : TwiddleP) (ha : p.async=false)
    (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (haIn : twiddleStageTwoRunInput ins T 0 = twiddleStageTwoRunInput ins' T 0)
    (hbIn : twiddleStageTwoRunInput ins T 1 = twiddleStageTwoRunInput ins' T 1)
    (hr : ∀ s≤T,
      twiddleStageTwoResetBit ((ins[2]?.bind (·[s]?)).getD none) =
        twiddleStageTwoResetBit ((ins'[2]?.bind (·[s]?)).getD none))
    (q : ℕ) (hq : q<2) :
    (twiddleStageTwoRunStreams p ins T)[q]? = (twiddleStageTwoRunStreams p ins' T)[q]? := by
  have hA := ts2_reset_pre0 p ins ins' T haIn
  have hB := twiddleStageTwoRunMungeOut_sync_reset_congr p ha ins ins' T hbIn hr
  interval_cases q
  · rw [ts2_reset_stream_port0,ts2_reset_stream_port0,hA]
  · rw [ts2_reset_stream_port1,ts2_reset_stream_port1,hB]

/-- The original source initializer's data arrays, with every actual nested child,
obey the same reset-bit congruence. -/
theorem twiddleStageTwo_sem_sync_reset_data_congr (p : TwiddleP) (ha : p.async=false)
    (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (ins ins' : Array (Array (Option TV))) (fuel T : ℕ)
    (haIn : twiddleStageTwoRunInput ins T 0 = twiddleStageTwoRunInput ins' T 0)
    (hbIn : twiddleStageTwoRunInput ins T 1 = twiddleStageTwoRunInput ins' T 1)
    (hr : ∀ s≤T,
      twiddleStageTwoResetBit ((ins[2]?.bind (·[s]?)).getD none) =
        twiddleStageTwoResetBit ((ins'[2]?.bind (·[s]?)).getD none))
    (q : ℕ) (hq : q<2) :
    (Netlist.sem fuel (twiddleStage2 p) ins T)[q]? =
      (Netlist.sem fuel (twiddleStage2 p) ins' T)[q]? := by
  rw [twiddleStageTwo_sem p hn hf hm hl,twiddleStageTwo_sem p hn hf hm hl]
  exact twiddleStageTwoRunStreams_sync_reset_data_congr p ha ins ins' T haIn hbIn hr q hq

end Casper.Blocks
