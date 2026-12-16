/- Exact optional stage streams of the original stage-two twiddle. -/
import CasperLean.Blocks.TwiddleStageTwoStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def twiddleStageTwoRunAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def twiddleStageTwoRunInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

variable (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ)

def twiddleStageTwoRunMungeIn : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .mungeIn)
    [twiddleStageTwoRunInput ins T 1]

def twiddleStageTwoRunHalves : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .busExpand)
    [twiddleStageTwoRunAt (twiddleStageTwoRunMungeIn p ins T) T 0]

def twiddleStageTwoRunPreDelay (k : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p (.delay k))
    (match k with
    | 0 => [twiddleStageTwoRunInput ins T 0]
    | 1 => [twiddleStageTwoRunInput ins T 3]
    | 5 => [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 0]
    | 6 => [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 1]
    | 7 => [twiddleStageTwoRunInput ins T 2]
    | _ => [])

def twiddleStageTwoRunCounter : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .counter)
    ([twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 7) T 0] ++
      if p.async then [twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 1) T 0] else [])

def twiddleStageTwoRunSlice : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .slice)
    [twiddleStageTwoRunAt (twiddleStageTwoRunCounter p ins T) T 0]

def twiddleStageTwoRunNeg : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .negate)
    [twiddleStageTwoRunAt (twiddleStageTwoRunHalves p ins T) T 0]

def twiddleStageTwoRunLateDelay (k : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p (.delay k))
    (match k with
    | 2 => [twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins T) T 0]
    | 3 => [twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 6) T 0]
    | 4 => [twiddleStageTwoRunAt (twiddleStageTwoRunNeg p ins T) T 0]
    | 8 => [twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 7) T 0]
    | 9 => [twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 1) T 0]
    | _ => [])

def twiddleStageTwoRunMuxReal : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .mux0)
    [twiddleStageTwoRunAt (twiddleStageTwoRunSlice p ins T) T 0,
     twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 5) T 0,
     twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 6) T 0]

def twiddleStageTwoRunMuxImag : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .mux1)
    [twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 2) T 0,
     twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 3) T 0,
     twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 4) T 0]

def twiddleStageTwoRunPack : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .busCreate)
    [twiddleStageTwoRunAt (twiddleStageTwoRunMuxReal p ins T) T 0,
     twiddleStageTwoRunAt (twiddleStageTwoRunMuxImag p ins T) T 0]

def twiddleStageTwoRunMungeOut : Array (Array (Option TV)) :=
  runBlockStreams ins T (twiddleStageTwoPrims p .mungeOut)
    [twiddleStageTwoRunAt (twiddleStageTwoRunPack p ins T) T 0]

/-- Physical output order is a, rotated b, sync, and optional valid. -/
def twiddleStageTwoRunStreams : Array (Array (Option TV)) :=
  #[twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 0) T 0,
    twiddleStageTwoRunAt (twiddleStageTwoRunMungeOut p ins T) T 0,
    twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 8) T 0] ++
    if p.async then #[twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 9) T 0] else #[]

def twiddleStageTwoRunValue : TW → Array (Array (Option TV))
  | .ai => #[twiddleStageTwoRunInput ins T 0]
  | .bi => #[twiddleStageTwoRunInput ins T 1]
  | .syncIn => #[twiddleStageTwoRunInput ins T 2]
  | .dvi => #[twiddleStageTwoRunInput ins T 3]
  | .ao => #[twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 0) T 0]
  | .bwo => #[twiddleStageTwoRunAt (twiddleStageTwoRunMungeOut p ins T) T 0]
  | .syncOut => #[twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 8) T 0]
  | .dvo => #[twiddleStageTwoRunAt (twiddleStageTwoRunLateDelay p ins T 9) T 0]
  | .delay k => if k=2 ∨ k=3 ∨ k=4 ∨ k=8 ∨ k=9 then twiddleStageTwoRunLateDelay p ins T k
      else twiddleStageTwoRunPreDelay p ins T k
  | .mungeIn => twiddleStageTwoRunMungeIn p ins T
  | .busExpand => twiddleStageTwoRunHalves p ins T
  | .counter => twiddleStageTwoRunCounter p ins T
  | .slice => twiddleStageTwoRunSlice p ins T
  | .negate => twiddleStageTwoRunNeg p ins T
  | .mux0 => twiddleStageTwoRunMuxReal p ins T
  | .mux1 => twiddleStageTwoRunMuxImag p ins T
  | .busCreate => twiddleStageTwoRunPack p ins T
  | .mungeOut => twiddleStageTwoRunMungeOut p ins T
  | _ => #[]

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoRunValue_equation (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    twiddleStageTwoRunValue p ins T key =
      runBlockStreams ins T (twiddleStageTwoPrims p key)
        ((twiddleStageTwoDeps p key).map fun v =>
          twiddleStageTwoRunAt (twiddleStageTwoRunValue p ins T v.1) T (v.2-1)) := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | simp only [twiddleStageTwoRunValue,twiddleStageTwoDeps,twiddleStageTwoRunCounter,
        ha,List.map_append,List.map_cons,List.map_nil,List.append_nil,
        Bool.false_eq_true,ite_false,ite_true,Nat.reduceSub]
      rfl

end Casper.Blocks
