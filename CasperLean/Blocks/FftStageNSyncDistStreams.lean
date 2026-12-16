/- Exact optional streams through the synchronous distributed stage graph. -/
import CasperLean.Blocks.FftStageNSyncDistStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev FSDStream := Array (Option TV)
abbrev FSDOutputs := Array FSDStream

def fsdNone (T : ℕ) : FSDStream := Array.replicate (T+1) none
def fsdInput (ins : Array FSDStream) (T k : ℕ) : FSDStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none
def fsdAt (outs : FSDOutputs) (T q : ℕ) : FSDStream := outs[q]?.getD (fsdNone T)
def fsdStep (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ) (key : FSN)
    (srcs : List FSDStream) : FSDOutputs := runBlockStreams ins T (fsdPrim c key) srcs

variable (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)

def fsdDin0 : FSDOutputs := fsdStep c ins T .din0 [fsdInput ins T 0]
def fsdDsync0 : FSDOutputs := fsdStep c ins T .dsync0 [fsdInput ins T 3]
def fsdCounter : FSDOutputs := fsdStep c ins T .counter [fsdAt (fsdDsync0 c ins T) T 0]
def fsdSlice1 : FSDOutputs := fsdStep c ins T .slice1 [fsdAt (fsdCounter c ins T) T 0]
def fsdDin2 : FSDOutputs := fsdStep c ins T .din2 [fsdInput ins T 1]
def fsdDelay0 : FSDOutputs := fsdStep c ins T .delay0 [fsdAt (fsdDin2 c ins T) T 0]
def fsdMux1 : FSDOutputs := fsdStep c ins T .mux1
  [fsdAt (fsdSlice1 c ins T) T 0,fsdAt (fsdDin0 c ins T) T 0,fsdAt (fsdDelay0 c ins T) T 0]
def fsdMux0 : FSDOutputs := fsdStep c ins T .mux0
  [fsdAt (fsdSlice1 c ins T) T 0,fsdAt (fsdDelay0 c ins T) T 0,fsdAt (fsdDin0 c ins T) T 0]
def fsdDmux0 : FSDOutputs := fsdStep c ins T .dmux0 [fsdAt (fsdMux0 c ins T) T 0]
def fsdDmux1 : FSDOutputs := fsdStep c ins T .dmux1 [fsdAt (fsdMux1 c ins T) T 0]
def fsdDelay1 : FSDOutputs := fsdStep c ins T .delay1 [fsdAt (fsdDmux1 c ins T) T 0]
def fsdDsync1 : FSDOutputs := fsdStep c ins T .dsync1 [fsdAt (fsdDsync0 c ins T) T 0]
def fsdSyncDelay : FSDOutputs := fsdStep c ins T .syncDelay [fsdAt (fsdDsync1 c ins T) T 0]
def fsdSlice0 : FSDOutputs := fsdStep c ins T .slice0 [fsdInput ins T 4]
def fsdButterfly : FSDOutputs := fsdStep c ins T .butterfly
  [fsdAt (fsdDelay1 c ins T) T 0,fsdAt (fsdDmux0 c ins T) T 0,
   fsdAt (fsdSyncDelay c ins T) T 0,fsdAt (fsdSlice0 c ins T) T 0]
def fsdLogical : FSDOutputs := fsdStep c ins T .logical1
  [fsdAt (fsdButterfly c ins T) T 2,fsdInput ins T 2]

def fsdValue : FSN → FSDOutputs
  | .in1 => #[fsdInput ins T 0] | .in2 => #[fsdInput ins T 1] | .ofIn => #[fsdInput ins T 2]
  | .sync => #[fsdInput ins T 3] | .shift => #[fsdInput ins T 4]
  | .din0 => fsdDin0 c ins T | .dsync0 => fsdDsync0 c ins T | .counter => fsdCounter c ins T
  | .slice1 => fsdSlice1 c ins T | .mux1 => fsdMux1 c ins T | .mux0 => fsdMux0 c ins T
  | .dmux0 => fsdDmux0 c ins T | .dsync1 => fsdDsync1 c ins T | .delay0 => fsdDelay0 c ins T
  | .din2 => fsdDin2 c ins T | .delay1 => fsdDelay1 c ins T | .dmux1 => fsdDmux1 c ins T
  | .syncDelay => fsdSyncDelay c ins T | .slice0 => fsdSlice0 c ins T | .butterfly => fsdButterfly c ins T
  | .logical1 => fsdLogical c ins T | .out1 => #[fsdAt (fsdButterfly c ins T) T 0]
  | .out2 => #[fsdAt (fsdButterfly c ins T) T 1] | .ofOut => #[fsdAt (fsdLogical c ins T) T 0]
  | .syncOut => #[fsdAt (fsdButterfly c ins T) T 3] | _ => #[]

/-- Equations use each primitive and each library stream actually stored in the drawing. -/
theorem fsdValue_equation (key : FSN) (hk : key∈fsdNodes) :
    fsdValue c ins T key = runBlockStreams ins T (fsdPrim c key)
      ((fsdDeps key).map fun v => fsdAt (fsdValue c ins T v.1) T (v.2-1)) := by
  cases key <;> simp [fsdNodes] at hk
  all_goals rfl

/-- The four physical outputs of the actual original graph. -/
def fftStageNSyncDistStreams : Array FSDStream :=
  #[fsdAt (fsdButterfly c ins T) T 0,fsdAt (fsdButterfly c ins T) T 1,
    fsdAt (fsdLogical c ins T) T 0,fsdAt (fsdButterfly c ins T) T 3]

end Casper.Blocks
