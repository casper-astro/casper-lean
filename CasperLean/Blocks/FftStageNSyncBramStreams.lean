/- Exact optional streams through the synchronous BRAM stage graph. -/
import CasperLean.Blocks.FftStageNSyncBramStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev FSBStream := Array (Option TV)
abbrev FSBOutputs := Array FSBStream

def fsbNone (T : ℕ) : FSBStream := Array.replicate (T+1) none
def fsbInput (ins : Array FSBStream) (T k : ℕ) : FSBStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none
def fsbAt (outs : FSBOutputs) (T q : ℕ) : FSBStream := outs[q]?.getD (fsbNone T)
def fsbStep (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ) (key : FSN)
    (srcs : List FSBStream) : FSBOutputs := runBlockStreams ins T (fsbPrim c key) srcs

variable (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)

def fsbDin0 : FSBOutputs := fsbStep c ins T .din0 [fsbInput ins T 0]
def fsbDsync0 : FSBOutputs := fsbStep c ins T .dsync0 [fsbInput ins T 3]
def fsbDsync2 : FSBOutputs := fsbStep c ins T .dsync2 [fsbAt (fsbDsync0 c ins T) T 0]
def fsbDin1 : FSBOutputs := fsbStep c ins T .din1 [fsbAt (fsbDin0 c ins T) T 0]
def fsbCounter : FSBOutputs := fsbStep c ins T .counter [fsbAt (fsbDsync2 c ins T) T 0]
def fsbSlice1 : FSBOutputs := fsbStep c ins T .slice1 [fsbAt (fsbCounter c ins T) T 0]
def fsbAddr0 : FSBOutputs := fsbStep c ins T .addr0 []
def fsbAddr1 : FSBOutputs := fsbStep c ins T .addr1 []
def fsbWe0 : FSBOutputs := fsbStep c ins T .we0 []
def fsbWe1 : FSBOutputs := fsbStep c ins T .we1 []
def fsbDelay0 : FSBOutputs := fsbStep c ins T .delay0
  [fsbAt (fsbAddr0 c ins T) T 0,fsbInput ins T 1,fsbAt (fsbWe0 c ins T) T 0]
def fsbMux1 : FSBOutputs := fsbStep c ins T .mux1
  [fsbAt (fsbSlice1 c ins T) T 0,fsbAt (fsbDin1 c ins T) T 0,fsbAt (fsbDelay0 c ins T) T 0]
def fsbMux0 : FSBOutputs := fsbStep c ins T .mux0
  [fsbAt (fsbSlice1 c ins T) T 0,fsbAt (fsbDelay0 c ins T) T 0,fsbAt (fsbDin1 c ins T) T 0]
def fsbDmux0 : FSBOutputs := fsbStep c ins T .dmux0 [fsbAt (fsbMux0 c ins T) T 0]
def fsbDelay1 : FSBOutputs := fsbStep c ins T .delay1
  [fsbAt (fsbAddr1 c ins T) T 0,fsbAt (fsbMux1 c ins T) T 0,fsbAt (fsbWe1 c ins T) T 0]
def fsbDsync1 : FSBOutputs := fsbStep c ins T .dsync1 [fsbAt (fsbDsync2 c ins T) T 0]
def fsbSyncDelay : FSBOutputs := fsbStep c ins T .syncDelay [fsbAt (fsbDsync1 c ins T) T 0]
def fsbSlice0 : FSBOutputs := fsbStep c ins T .slice0 [fsbInput ins T 4]
def fsbButterfly : FSBOutputs := fsbStep c ins T .butterfly
  [fsbAt (fsbDelay1 c ins T) T 0,fsbAt (fsbDmux0 c ins T) T 0,
   fsbAt (fsbSyncDelay c ins T) T 0,fsbAt (fsbSlice0 c ins T) T 0]
def fsbLogical : FSBOutputs := fsbStep c ins T .logical1
  [fsbAt (fsbButterfly c ins T) T 2,fsbInput ins T 2]

def fsbValue : FSN → FSBOutputs
  | .in1 => #[fsbInput ins T 0] | .in2 => #[fsbInput ins T 1] | .ofIn => #[fsbInput ins T 2]
  | .sync => #[fsbInput ins T 3] | .shift => #[fsbInput ins T 4]
  | .din0 => fsbDin0 c ins T | .dsync0 => fsbDsync0 c ins T | .counter => fsbCounter c ins T
  | .slice1 => fsbSlice1 c ins T | .mux1 => fsbMux1 c ins T | .mux0 => fsbMux0 c ins T
  | .dmux0 => fsbDmux0 c ins T | .dsync1 => fsbDsync1 c ins T | .dsync2 => fsbDsync2 c ins T
  | .din1 => fsbDin1 c ins T | .addr0 => fsbAddr0 c ins T | .delay0 => fsbDelay0 c ins T
  | .we0 => fsbWe0 c ins T | .addr1 => fsbAddr1 c ins T | .delay1 => fsbDelay1 c ins T
  | .we1 => fsbWe1 c ins T | .syncDelay => fsbSyncDelay c ins T | .slice0 => fsbSlice0 c ins T
  | .butterfly => fsbButterfly c ins T | .logical1 => fsbLogical c ins T
  | .out1 => #[fsbAt (fsbButterfly c ins T) T 0] | .out2 => #[fsbAt (fsbButterfly c ins T) T 1]
  | .ofOut => #[fsbAt (fsbLogical c ins T) T 0] | .syncOut => #[fsbAt (fsbButterfly c ins T) T 3] | _ => #[]

/-- Equations use each primitive and each library stream actually stored in the drawing. -/
theorem fsbValue_equation (key : FSN) (hk : key∈fsbNodes) :
    fsbValue c ins T key = runBlockStreams ins T (fsbPrim c key)
      ((fsbDeps key).map fun v => fsbAt (fsbValue c ins T v.1) T (v.2-1)) := by
  cases key <;> simp [fsbNodes] at hk
  all_goals rfl

/-- The four physical outputs of the actual original graph. -/
def fftStageNSyncBramStreams : Array FSBStream :=
  #[fsbAt (fsbButterfly c ins T) T 0,fsbAt (fsbButterfly c ins T) T 1,
    fsbAt (fsbLogical c ins T) T 0,fsbAt (fsbButterfly c ins T) T 3]

end Casper.Blocks
