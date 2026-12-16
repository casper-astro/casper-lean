/- Candidate optional streams for the actual synchronous biplex parent drawing. -/
import CasperLean.Blocks.BiplexCoreRunCore
import CasperLean.Blocks.BiplexCoreSyncTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BcsStream := Array (Option TV)
abbrev BcsOutputs := Array BcsStream

def bcsAt (outs : BcsOutputs) (T q : ℕ) : BcsStream :=
  outs[q]?.getD (Array.replicate (T+1) none)

def bcsFrontStream (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) (key : BiplexNode) : BcsStream :=
  bcsAt (runBlockStreams ins T (bcsPrim p children key) []) T 0

/-- One-based stage outputs; every step calls the actual bound library primitive. -/
def bcsStageOutputs (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) : ℕ → BcsOutputs
  | 0 => #[]
  | k+1 =>
    let srcs := if k=0 then
      [bcsFrontStream p children ins T .pol1,
       bcsFrontStream p children ins T .pol2,
       bcsFrontStream p children ins T .constant,
       bcsFrontStream p children ins T .sync,
       bcsFrontStream p children ins T .shift]
      else
      [bcsAt (bcsStageOutputs p children ins T k) T 0,
       bcsAt (bcsStageOutputs p children ins T k) T 1,
       bcsAt (bcsStageOutputs p children ins T k) T 2,
       bcsAt (bcsStageOutputs p children ins T k) T 3,
       bcsFrontStream p children ins T .shift]
    runBlockStreams ins T (bcsPrim p children (.stage (k+1))) srcs

def bcsValue (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) : BiplexNode → BcsOutputs
  | .sync => runBlockStreams ins T (bcsPrim p children .sync) []
  | .shift => runBlockStreams ins T (bcsPrim p children .shift) []
  | .pol1 => runBlockStreams ins T (bcsPrim p children .pol1) []
  | .pol2 => runBlockStreams ins T (bcsPrim p children .pol2) []
  | .constant => runBlockStreams ins T (bcsPrim p children .constant) []
  | .stage k => bcsStageOutputs p children ins T k
  | .out1 => runBlockStreams ins T (bcsPrim p children .out1)
      [bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 0]
  | .out2 => runBlockStreams ins T (bcsPrim p children .out2)
      [bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 1]
  | .ofOut => runBlockStreams ins T (bcsPrim p children .ofOut)
      [bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 2]
  | .syncOut => runBlockStreams ins T (bcsPrim p children .syncOut)
      [bcsAt (bcsStageOutputs p children ins T p.FFTSize) T 3]
  | _ => #[]

def bcsTable (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) : Array BcsOutputs :=
  (bcsKeys p).toArray.map (bcsValue p children ins T)

@[simp] theorem bcsTable_size (p : BiplexCoreP)
    (children : ℕ → Netlist FSN) (ins : Array BcsStream) (T : ℕ) :
    (bcsTable p children ins T).size = 9+p.FFTSize := by
  simp [bcsTable]

theorem bcsTable_get (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) (key : BiplexNode)
    (hk : key ∈ bcsKeys p) :
    (bcsTable p children ins T)[bcsIndex p key]? =
      some (bcsValue p children ins T key) := by
  simp [bcsTable,bcsKeys_index_get p key hk]

/-- The candidate is built only from the exact source primitive and ordered wires. -/
theorem bcsValue_equation (p : BiplexCoreP) (children : ℕ → Netlist FSN)
    (ins : Array BcsStream) (T : ℕ) (key : BiplexNode)
    (hk : key ∈ bcsKeys p) :
    bcsValue p children ins T key =
      runBlockStreams ins T (bcsPrim p children key)
        ((bcsDepsAt p key).map fun d => bcsAt (bcsValue p children ins T d.1) T (d.2-1)) := by
  cases key with
  | sync => rfl
  | shift => rfl
  | pol1 => rfl
  | pol2 => rfl
  | constant => rfl
  | stage k =>
    simp [bcsKeys] at hk
    obtain ⟨j,hj,he⟩ := hk
    cases j with
    | zero =>
      subst k
      rfl
    | succ j =>
      subst k
      rfl
  | out1 => rfl
  | out2 => rfl
  | ofOut => rfl
  | syncOut => rfl
  | en => simp [bcsKeys] at hk
  | dvalid => simp [bcsKeys] at hk

end Casper.Blocks
