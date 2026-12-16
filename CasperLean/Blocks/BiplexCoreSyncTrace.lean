/- Bit-accurate synchronous biplex recurrence and the corresponding actual child cascade. -/
import CasperLean.Blocks.BiplexCoreSyncDomain
import CasperLean.Blocks.FftStageNSyncOutputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Values at a source stage boundary, with the real Boolean sync tag. -/
structure BiplexCoreSyncSignals where
  a : ℕ → ℕ
  b : ℕ → ℕ
  flags : ℕ → ℕ
  sync : ℕ → Bool

/-- The proved source-stage arithmetic, including machine ROM words, rounding,
saturation, source delays and registered stock/incoming flags. -/
def biplexCoreSyncStep (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (shift : ℕ → ℕ) (k : ℕ) (s : BiplexCoreSyncSignals) : BiplexCoreSyncSignals :=
  let sp := biplexCoreStageParams p k
  { a := fun t => (fsnOutput sp q o s.a s.b shift s.sync t 0).bits
    b := fun t => (fsnOutput sp q o s.a s.b shift s.sync t 1).bits
    flags := fsnFlags sp q o s.a s.b shift s.flags s.sync
    sync := fsnSync sp s.sync }

/-- After k source stages. This is the fixed-point circuit recurrence, not an
identification of rounded machine coefficients with ideal complex roots. -/
def biplexCoreSyncTrace (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) : ℕ → BiplexCoreSyncSignals
  | 0 => ⟨x,y,fun _ => 0,rst⟩
  | k+1 => biplexCoreSyncStep p q o shift (k+1) (biplexCoreSyncTrace p q o x y shift rst k)

def biplexCoreSyncZero (p : BiplexCoreP) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map (fun _ => some ⟨{w:=p.nInputs},0⟩)

/-- Actual source input order: pol1, pol2, zero overflow, sync, shared shift. -/
def biplexCoreSyncInitialInputs (p : BiplexCoreP)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[fsdInput ins T 2,fsdInput ins T 3,biplexCoreSyncZero p T,
    fsdInput ins T 0,fsdInput ins T 1]

/-- Inputs to stage k+1 after k actual generated child executions. The parent
runner connection must additionally prove that its source wires realize this cascade. -/
def biplexCoreSyncInputs (p : BiplexCoreP) (ins : Array (Array (Option TV))) (T : ℕ) :
    ℕ → Array (Array (Option TV))
  | 0 => biplexCoreSyncInitialInputs p ins T
  | k+1 => fsnCascadeInputs
      (Netlist.sem 64 (fftStageN (biplexCoreStageParams p (k+1))) (biplexCoreSyncInputs p ins T k) T)
      T (fsdInput ins T 1)

/-- Complete outputs of the actual one-based generated stage. -/
def biplexCoreSyncStageOutputs (p : BiplexCoreP)
    (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Array (Option TV)) :=
  Netlist.sem 64 (fftStageN (biplexCoreStageParams p k)) (biplexCoreSyncInputs p ins T (k-1)) T

theorem biplexCore_sync_output_width (p : BiplexCoreP) (k : ℕ) (hk : 1≤k) :
    fsnOutputWidth (biplexCoreStageParams p k)=fsdPackedWidth (biplexCoreStageParams p (k+1)) :=
  biplexCore_dist_output_width p k hk

/-- Every generated arithmetic word fits the next stage's input format. -/
theorem biplexCore_sync_trace_a_fit (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (k t : ℕ) (hk : 1≤k) :
    (biplexCoreSyncTrace p q o x y shift rst k).a t<
      2^(fsdPackedWidth (biplexCoreStageParams p (k+1))) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [←biplexCore_sync_output_width p (k+1) (by omega)]
    exact fsnOutput_fit _ q o _ _ shift _ t 0 (by omega)

theorem biplexCore_sync_trace_b_fit (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (k t : ℕ) (hk : 1≤k) :
    (biplexCoreSyncTrace p q o x y shift rst k).b t<
      2^(fsdPackedWidth (biplexCoreStageParams p (k+1))) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [←biplexCore_sync_output_width p (k+1) (by omega)]
    exact fsnOutput_fit _ q o _ _ shift _ t 1 (by omega)

/-- Initial zero flags and every actual registered merge fit the source lane count. -/
theorem biplexCore_sync_trace_flags_fit (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (rst : ℕ → Bool) (k t : ℕ) :
    (biplexCoreSyncTrace p q o x y shift rst k).flags t<2^p.nInputs := by
  cases k with
  | zero => exact pow_pos (by omega) _
  | succ k => exact fsnFlags_fit _ q o _ _ shift _ _ t

end Casper.Blocks
