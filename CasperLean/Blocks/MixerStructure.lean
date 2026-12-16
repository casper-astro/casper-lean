import CasperLean.Blocks.MixerContract
import CasperLean.Blocks.RcmultStructure

/-!
# Mixer source drawing, executable routing, typed validation, cache, and callback lifecycle

This module covers two layers of `casper_library/mixer_init.m` at
`6989d899ee09873333fdad1b6c182869bcfa027f`:

1. **Structural drawing and executable routing**: `SourcePlan` and `DrawOp`
   record every named block, position, parameter (including `dds_integer_expression`,
   `csp_latency = num2str(bram_latency)`, conditional `delay`, `din_delay<i>`,
   `dds_coefficient_delay<port>`, and explicit `rcmult_init` when `mult_latency = 0`),
   and wire written by `mixer_init.m`. Executable routing bridges connect the
   parent driver and mixer-owned `rcmult` child Netlists (both combinational
   `mult_latency = 0` and pipelined `mult_latency > 0`).
2. **Callback lifecycle, typed values, `same_state_exact`, `invalidate_state`,
   and `reuse_block`**: full MATLAB 11-class + UTF-16 + `±∞` + imag-NaN + empty
   shape value algebra; standalone `strcmp` (`check_mask_type`) vs cell-element
   `get_var` (proving nested 1×1 scalar-cell keys are accepted by standalone
   `strcmp` but rejected by `getVar`, and nested `{{'mixer'}}` / column char are
   rejected by standalone `strcmp`); `same_state` empty-parameter precheck;
   `same_state_exact`; `delete_lines`/`invalidate_state` non-vacuous cache
   invalidation (general `old : UserData` AND concrete populated `savedData`);
   upfront typed validation ahead of `munge_block`/`delete_lines`; child-error
   short-circuiting; `reuse_block` omitted-parameter preservation; and live
   fixture callback verification (`mixer_test`, `testMixerLookupLatency`).
-/

namespace Casper.Mixer

open Casper.HW
open Casper.Blocks.SincosFamily (MValue MClass Scalar Component charUnits utf16 number chars
  cellRow isequal isequaln sameValues compareCells scalarEq nanValue getVar firstValue
  UserData HashCell sameState invalidate savedData saveState fieldsOf emptyArray Fields)

/-! ## Part 1: Source drawing, conditional alignment delays, and executable routing -/

inductive SourceNode where
  | sync
  | delay
  | syncOut
  | dds
  | din (lane : Nat)
  | dinDelay (lane : Nat)
  | coeffDelay (port : Nat)
  | rcmult (lane : Nat)
  | result (lane : Nat) (component : Component)
  deriving DecidableEq, Repr

def sourceNodeName : SourceNode → String
  | .sync => "sync"
  | .delay => "delay"
  | .syncOut => "sync_out"
  | .dds => "dds"
  | .din lane => "din" ++ toString (lane + 1)
  | .dinDelay lane => "din_delay" ++ toString (lane + 1)
  | .coeffDelay port => "dds_coefficient_delay" ++ toString port
  | .rcmult lane => "rcmult" ++ toString (lane + 1)
  | .result lane component => portName (.data lane component)

inductive SourceKind where
  | inport (number : Nat)
  | outport (number : Nat)
  | delay (latency : Nat)
  | dds (request : Casper.Dds.Request)
  | rcmult (latency : Nat)
  deriving DecidableEq, Repr

structure SourceWire where
  source : SourceNode
  sourcePort : Nat
  target : SourceNode
  targetPort : Nat
  deriving DecidableEq, Repr

structure SourcePlan where
  blocks : List (SourceNode × SourceKind)
  wires : List SourceWire
  deriving DecidableEq, Repr

/-- `mixer_init.m` lines 92–104: `delay` is instantiated iff `sync_latency > 0`. -/
def syncNodes (p : Request) : List (SourceNode × SourceKind) :=
  [(.sync, .inport 1)] ++
  (if syncLatency p > 0 then [(.delay, .delay (syncLatency p))] else []) ++
  [(.syncOut, .outport 1)]

def syncWires (p : Request) : List SourceWire :=
  if syncLatency p > 0 then
    [⟨.sync, 1, .delay, 1⟩, ⟨.delay, 1, .syncOut, 1⟩]
  else
    [⟨.sync, 1, .syncOut, 1⟩]

/-- `mixer_init.m` lines 115–155: per-lane blocks, including conditional
`din_delay<i>` (`data_delay > 0`) and `dds_coefficient_delay<port>`
(`coefficient_delay > 0`). -/
def laneNodes (p : Request) (lane : Nat) : List (SourceNode × SourceKind) :=
  [(.din lane, .inport (lane + 2)),
   (.result lane .real, .outport (2 * lane + 2)),
   (.result lane .imag, .outport (2 * lane + 3)),
   (.rcmult lane, .rcmult (multiplierLatency p))] ++
  (if dataDelay p > 0 then [(.dinDelay lane, .delay (dataDelay p))] else []) ++
  (if coeffDelay p > 0 then
    [(.coeffDelay (2 * lane + 1), .delay (coeffDelay p)),
     (.coeffDelay (2 * lane + 2), .delay (coeffDelay p))]
   else [])

/-- `mixer_init.m` lines 131–154: per-lane wires, routing through `din_delay<i>`
iff `dataDelay p > 0` and through `dds_coefficient_delay<port>` iff `coeffDelay p > 0`. -/
def laneWires (p : Request) (lane : Nat) : List SourceWire :=
  (if dataDelay p > 0 then
    [⟨.din lane, 1, .dinDelay lane, 1⟩, ⟨.dinDelay lane, 1, .rcmult lane, 1⟩]
   else
    [⟨.din lane, 1, .rcmult lane, 1⟩]) ++
  (if coeffDelay p > 0 then
    [⟨.dds, 2 * lane + 1, .coeffDelay (2 * lane + 1), 1⟩,
     ⟨.coeffDelay (2 * lane + 1), 1, .rcmult lane, 2⟩,
     ⟨.dds, 2 * lane + 2, .coeffDelay (2 * lane + 2), 1⟩,
     ⟨.coeffDelay (2 * lane + 2), 1, .rcmult lane, 3⟩]
   else
    [⟨.dds, 2 * lane + 1, .rcmult lane, 2⟩,
     ⟨.dds, 2 * lane + 2, .rcmult lane, 3⟩]) ++
  [⟨.rcmult lane, 1, .result lane .real, 1⟩,
   ⟨.rcmult lane, 2, .result lane .imag, 1⟩]

def activeNodes (p : Request) : List (SourceNode × SourceKind) :=
  syncNodes p ++ [(.dds, .dds (ddsRequest p))] ++
    (List.range (laneCount p)).flatMap (laneNodes p)

def ddsSyncWire (p : Request) : List SourceWire :=
  if counterStep p = 0 then [] else [⟨.sync, 1, .dds, 1⟩]

def activeWires (p : Request) : List SourceWire :=
  syncWires p ++ ddsSyncWire p ++ (List.range (laneCount p)).flatMap (laneWires p)

/-- Only valid requests produce a completed drawing plan. Upfront-rejected
requests return `none`, distinct from the valid `nstreams = 0` empty plan. -/
def sourcePlan (p : Request) : Option SourcePlan :=
  match resolve p with
  | .emptyEarly => some ⟨[], []⟩
  | .constants | .oscillators => some ⟨activeNodes p, activeWires p⟩
  | .rejected _ => none

def sourceInputPorts (lanes : Nat) : List (String × Nat) :=
  ("sync", 1) :: (List.range lanes).map
    (fun lane => (sourceNodeName (.din lane), lane + 2))

def sourceOutputPorts (lanes : Nat) : List (String × Nat) :=
  (publicPorts lanes).map (fun port => (portName port, portNumber port))

/-- Concrete `reuse_block`, `rcmult_init`, and `add_line` operations matching
`mixer_init.m` lines 92–155, including exact `Position` vectors, library paths,
`dds_integer_expression` formatting, and explicit `rcmult_init` call when
`mult_latency == 0` (`CASPER-274`). -/
inductive DrawOp where
  | reuse (child : Casper.Blocks.SincosFamily.Child)
  | callRcmultInit (path : String) (multLatency : Nat)
  | wire (src dst : String)
  deriving DecidableEq

def annotationText (freq freqDiv : Int) : String :=
  "lo at -" ++ toString freq ++ "/" ++ toString freqDiv

def syncInportNode : Casper.Blocks.SincosFamily.Child :=
  ⟨"sync", "built-in/inport", [("Port", "1")], [50, 20, 80, 35]⟩

def syncDelayNode (lat : Nat) : Casper.Blocks.SincosFamily.Child :=
  ⟨"delay", "xbsIndex_r4/Delay", [("latency", toString lat)], [190, 20, 220, 50]⟩

def syncOutportNode : Casper.Blocks.SincosFamily.Child :=
  ⟨"sync_out", "built-in/outport", [("Port", "1")], [250, 20, 280, 35]⟩

def ddsChildNode (isInt : Bool) (p : Request) : Casper.Blocks.SincosFamily.Child :=
  ⟨"dds", "casper_library_downconverter/dds",
   [("num_lo", Casper.Dds.ddsIntegerExpression (laneCount p) isInt),
    ("freq", Casper.Dds.ddsIntegerExpression p.freq.toNat isInt),
    ("freq_div", Casper.Dds.ddsIntegerExpression p.freqDiv.toNat isInt),
    ("n_bits", toString p.nBits),
    ("csp_latency", toString p.bramLatency)],
   [20, 100, 80, 100 + 30 * laneCount p]⟩

def dinInportNode (lane : Nat) : Casper.Blocks.SincosFamily.Child :=
  let i := lane + 1
  ⟨"din" ++ toString i, "built-in/inport", [("Port", toString (lane + 2))],
   [130, i * 80 - 10, 160, 5 + 80 * i]⟩

def realOutportNode (lane : Nat) : Casper.Blocks.SincosFamily.Child :=
  let i := lane + 1
  ⟨"real" ++ toString i, "built-in/outport", [("Port", toString (2 * i))],
   [330, i * 80 - 10, 360, 5 + 80 * i]⟩

def imagOutportNode (lane : Nat) : Casper.Blocks.SincosFamily.Child :=
  let i := lane + 1
  ⟨"imag" ++ toString i, "built-in/outport", [("Port", toString (2 * i + 1))],
   [330, i * 80 + 25, 360, 40 + 80 * i]⟩

def rcmultChildNode (lane multLat : Nat) : Casper.Blocks.SincosFamily.Child :=
  let i := lane + 1
  ⟨"rcmult" ++ toString i, "casper_library_downconverter/rcmult",
   [("mult_latency", toString multLat)],
   [230, i * 80 - 10, 280, 50 + 80 * i]⟩

def dinDelayNode (lane d : Nat) : Casper.Blocks.SincosFamily.Child :=
  let i := lane + 1
  ⟨"din_delay" ++ toString i, "xbsIndex_r4/Delay", [("latency", toString d)],
   [180, i * 80 - 10, 210, i * 80 + 5]⟩

def coeffDelayNode (lane comp d : Nat) : Casper.Blocks.SincosFamily.Child :=
  let i := lane + 1
  let port := 2 * lane + comp
  let top := 80 * i + 22 * (comp - 1)
  ⟨"dds_coefficient_delay" ++ toString port, "xbsIndex_r4/Delay", [("latency", toString d)],
   [100, top, 120, top + 15]⟩

def headSyncOps (p : Request) : List DrawOp :=
  [.reuse syncInportNode] ++
  (if syncLatency p > 0 then
    [.reuse (syncDelayNode (syncLatency p)),
     .wire "sync/1" "delay/1",
     .reuse syncOutportNode,
     .wire "delay/1" "sync_out/1"]
   else
    [.reuse syncOutportNode,
     .wire "sync/1" "sync_out/1"])

def ddsDrawOps (isInt : Bool) (p : Request) : List DrawOp :=
  [.reuse (ddsChildNode isInt p)] ++
  (if counterStep p = 0 then [] else [.wire "sync/1" "dds/1"])

/-- Prefix of lane `lane` drawn up to (and including) `reuse_block(rcmult)`
before any `rcmult_init` failure or wiring. -/
def lanePrefixOps (p : Request) (lane : Nat) : List DrawOp :=
  [.reuse (dinInportNode lane),
   .reuse (realOutportNode lane),
   .reuse (imagOutportNode lane),
   .reuse (rcmultChildNode lane (multiplierLatency p))]

def laneDrawOps (blk : String) (p : Request) (lane : Nat) : List DrawOp :=
  let rc := "rcmult" ++ toString (lane + 1)
  let din := "din" ++ toString (lane + 1)
  let re := "real" ++ toString (lane + 1)
  let im := "imag" ++ toString (lane + 1)
  let p1 := 2 * lane + 1
  let p2 := 2 * lane + 2
  let d1 := "dds_coefficient_delay" ++ toString p1
  let d2 := "dds_coefficient_delay" ++ toString p2
  let dd := "din_delay" ++ toString (lane + 1)
  lanePrefixOps p lane ++
  (if multiplierLatency p = 0 then [.callRcmultInit (blk ++ "/" ++ rc) 0] else []) ++
  (if dataDelay p > 0 then
    [.reuse (dinDelayNode lane (dataDelay p)),
     .wire (din ++ "/1") (dd ++ "/1"),
     .wire (dd ++ "/1") (rc ++ "/1")]
   else
    [.wire (din ++ "/1") (rc ++ "/1")]) ++
  (if coeffDelay p > 0 then
    [.reuse (coeffDelayNode lane 1 (coeffDelay p)),
     .wire ("dds/" ++ toString p1) (d1 ++ "/1"),
     .wire (d1 ++ "/1") (rc ++ "/2"),
     .reuse (coeffDelayNode lane 2 (coeffDelay p)),
     .wire ("dds/" ++ toString p2) (d2 ++ "/1"),
     .wire (d2 ++ "/1") (rc ++ "/3")]
   else
    [.wire ("dds/" ++ toString p1) (rc ++ "/2"),
     .wire ("dds/" ++ toString p2) (rc ++ "/3")]) ++
  [.wire (rc ++ "/1") (re ++ "/1"), .wire (rc ++ "/2") (im ++ "/1")]

def requestedDrawing (blk : String) (isInt : Bool) (p : Request) : List DrawOp :=
  match resolve p with
  | .emptyEarly | .rejected _ => []
  | .constants | .oscillators =>
      headSyncOps p ++ ddsDrawOps isInt p ++
        (List.range (laneCount p)).flatMap (laneDrawOps blk p)

inductive ChildFailure where
  | ddsError
  | rcmultError (lane : Nat)
  deriving DecidableEq, Repr

/-- Exact prefix of draw operations executed before a child error in `dds` or in
lane `k < laneCount p`'s `rcmult`. -/
def failingDrawing (blk : String) (isInt : Bool) (p : Request) : ChildFailure → List DrawOp
  | .ddsError => headSyncOps p
  | .rcmultError k =>
      headSyncOps p ++ ddsDrawOps isInt p ++
        (List.range k).flatMap (laneDrawOps blk p) ++ lanePrefixOps p k

/-- Source literals forwarded to children: `dds` receives `bram_latency` as
`csp_latency`, `delay` receives `syncLatency p = mult_latency + data_delay`, and
each `rcmult` receives `mult_latency` (with `double(mult_latency)` inside `rcmult`). -/
def sourceChildParameters (p : Request) :
    Casper.Dds.Request × Nat × Nat :=
  (ddsRequest p, syncLatency p, multiplierLatency p)

theorem source_child_parameters (p : Request) :
    sourceChildParameters p =
      (⟨p.freqDiv, p.freq, p.nstreams, p.nBits, p.bramLatency⟩,
        multiplierLatency p + dataDelay p, multiplierLatency p) ∧
    Casper.Rcmult.sourceAssignedParams =
      [("n_bits", "8"), ("bin_pt", "2"), ("latency", "double(mult_latency)"),
       ("use_rpm", "off"), ("placement_style", "Rectangular shape")] :=
  ⟨rfl, Casper.Rcmult.source_assignments.1⟩

/-- `CASPER-274` source drawing contract: when `syncLatency p = 0` (`mult_latency = 0`
and `data_delay = 0`), `delay` is omitted and `sync/1` wires directly to `sync_out/1`;
when `mult_latency = 0`, `rcmult_init` is explicitly invoked on every lane. -/
theorem zero_mult_latency_rcmult_init_called (blk : String) (p : Request) (lane : Nat)
    (hml : multiplierLatency p = 0) :
    DrawOp.callRcmultInit (blk ++ "/rcmult" ++ toString (lane + 1)) 0 ∈
      laneDrawOps blk p lane ∧
    (dataDelay p = 0 →
      syncNodes p = [(.sync, .inport 1), (.syncOut, .outport 1)] ∧
      syncWires p = [⟨.sync, 1, .syncOut, 1⟩]) := by
  constructor
  · have hcat : blk ++ "/rcmult" ++ toString (lane + 1) =
        blk ++ "/" ++ ("rcmult" ++ toString (lane + 1)) := by
      have hs : "/rcmult" = "/" ++ "rcmult" := rfl
      rw [hs, String.append_assoc, String.append_assoc, String.append_assoc]
    rw [hcat]
    simp [laneDrawOps, hml]
  · intro hdd
    have hsl : syncLatency p = 0 := by simp [syncLatency, hml, hdd]
    simp [syncNodes, syncWires, hsl]

/-- `CASPER-275` source delay-block contract: verifies exact presence/absence of
`din_delay<i>` and `dds_coefficient_delay<port>` across all three oscillator
regimes (`bram_latency = 1`, `= 2`, `> 2`) and constant mode. -/
theorem source_delay_blocks_exact (p : Request) (lane : Nat) :
    (counterStep p = 0 →
      laneNodes p lane =
        [(.din lane, .inport (lane + 2)),
         (.result lane .real, .outport (2 * lane + 2)),
         (.result lane .imag, .outport (2 * lane + 3)),
         (.rcmult lane, .rcmult (multiplierLatency p))]) ∧
    (resolve p = .oscillators → p.bramLatency = 1 →
      (.coeffDelay (2 * lane + 1), .delay 1) ∈ laneNodes p lane ∧
      (.coeffDelay (2 * lane + 2), .delay 1) ∈ laneNodes p lane ∧
      dataDelay p = 0) ∧
    (resolve p = .oscillators → p.bramLatency = 2 →
      dataDelay p = 0 ∧ coeffDelay p = 0) ∧
    (resolve p = .oscillators → 2 < p.bramLatency →
      (.dinDelay lane, .delay (bramLatencyNat p - 2)) ∈ laneNodes p lane ∧
      coeffDelay p = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    have hd := constant_delays_zero p hs
    simp [laneNodes, hd.1, hd.2.1]
  · intro hosc hb
    have ha := (phase_data_alignment_invariant p hosc).2.2.2.2.1 hb
    simp [laneNodes, ha.1, ha.2]
  · intro hosc hb
    exact (phase_data_alignment_invariant p hosc).2.2.2.2.2.1 hb
  · intro hosc hb
    have ha := (phase_data_alignment_invariant p hosc).2.2.2.2.2.2 hb
    have hpos : 0 < bramLatencyNat p - 2 := by unfold bramLatencyNat; omega
    simp [laneNodes, ha.1, ha.2, hpos]

theorem source_plan_partition (p : Request) :
    (resolve p = .emptyEarly → sourcePlan p = some ⟨[], []⟩) ∧
    (∀ err, resolve p = .rejected err → sourcePlan p = none) ∧
    (resolve p = .constants ∨ resolve p = .oscillators →
      sourcePlan p = some ⟨activeNodes p, activeWires p⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [sourcePlan, h]
  · intro err h; simp [sourcePlan, h]
  · intro h; rcases h with h | h <;> simp [sourcePlan, h]

theorem source_input_count (lanes : Nat) :
    (sourceInputPorts lanes).length = lanes + 1 := by
  simp [sourceInputPorts]

theorem source_output_count (lanes : Nat) :
    (sourceOutputPorts lanes).length = 2 * lanes + 1 := by
  simp [sourceOutputPorts, publicPorts_length]

theorem source_sync_conditional (p : Request) :
    ddsSyncWire p =
      if counterStep p = 0 then [] else [⟨.sync, 1, .dds, 1⟩] := rfl

theorem resolved_child_forwarding (p : Request) (data : ResolvedData p)
    (h : Casper.Dds.OscillatorDomain (ddsRequest p)) (lane : Nat) :
    (constantConfig p data).latency = multiplierLatency p ∧
    (constantConfig p data).dataDelay = 0 ∧
    (constantConfig p data).coeffDelay = 0 ∧
    (oscillatorConfig p data h).latency = multiplierLatency p ∧
    (oscillatorConfig p data h).dataDelay = dataDelay p ∧
    (oscillatorConfig p data h).coeffDelay = coeffDelay p ∧
    (constantConfig p data).realConfig lane = data.realConfig lane ∧
    (constantConfig p data).imagConfig lane = data.imagConfig lane ∧
    (oscillatorConfig p data h).realConfig lane = data.realConfig lane ∧
    (oscillatorConfig p data h).imagConfig lane = data.imagConfig lane ∧
    (constantConfig p data).ddsSync = none ∧
    (oscillatorConfig p data h).ddsSync = some 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Actual `Circuit.driver` used by `outputAt`. -/
theorem parent_driver_correspondence (c : Resolved) (lane : Nat)
    (component : Component) (hl : lane < c.lanes) :
    (generate c).driver .sync = some .delay ∧
    (generate c).driver (.data lane component) = some (.multiplier lane component) ∧
    (generate c).ports = publicPorts c.lanes := by
  simp [generate, routing, hl]

/-- Finite inputs given to the actual mixer-owned `rcmult` Netlist carry the
aligned data at slot 0 and the aligned DDS sine/cosine outputs at slots 1/2. -/
theorem actual_multiplier_inputs (c : Resolved) (ins : Inputs)
    (lane horizon t : Nat) (ht : t ≤ horizon) :
    Casper.Rcmult.sample (multiplierInputs c ins lane horizon) 0 t =
      alignedDataAt c ins lane t ∧
    Casper.Rcmult.sample (multiplierInputs c ins lane horizon) 1 t =
      alignedCoefficientAt c ins lane .sine t ∧
    Casper.Rcmult.sample (multiplierInputs c ins lane horizon) 2 t =
      alignedCoefficientAt c ins lane .cosine t :=
  Casper.Rcmult.streamInputs_samples (alignedDataAt c ins lane)
    (alignedCoefficientAt c ins lane .sine)
    (alignedCoefficientAt c ins lane .cosine) horizon t ht

/-- Parent data output executes the accepted mixer-owned `rcmult` Netlist
(`Casper.Rcmult.generate true c.latency`, covering both `c.latency = 0` and
`0 < c.latency`) and selects its real or imaginary public output. -/
theorem multiplier_execution_route (c : Resolved) (ins : Inputs) (lane t : Nat)
    (component : Component) (hl : lane < c.lanes) :
    outputAt (generate c) ins (.data lane component) t =
      (Casper.Rcmult.sample
        ((Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane)).run
          (multiplierInputs c ins lane t) t) (outputIndex component) t).map Value.data := by
  simp [outputAt, generate, routing, hl, multiplierOutput]

/-- Every mixer-owned `rcmult` child (for ALL `c.latency : Nat`, including
combinational `c.latency = 0` with `Mult0_comb`/`Mult1_comb` and pipelined
`0 < c.latency` with `Mult0`/`Mult1`) has exact 7-block topology and primitives
discharged by accepted `Casper.Rcmult` proofs. -/
theorem multiplier_child_structure (c : Resolved) (lane : Nat) :
    ((Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane)).blocks.map
      (fun block => block.1)) =
      [.d, .sin, .cos, .mult0, .mult1, .real, .imag] ∧
    (Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane)).blocks =
      [(.d, .inport 1), (.sin, .inport 2), (.cos, .inport 3),
       (.mult0, Casper.Rcmult.expectedMult c.latency (c.realConfig lane)),
       (.mult1, Casper.Rcmult.expectedMult c.latency (c.imagConfig lane)),
       (.real, .outport 1), (.imag, .outport 2)] := by
  have hb := Casper.Rcmult.active_blocks true c.latency (c.realConfig lane) (c.imagConfig lane)
    (Or.inr rfl)
  exact ⟨by rw [hb]; rfl, hb⟩

/-- Every mixer-owned `rcmult` child (including `c.latency = 0`) has exact
public ports `[1, 2, 3]` in and `[1, 2]` out, with no reset/enable/valid pin. -/
theorem multiplier_control_absence (c : Resolved) (lane : Nat) :
    ((Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane)).blocks.filterMap
      (fun block => match block.2 with | .inport k => some k | _ => none)) = [1, 2, 3] ∧
    ((Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane)).blocks.filterMap
      (fun block => match block.2 with | .outport k => some k | _ => none)) = [1, 2] := by
  have hb := Casper.Rcmult.active_blocks true c.latency (c.realConfig lane) (c.imagConfig lane)
    (Or.inr rfl)
  rw [hb]
  cases hr : (c.realConfig lane).precision <;> cases hi : (c.imagConfig lane).precision <;>
    simp [Casper.Rcmult.expectedMult, hr, hi]

/-! ## Part 2: Typed MATLAB value algebra, standalone vs cell-element `strcmp`,
    `same_state_exact`, `invalidate_state`, `reuse_block`, and callback lifecycle -/

/-- Re-exported standalone `strcmp` (`check_mask_type(blk, 'mixer')`): unwraps
a single 1×1 scalar cell `{'mixer'}`, enforces row char `dims == [1, len]`, and
rejects nested `{{'mixer'}}` and column char arrays `['m';'i';...]`. -/
def strcmp (v : MValue) (s : String) : Bool := Casper.Dds.strcmp v s

/-- Distinctness between standalone `strcmp` (used by `check_mask_type`) and
cell-element `strcmp` (used by `get_var`'s `strcmp(varname, varargin(1:2:end))`),
plus UTF-16 surrogates, 11 numeric/logical MATLAB classes, `±∞`, imag-NaN, and
empty shapes. -/
theorem standalone_vs_cell_strcmp_and_values :
    -- Standalone strcmp: accepts row char & 1x1 scalar cell; rejects nested {{'mixer'}} & column char
    strcmp (chars "mixer") "mixer" = true ∧
    strcmp (cellRow [chars "mixer"]) "mixer" = true ∧
    strcmp (cellRow [cellRow [chars "mixer"]]) "mixer" = false ∧
    strcmp (.array .char [5, 1] ((utf16 "mixer").map (fun u => ⟨.finite u.toNat, .finite 0⟩))) "mixer" = false ∧
    strcmp (number .uint16 109) "m" = false ∧
    -- UTF-16 surrogate pairs
    utf16 "😀" = [0xD83D, 0xDE00] ∧ utf16 "🐀" = [0xD83D, 0xDC00] ∧
    strcmp (charUnits [55348, 56606]) "𝄞" = true ∧
    sameValues (chars "😀") (chars "🐀") = false ∧
    -- All 11 numeric/logical classes
    [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64].all
      (fun c => Casper.Dds.numericInteger (number c 5) == some 5) = true ∧
    Casper.Dds.numericInteger (number .logical 1) = none ∧
    isequal (number .logical 1) (number .uint8 1) = true ∧
    sameValues (number .logical 1) (number .uint8 1) = false ∧
    -- ±Inf, imag-NaN, and empty shapes
    let rpos := MValue.array .double [1, 1] [⟨.posInf, .finite 0⟩]
    let rneg := MValue.array .double [1, 1] [⟨.negInf, .finite 0⟩]
    let snan := MValue.array .single [1, 1] [⟨.finite 3, .nan⟩]
    let dnan := MValue.array .double [1, 1] [⟨.finite 3, .nan⟩]
    isequal rpos rneg = false ∧ isequaln rpos rneg = false ∧
    isequal snan snan = false ∧ isequaln snan snan = true ∧
    isequaln snan dnan = true ∧ sameValues snan dnan = false ∧
    Casper.Dds.numericInteger snan = none ∧
    Casper.Dds.numericInteger rpos = none ∧
    Casper.Dds.numericInteger rneg = none ∧
    sameValues (.array .uint8 [0, 2] []) (.array .uint8 [2, 0] []) = false ∧
    isequaln (.array .uint8 [0, 2] []) (.array .double [0, 2] []) = true ∧
    sameValues (.array .uint8 [0, 2] []) (.array .double [0, 2] []) = false := by
  decide +kernel

structure Arguments where
  freqDiv : MValue
  freq : MValue
  nstreams : MValue
  nBits : MValue
  bramLatency : MValue
  multLatency : MValue

def evaluated (r : Request) : Arguments :=
  ⟨number .double r.freqDiv, number .double r.freq, number .double r.nstreams,
   number .double r.nBits, number .double r.bramLatency, number .double r.multLatency⟩

def callback (a : Arguments) : List MValue :=
  [chars "freq_div", a.freqDiv, chars "freq", a.freq, chars "nstreams", a.nstreams,
   chars "n_bits", a.nBits, chars "bram_latency", a.bramLatency,
   chars "mult_latency", a.multLatency]

def initDefaultsMValue : MValue :=
  cellRow [chars "n_bits", number .double 8, chars "bram_latency", number .double 2,
           chars "mult_latency", number .double 3, chars "init_version", number .double 4]

def stateArgs (varargin : List MValue) : List MValue :=
  chars "defaults" :: initDefaultsMValue :: varargin

theorem serialization (a : Arguments) :
    stateArgs (callback a) =
      [chars "defaults",
       .cell [1, 8] [chars "n_bits", number .double 8, chars "bram_latency", number .double 2,
                     chars "mult_latency", number .double 3, chars "init_version", number .double 4],
       chars "freq_div", a.freqDiv, chars "freq", a.freq, chars "nstreams", a.nstreams,
       chars "n_bits", a.nBits, chars "bram_latency", a.bramLatency,
       chars "mult_latency", a.multLatency] := rfl

theorem callback_lookup (a : Arguments) :
    let args := stateArgs (callback a)
    getVar "freq_div" args = some a.freqDiv ∧
    getVar "freq" args = some a.freq ∧
    getVar "nstreams" args = some a.nstreams ∧
    getVar "n_bits" args = some a.nBits ∧
    getVar "bram_latency" args = some a.bramLatency ∧
    getVar "mult_latency" args = some a.multLatency := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [callback, stateArgs, getVar, firstValue]
    rfl

/-- Cell-element `strcmp(varname, varargin(1:2:end))` in `get_var.m` NEVER
unwraps nested 1×1 scalar-cell keys `{key}`, falling through to later pairs or
`defaults` (or `nanValue`), in direct contrast to standalone `strcmp` in
`check_mask_type`. -/
theorem getVar_nested_cell_key_rejected (key : String) (v : MValue) (rest : List MValue) :
    firstValue key (cellRow [chars key] :: v :: rest) = firstValue key rest ∧
    getVar key (cellRow [chars key] :: v :: rest) = getVar key rest ∧
    strcmp (cellRow [chars key]) key = true := by
  have h := Casper.Dds.hasOddKey_nested_cell_rejected key v rest
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem nested_cell_bram_latency_falls_back_to_default :
    let v : List MValue :=
      [chars "freq_div", number .double 8, chars "freq", number .double 1,
       chars "nstreams", number .double 4, chars "n_bits", number .double 10,
       cellRow [chars "bram_latency"], number .double 5,
       chars "mult_latency", number .double 3]
    getVar "bram_latency" v = some nanValue ∧
    getVar "bram_latency" (stateArgs v) = some (number .double 2) ∧
    strcmp (cellRow [chars "bram_latency"]) "bram_latency" = true := by
  dsimp only
  refine ⟨?_, ?_, by decide⟩
  · rw [getVar]
    have hfv : firstValue "bram_latency"
        [chars "freq_div", number .double 8, chars "freq", number .double 1,
         chars "nstreams", number .double 4, chars "n_bits", number .double 10,
         cellRow [chars "bram_latency"], number .double 5,
         chars "mult_latency", number .double 3] = none := rfl
    rw [hfv]
    have d1 : sameValues (chars "freq_div") (chars "defaults") = false := rfl
    have d2 : sameValues (chars "freq") (chars "defaults") = false := rfl
    have d3 : sameValues (chars "nstreams") (chars "defaults") = false := rfl
    have d4 : sameValues (chars "n_bits") (chars "defaults") = false := rfl
    have d5 : sameValues (cellRow [chars "bram_latency"]) (chars "defaults") = false := rfl
    have d6 : sameValues (chars "mult_latency") (chars "defaults") = false := rfl
    unfold Casper.Blocks.SincosFamily.fallbackVar; simp only [d1, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar; simp only [d2, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar; simp only [d3, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar; simp only [d4, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar; simp only [d5, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar; simp only [d6, Bool.false_eq_true, ↓reduceIte]
    unfold Casper.Blocks.SincosFamily.fallbackVar; rfl
  · simp only [stateArgs, initDefaultsMValue]
    rw [Casper.Blocks.SincosFamily.recursive_defaults "bram_latency" _ _ rfl]
    rw [getVar]; rfl

/-- Exact `same_state_exact` and non-vacuous `invalidate_state` contracts for
`mixer_init.m` (both general `old : UserData` AND concrete populated `savedData`). -/
theorem same_state_exact_examples :
    let hash : HashCell := fun _ => 42
    let args := stateArgs (callback (evaluated ⟨8, 1, 4, 10, 2, 3⟩))
    let saved := savedData hash false (cellRow args) args
    let extra := { saved with parameters := saved.parameters.map (fun fs => (chars "extra", number .double 0) :: fs) }
    let badClass := { saved with parameters := saved.parameters.map (fun fs =>
      fs.map (fun kv => if sameValues kv.1 (chars "bram_latency") then (kv.1, number .uint8 2) else kv)) }
    let invalidated := invalidate saved
    Casper.Dds.sameStateExact hash saved args = true ∧
    Casper.Dds.sameStateExact hash extra args = false ∧
    Casper.Dds.sameStateExact hash badClass args = false ∧
    invalidated.state = some emptyArray ∧
    invalidated.parameters = saved.parameters ∧
    invalidated.snapshot = saved.snapshot ∧
    Casper.Dds.sameStateExact hash invalidated args = false := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, by decide +kernel⟩

theorem delete_invalidates (hash : HashCell) (old : UserData) (args : List MValue)
    (h : old.parameters.isSome) :
    Casper.Dds.sameStateExact hash (invalidate old) args = false :=
  Casper.Dds.delete_invalidates hash old args h

theorem ordinary_save (hash : HashCell) (lib persist : Bool) (old : UserData)
    (ok : MValue → Bool) (a : Arguments) :
    let args := stateArgs (callback a)
    saveState hash lib persist old ok args =
      .write (if lib then { state := some emptyArray, parameters := some (fieldsOf args) }
        else { state := some (number .uint32 (hash (cellRow args)).toNat),
               parameters := some (fieldsOf args), version := some (number .double 3),
               snapshot := some (cellRow args) }) true := by
  simp [saveState, savedData, Casper.Blocks.SincosFamily.hashValue, stateArgs, callback,
    chars, charUnits]

def isEvaluatedParam (k : MValue) : Bool :=
  sameValues k (chars "freq_div") || sameValues k (chars "freq") ||
  sameValues k (chars "nstreams") || sameValues k (chars "n_bits") ||
  sameValues k (chars "bram_latency") || sameValues k (chars "mult_latency")

theorem evaluated_param_keys :
    ["freq_div", "freq", "nstreams", "n_bits", "bram_latency", "mult_latency"].all
      (fun n => isEvaluatedParam (chars n)) = true ∧
    isEvaluatedParam (chars "defaults") = false ∧
    isEvaluatedParam (chars "init_version") = false := by decide

inductive TypedOutcome where
  | emptyEarly
  | constants (req : Request)
  | oscillators (req : Request)
  | rejected (reason : String)
  deriving DecidableEq, Repr

/-- Exact typed validation sequence of `mixer_init.m:49-75` + `dds_counter_params.m`.
When `nstreams = 0`, none of the remaining five parameters are validated. -/
def validateTypedArgs (varargin : List MValue) : TypedOutcome :=
  let args := stateArgs varargin
  let vFd := getVar "freq_div" args
  let vF := getVar "freq" args
  let vNs := getVar "nstreams" args
  let vNb := getVar "n_bits" args
  let vBl := getVar "bram_latency" args
  let vMl := getVar "mult_latency" args
  match vNs.bind Casper.Dds.numericInteger with
  | none => .rejected "validateattributes:nstreams"
  | some ns =>
      if ns < 0 then .rejected "validateattributes:nstreams"
      else if ns = 0 then .emptyEarly
      else match vNb.bind Casper.Dds.numericInteger with
      | none => .rejected "validateattributes:n_bits"
      | some nb =>
          if nb ≤ 0 then .rejected "validateattributes:n_bits"
          else match vF.bind Casper.Dds.numericInteger with
          | none => .rejected "validateattributes:freq"
          | some f =>
              if f < 0 then .rejected "validateattributes:freq"
              else match vFd.bind Casper.Dds.numericInteger with
              | none => .rejected "validateattributes:freq_div"
              | some fd =>
                  if fd ≤ 0 then .rejected "validateattributes:freq_div"
                  else match vBl.bind Casper.Dds.numericInteger with
                  | none => .rejected "validateattributes:bram_latency"
                  | some bl =>
                      if bl < 0 then .rejected "validateattributes:bram_latency"
                      else match vMl.bind Casper.Dds.numericInteger with
                      | none => .rejected "validateattributes:mult_latency"
                      | some ml =>
                          if ml < 0 then .rejected "validateattributes:mult_latency"
                          else if ¬ Casper.Dds.PowerOfTwo ns then
                            .rejected "mixer_init:InvalidStreamCount"
                          else if ¬ Casper.Dds.PowerOfTwo fd ∨ fd < ns then
                            .rejected "mixer_init:InvalidDivisor"
                          else
                            let req : Request := ⟨fd, f, ns, nb, bl, ml⟩
                            if counterStep req = 0 then .constants req
                            else if bl = 0 then .rejected "mixer_init:InvalidBramLatency"
                            else .oscillators req

theorem validateTypedArgs_evaluated (r : Request) :
    validateTypedArgs (callback (evaluated r)) =
      match resolve r with
      | .emptyEarly => .emptyEarly
      | .constants => .constants r
      | .oscillators => .oscillators r
      | .rejected .negativeStreams => .rejected "validateattributes:nstreams"
      | .rejected .nonpositiveBits => .rejected "validateattributes:n_bits"
      | .rejected .negativeFreq => .rejected "validateattributes:freq"
      | .rejected .nonpositiveDivisor => .rejected "validateattributes:freq_div"
      | .rejected .negativeBramLatency => .rejected "validateattributes:bram_latency"
      | .rejected .negativeMultLatency => .rejected "validateattributes:mult_latency"
      | .rejected .invalidStreamCount => .rejected "mixer_init:InvalidStreamCount"
      | .rejected .invalidDivisor => .rejected "mixer_init:InvalidDivisor"
      | .rejected .zeroOscillatorBramLatency => .rejected "mixer_init:InvalidBramLatency" := by
  have hlk := callback_lookup (evaluated r)
  have hnum : ∀ z : Int, Casper.Dds.numericInteger (number .double z) = some z := by
    intro z; simp [Casper.Dds.numericInteger, number, Casper.Dds.isNumericClass]
  unfold validateTypedArgs
  dsimp only
  rw [hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2]
  simp only [Option.bind_some, evaluated, hnum]
  unfold resolve validateRequest
  by_cases h1 : r.nstreams < 0; · simp [h1]
  by_cases h2 : r.nstreams = 0; · simp [h2]
  by_cases h3 : r.nBits ≤ 0; · simp [h1, h2, h3]
  by_cases h4 : r.freq < 0; · simp [h1, h2, h3, h4]
  by_cases h5 : r.freqDiv ≤ 0; · simp [h1, h2, h3, h4, h5]
  by_cases h6 : r.bramLatency < 0; · simp [h1, h2, h3, h4, h5, h6]
  by_cases h7 : r.multLatency < 0; · simp [h1, h2, h3, h4, h5, h6, h7]
  by_cases h8 : Casper.Dds.PowerOfTwo r.nstreams
  · by_cases h9 : ¬ Casper.Dds.PowerOfTwo r.freqDiv ∨ r.freqDiv < r.nstreams
    · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    · by_cases h10 : counterStep r = 0
      · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      · by_cases h11 : r.bramLatency = 0
        · have h10' : counterStep ⟨r.freqDiv, r.freq, r.nstreams, r.nBits, 0, r.multLatency⟩ ≠ 0 := h10
          simp [h1, h2, h3, h4, h5, h7, h8, h9, h10, h10', h11]
        · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · simp [h1, h2, h3, h4, h5, h6, h7, h8]

inductive CallbackEvent where
  | checkMask
  | mismatch
  | validation (v : Casper.Dds.Validation)
  | hit
  | miss
  | lookup (name : String) (v : Option MValue)
  | typedReject (reason : String)
  | munge (library : Bool) (args : List MValue)
  | expire (ud : UserData)
  | deleteLines
  | draw (ops : List DrawOp)
  | childError (failure : ChildFailure)
  | clean
  | annotate (text : String)
  | save (result : Casper.Blocks.SincosFamily.SaveResult)

def redrawChecked (blk : String) (isInt : Bool) (failAt : Option ChildFailure)
    (hash : HashCell) (lib : Bool) (old : UserData) (varargin : List MValue) :
    List CallbackEvent :=
  let args := stateArgs varargin
  let lookups : List CallbackEvent :=
    [.lookup "freq_div" (getVar "freq_div" args),
     .lookup "freq" (getVar "freq" args),
     .lookup "nstreams" (getVar "nstreams" args),
     .lookup "n_bits" (getVar "n_bits" args),
     .lookup "bram_latency" (getVar "bram_latency" args),
     .lookup "mult_latency" (getVar "mult_latency" args)]
  match validateTypedArgs varargin with
  | .rejected reason => lookups ++ [.typedReject reason]
  | .emptyEarly =>
      let expired := invalidate old
      lookups ++ [.munge lib varargin, .expire expired, .deleteLines,
        .clean, .annotate "",
        .save (saveState hash lib false expired (fun _ => true) args)]
  | .constants req | .oscillators req =>
      let expired := invalidate old
      let head := lookups ++ [.munge lib varargin, .expire expired, .deleteLines]
      match failAt with
      | some .ddsError =>
          head ++ [.draw (failingDrawing blk isInt req .ddsError), .childError .ddsError]
      | some (.rcmultError k) =>
          if k < laneCount req then
            head ++ [.draw (failingDrawing blk isInt req (.rcmultError k)),
              .childError (.rcmultError k)]
          else
            head ++ [.draw (requestedDrawing blk isInt req),
              .clean, .annotate (annotationText req.freq req.freqDiv),
              .save (saveState hash lib false expired (fun _ => true) args)]
      | none =>
          head ++ [.draw (requestedDrawing blk isInt req),
            .clean, .annotate (annotationText req.freq req.freqDiv),
            .save (saveState hash lib false expired (fun _ => true) args)]

def initializeChecked (blk : String) (isInt : Bool) (failAt : Option ChildFailure)
    (mask : MValue) (probe : MValue → Casper.Dds.Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (varargin : List MValue) : List CallbackEvent :=
  if !strcmp mask "mixer" then [.checkMask, .mismatch] else
  let args := stateArgs varargin
  let checked := Casper.Dds.precheck probe args
  [.checkMask, .validation checked] ++
    if checked ≠ .ok then []
    else if Casper.Dds.sameStateExact hash old args then [.hit]
    else .miss :: redrawChecked blk isInt failAt hash lib old varargin

def catalogInitChecked (blk : String) (isInt : Bool) (failAt : Option ChildFailure)
    (mask : MValue) (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) : List CallbackEvent :=
  initializeChecked blk isInt failAt mask
    (fun k => ⟨isEvaluatedParam k, source k, result k⟩) hash lib old (callback a)

def catalogInit (blk : String) (isInt : Bool) (mask : MValue)
    (source : MValue → String) (result : MValue → Option MValue)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments) : List CallbackEvent :=
  catalogInitChecked blk isInt none mask source result hash lib old a

theorem callback_order (blk : String) (isInt : Bool) (failAt : Option ChildFailure)
    (mask : MValue) (probe : MValue → Casper.Dds.Probe) (hash : HashCell)
    (lib : Bool) (old : UserData) (varargin : List MValue) :
    let args := stateArgs varargin
    let checked := Casper.Dds.precheck probe args
    initializeChecked blk isInt failAt mask probe hash lib old varargin =
      if strcmp mask "mixer" then
        if checked = .ok then
          if Casper.Dds.sameStateExact hash old args then [.checkMask, .validation .ok, .hit]
          else [.checkMask, .validation .ok, .miss] ++
            redrawChecked blk isInt failAt hash lib old varargin
        else [.checkMask, .validation checked]
      else [.checkMask, .mismatch] := by
  dsimp only
  cases hm : strcmp mask "mixer" <;> cases hp : Casper.Dds.precheck probe (stateArgs varargin) <;>
    cases hh : Casper.Dds.sameStateExact hash old (stateArgs varargin) <;>
    simp [initializeChecked, hm, hp, hh]

theorem scalar_cell_mask_type_accepted (blk : String) (isInt : Bool)
    (failAt : Option ChildFailure) (probe : MValue → Casper.Dds.Probe)
    (hash : HashCell) (lib : Bool) (old : UserData) (varargin : List MValue) :
    initializeChecked blk isInt failAt (cellRow [chars "mixer"]) probe hash lib old varargin =
      initializeChecked blk isInt failAt (chars "mixer") probe hash lib old varargin := by
  rw [callback_order, callback_order]
  have h1 : strcmp (cellRow [chars "mixer"]) "mixer" = true := by decide
  have h2 : strcmp (chars "mixer") "mixer" = true := by decide
  simp only [h1, h2, ↓reduceIte]

theorem nested_cell_mask_type_rejected (blk : String) (isInt : Bool)
    (failAt : Option ChildFailure) (probe : MValue → Casper.Dds.Probe)
    (hash : HashCell) (lib : Bool) (old : UserData) (varargin : List MValue) :
    initializeChecked blk isInt failAt (cellRow [cellRow [chars "mixer"]]) probe hash lib old varargin =
      [.checkMask, .mismatch] := by
  rw [callback_order]
  have h : strcmp (cellRow [cellRow [chars "mixer"]]) "mixer" = false := by decide
  simp [h]

theorem invalid_even_on_hit (blk : String) (isInt : Bool)
    (hash : HashCell) (lib : Bool) (old : UserData) (a : Arguments)
    (h : a.freqDiv.shape.contains 0 = true)
    (hit : Casper.Dds.sameStateExact hash old (stateArgs (callback a)) = true) :
    Casper.Dds.sameStateExact hash old (stateArgs (callback a)) = true ∧
    catalogInit blk isInt (chars "mixer") (fun _ => "x")
      (fun _ => some (number .double 1)) hash lib old a =
      [.checkMask, .validation .emptyMaskParamError] ∧
    catalogInit blk isInt (chars "mixer") (fun _ => "x")
      (fun _ => none) hash lib old a =
      [.checkMask, .validation .rethrow] := by
  have hm : strcmp (chars "mixer") "mixer" = true := by decide
  have hdef : isEvaluatedParam (chars "defaults") = false := by decide
  have hfd : isEvaluatedParam (chars "freq_div") = true := by decide
  refine ⟨hit, ?_, ?_⟩
  · rw [catalogInit, catalogInitChecked, callback_order]
    have hp : Casper.Dds.precheck (fun k => ⟨isEvaluatedParam k, "x", some (number .double 1)⟩)
        (stateArgs (callback a)) = .emptyMaskParamError := by
      simp only [stateArgs, callback, Casper.Dds.precheck, Casper.Dds.validate, hdef, hfd, h]
      rfl
    simp [hm, hp]
  · rw [catalogInit, catalogInitChecked, callback_order]
    have hp : Casper.Dds.precheck (fun k => ⟨isEvaluatedParam k, "x", none⟩)
        (stateArgs (callback a)) = .rethrow := by
      simp only [stateArgs, callback, Casper.Dds.precheck, Casper.Dds.validate, hdef, hfd, h]
      rfl
    simp [hm, hp]

/-- Upfront validation failure in `mixer_init.m:49-75` terminates immediately
after the six `get_var` lookups, before `munge_block`, `invalidate_state`,
`delete_lines`, child drawing, `clean_blocks`, annotation, or `save_state`. -/
theorem validation_precedes_munge_and_delete (blk : String) (isInt : Bool)
    (failAt : Option ChildFailure) (hash : HashCell) (lib : Bool) (old : UserData)
    (varargin : List MValue) (reason : String)
    (hrej : validateTypedArgs varargin = .rejected reason) :
    let args := stateArgs varargin
    redrawChecked blk isInt failAt hash lib old varargin =
      [.lookup "freq_div" (getVar "freq_div" args),
       .lookup "freq" (getVar "freq" args),
       .lookup "nstreams" (getVar "nstreams" args),
       .lookup "n_bits" (getVar "n_bits" args),
       .lookup "bram_latency" (getVar "bram_latency" args),
       .lookup "mult_latency" (getVar "mult_latency" args),
       .typedReject reason] := by
  simp [redrawChecked, hrej]

/-- `CASPER-215` callback contract: positive streams with `n_bits ≤ 0` abort
before `munge_block`, `delete_lines` and any child creation or wiring. -/
theorem zero_width_aborts_before_munge (blk : String) (isInt : Bool)
    (failAt : Option ChildFailure) (source : MValue → String)
    (result : MValue → Option MValue) (hash : HashCell) (lib : Bool)
    (old : UserData) (r : Request) (hn : 0 < r.nstreams) (hb : r.nBits ≤ 0)
    (miss : Casper.Dds.sameStateExact hash old (stateArgs (callback (evaluated r))) = false) :
    let a := evaluated r
    catalogInitChecked blk isInt failAt (chars "mixer") source result hash lib old a =
      [.checkMask, .validation .ok, .miss,
       .lookup "freq_div" (some a.freqDiv),
       .lookup "freq" (some a.freq),
       .lookup "nstreams" (some a.nstreams),
       .lookup "n_bits" (some a.nBits),
       .lookup "bram_latency" (some a.bramLatency),
       .lookup "mult_latency" (some a.multLatency),
       .typedReject "validateattributes:n_bits"] := by
  dsimp only
  have hm : strcmp (chars "mixer") "mixer" = true := by decide
  have hp : Casper.Dds.precheck (fun k => ⟨isEvaluatedParam k, source k, result k⟩)
      (stateArgs (callback (evaluated r))) = .ok := by
    simp [stateArgs, initDefaultsMValue, callback, evaluated, Casper.Dds.precheck,
      Casper.Dds.validate, cellRow, number, MValue.shape]
  have hrej : validateTypedArgs (callback (evaluated r)) = .rejected "validateattributes:n_bits" := by
    rw [validateTypedArgs_evaluated, (zero_width_rejected r hn hb).2]
  have hlk := callback_lookup (evaluated r)
  rw [catalogInitChecked, callback_order]
  simp only [hm, hp, miss, ↓reduceIte, Bool.false_eq_true, redrawChecked, hrej,
    hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2]
  rfl

/-- Non-vacuous child-error short-circuit proof over general `(old : UserData)`
(with `old.parameters.isSome`, including any populated `savedData` cache):
when either `dds` or lane `k < laneCount r`'s `rcmult` fails during redraw,
`delete_lines` has already called `invalidate_state(blk)` (clearing `ud.state`
while preserving `ud.parameters`), drawing stops at the failing prefix, cleanup/
annotation/`save_state` are skipped, and the next callback misses the cache. -/
theorem child_error_short_circuits (blk : String) (isInt : Bool)
    (failure : ChildFailure) (source : MValue → String)
    (result : MValue → Option MValue) (hash : HashCell) (lib : Bool)
    (old : UserData) (r : Request)
    (hvalid : resolve r = .constants ∨ resolve r = .oscillators)
    (hfail : match failure with | .ddsError => True | .rcmultError k => k < laneCount r)
    (miss : Casper.Dds.sameStateExact hash old (stateArgs (callback (evaluated r))) = false)
    (hparam : old.parameters.isSome) :
    let a := evaluated r
    let args := stateArgs (callback a)
    catalogInitChecked blk isInt (some failure) (chars "mixer") source result hash lib old a =
      [.checkMask, .validation .ok, .miss,
       .lookup "freq_div" (some a.freqDiv),
       .lookup "freq" (some a.freq),
       .lookup "nstreams" (some a.nstreams),
       .lookup "n_bits" (some a.nBits),
       .lookup "bram_latency" (some a.bramLatency),
       .lookup "mult_latency" (some a.multLatency),
       .munge lib (callback a),
       .expire (invalidate old), .deleteLines,
       .draw (failingDrawing blk isInt r failure), .childError failure] ∧
    Casper.Dds.sameStateExact hash (invalidate old) args = false := by
  dsimp only
  refine ⟨?_, delete_invalidates hash old _ hparam⟩
  have hm : strcmp (chars "mixer") "mixer" = true := by decide
  have hp : Casper.Dds.precheck (fun k => ⟨isEvaluatedParam k, source k, result k⟩)
      (stateArgs (callback (evaluated r))) = .ok := by
    simp [stateArgs, initDefaultsMValue, callback, evaluated, Casper.Dds.precheck,
      Casper.Dds.validate, cellRow, number, MValue.shape]
  have hlk := callback_lookup (evaluated r)
  rw [catalogInitChecked, callback_order]
  simp only [hm, hp, miss, ↓reduceIte, Bool.false_eq_true, redrawChecked]
  rcases hvalid with hc | ho
  · have ht : validateTypedArgs (callback (evaluated r)) = .constants r := by
      rw [validateTypedArgs_evaluated, hc]
    cases failure with
    | ddsError =>
        simp only [ht, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2]
        rfl
    | rcmultError k =>
        have hk : k < laneCount r := hfail
        simp only [ht, hk, ↓reduceIte, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1,
          hlk.2.2.2.2.2]
        rfl
  · have ht : validateTypedArgs (callback (evaluated r)) = .oscillators r := by
      rw [validateTypedArgs_evaluated, ho]
    cases failure with
    | ddsError =>
        simp only [ht, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2]
        rfl
    | rcmultError k =>
        have hk : k < laneCount r := hfail
        simp only [ht, hk, ↓reduceIte, hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1,
          hlk.2.2.2.2.2]
        rfl

/-- `reuse_block` preserved omitted parameters (delegating to accepted
`LoOscFamily.reuse_preserves_omitted`). -/
theorem reuse_preserves_omitted (template existing : List (String × String)) (h : Nat)
    (path : String) (b : Casper.Blocks.SincosFamily.Child) (k : String)
    (homit : k ∉ b.settings.map Prod.fst) :
    (Casper.Blocks.LoOscFamily.appliedParams template existing (.update h b)).bind
      (fun ps => ps.lookup k) = existing.lookup k ∧
    (Casper.Blocks.LoOscFamily.appliedParams template existing (.add path b)).bind
      (fun ps => ps.lookup k) = template.lookup k ∧
    (Casper.Blocks.LoOscFamily.appliedParams template existing (.replace h path b)).bind
      (fun ps => ps.lookup k) = template.lookup k ∧
    Casper.Blocks.LoOscFamily.appliedParams template existing .multiple = none :=
  Casper.Blocks.LoOscFamily.reuse_preserves_omitted template existing h path b k homit

theorem reuse_omitted_examples :
    let ddsNode := ddsChildNode false ⟨8, 1, 4, 10, 2, 3⟩
    let tpl := [("num_lo", "0"), ("freq", "1"), ("freq_div", "4"), ("n_bits", "8"),
                ("csp_latency", "2"), ("Tag", "casper:dds")]
    let cur := [("num_lo", "2"), ("freq", "1"), ("freq_div", "8"), ("n_bits", "8"),
                ("csp_latency", "2"), ("Tag", "custom")]
    let rcNode := rcmultChildNode 0 3
    let rcTpl := [("mult_latency", "0"), ("Tag", "casper:rcmult")]
    let rcCur := [("mult_latency", "2"), ("Tag", "kept")]
    Casper.Blocks.LoOscFamily.appliedParams tpl cur (.update 5 ddsNode) =
      some [("num_lo", "4"), ("freq", "1"), ("freq_div", "8"), ("n_bits", "10"),
            ("csp_latency", "2"), ("Tag", "custom")] ∧
    Casper.Blocks.LoOscFamily.appliedParams tpl cur (.replace 5 "top/dds" ddsNode) =
      some [("num_lo", "4"), ("freq", "1"), ("freq_div", "8"), ("n_bits", "10"),
            ("csp_latency", "2"), ("Tag", "casper:dds")] ∧
    Casper.Blocks.LoOscFamily.appliedParams rcTpl rcCur (.update 6 rcNode) =
      some [("mult_latency", "3"), ("Tag", "kept")] ∧
    Casper.Blocks.LoOscFamily.appliedParams rcTpl rcCur (.replace 6 "top/rcmult1" rcNode) =
      some [("mult_latency", "3"), ("Tag", "casper:rcmult")] := by decide

/-- Live fixture callback contract covering `tester_input.txt:28` (`mixer_test`)
and `test_oscillator_masks.m:211-252` (`testMixerLookupLatency`, including
`bram_latency = uint8(5)`). -/
theorem fixture_callback_contract :
    let mixTest : Request := ⟨8, 1, 4, 10, 2, 3⟩
    let baseTest : Request := ⟨8, 1, 1, 10, 2, 3⟩
    let bram5Test : Request := ⟨8, 1, 1, 10, 5, 3⟩
    let bram5Args : Arguments :=
      ⟨number .double 8, number .double 1, number .double 1, number .double 10,
       number .uint8 5, number .double 3⟩
    validateTypedArgs (callback (evaluated mixTest)) = .oscillators mixTest ∧
    validateTypedArgs (callback (evaluated baseTest)) = .oscillators baseTest ∧
    validateTypedArgs (callback bram5Args) = .oscillators bram5Test ∧
    (activeNodes mixTest).length = 20 ∧
    (activeWires mixTest).length = 23 ∧
    (activeNodes baseTest).length = 8 ∧
    (activeWires baseTest).length = 8 ∧
    (activeNodes bram5Test).length = 9 ∧
    (activeWires bram5Test).length = 9 ∧
    annotationText mixTest.freq mixTest.freqDiv = "lo at -1/8" := by
  dsimp only
  have h1 : validateTypedArgs (callback (evaluated ⟨8, 1, 4, 10, 2, 3⟩)) =
      .oscillators ⟨8, 1, 4, 10, 2, 3⟩ := by
    rw [validateTypedArgs_evaluated]; decide
  have h2 : validateTypedArgs (callback (evaluated ⟨8, 1, 1, 10, 2, 3⟩)) =
      .oscillators ⟨8, 1, 1, 10, 2, 3⟩ := by
    rw [validateTypedArgs_evaluated]; decide
  have h3 : validateTypedArgs (callback ⟨number .double 8, number .double 1, number .double 1,
      number .double 10, number .uint8 5, number .double 3⟩) =
      .oscillators ⟨8, 1, 1, 10, 5, 3⟩ := by
    have hlk := callback_lookup ⟨number .double 8, number .double 1, number .double 1,
      number .double 10, number .uint8 5, number .double 3⟩
    unfold validateTypedArgs; dsimp only
    rw [hlk.1, hlk.2.1, hlk.2.2.1, hlk.2.2.2.1, hlk.2.2.2.2.1, hlk.2.2.2.2.2]
    decide
  exact ⟨h1, h2, h3, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

end Casper.Mixer
