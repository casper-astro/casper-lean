import CasperLean.Blocks.LoConstContract
import CasperLean.Blocks.LoOscState

/-!
# Executable named-port composition and structural drawing model for `dds`

The parent owns one child per lane and connects child ports 1/2 to the named
outputs `sin<i>`/`cos<i>`. The pinned parent does not set the numerical Simulink
`Port` property on its Inport or Outports. This model uses the source's names,
and additionally defines the exact structural drawing operations (`reuse_block`,
legacy `delete_block`, `add_line`, node/wire inventories and parameter lists)
matching `casper_library/dds_init.m` at `6989d899ee09873333fdad1b6c182869bcfa027f`.

Execution follows the generated driver's source lane and waveform. Constant
children execute `Casper.HW.Netlist.run`; oscillator children execute the
accepted counter/ROM/register-chain interpreter of `LoOscFamily.outputAt`.
No claim equates the entire mixed parent with the generic Netlist interpreter.
Lane and clock identities are proof instrumentation, not physical sidebands.
-/

namespace Casper.Dds

abbrev Waveform := Casper.Blocks.SincosFamily.Waveform
abbrev Reset := Casper.Blocks.LoOscFamily.Reset
abbrev Inputs := Casper.Blocks.LoOscFamily.PublicInputs
abbrev OscToken := Casper.Blocks.LoOscFamily.Token

/-- A public output is identified by its source name, not an inferred Port
setting in a mutable Simulink drawing. -/
structure Port where
  lane : Nat
  waveform : Waveform
  deriving DecidableEq, Repr

structure Source where
  lane : Nat
  waveform : Waveform
  deriving DecidableEq, Repr

def portName (p : Port) : String :=
  (match p.waveform with | .sine => "sin" | .cosine => "cos") ++ toString p.lane

def childPort : Waveform → Nat
  | .sine => 1
  | .cosine => 2

/-- Zero-based array index used only when observing the constant Netlist. -/
def constantIndex : Waveform → Nat
  | .sine => 0
  | .cosine => 1

def publicPorts (lanes : Nat) : List Port :=
  (List.range lanes).flatMap (fun lane => [⟨lane, .sine⟩, ⟨lane, .cosine⟩])

/-- The explicit named source-to-target routing produced by the DDS loop. -/
def routing (lanes : Nat) (port : Port) : Option Source :=
  if port.lane < lanes then some ⟨port.lane, port.waveform⟩ else none

inductive Child where
  | constant (request : Casper.LoConst.Request) (resolved : Casper.LoConst.Resolved)
  | oscillator (config : Casper.Blocks.LoOscFamily.Config)
      (images : Casper.Blocks.LoOscFamily.Images config)
  | emptyOscillator

/-- An observed child sample retains its contributing child lane. Constant
emission clock and ROM request origin are ghost identities, separate from words. -/
inductive Sample where
  | constant (lane clock : Nat) (value : Casper.HW.TV)
  | oscillator (lane : Nat) (value : OscToken)

def originOf : Option Sample → Option (Nat × Nat)
  | none => none
  | some (.constant lane clock _) => some (lane, clock)
  | some (.oscillator lane token) =>
      (Casper.Blocks.SincosFamily.originOf (some token)).map (fun clock => (lane, clock))

def sourceLane : Sample → Nat
  | .constant lane _ _ => lane
  | .oscillator lane _ => lane

/-- Concrete source drawing. Arbitrary malformed drawings can be represented;
the refinement theorem concerns the generated wiring below. -/
structure Circuit where
  lanes : Nat
  children : Nat → Child
  syncPort : Option Nat
  driver : Port → Option Source

def generate (lanes : Nat) (syncPort : Option Nat) (children : Nat → Child) : Circuit :=
  ⟨lanes, children, syncPort, routing lanes⟩

def sourceReset (syncPort : Option Nat) (ins : Inputs) : Reset :=
  match syncPort with
  | none => fun _ => false
  | some port => ins port

def portInputs : Reset → Inputs := Casper.Blocks.LoOscFamily.portInputs

/-- Actual child execution, including the empty-child case. Constant samples
are read at the terminal clock of their actual finite Netlist execution. -/
def childOutput (child : Child) (lane : Nat) (reset : Reset)
    (waveform : Waveform) (t : Nat) : Option Sample :=
  match child with
  | .constant request resolved =>
      (Casper.LoConst.sample
        ((Casper.LoConst.full request resolved).run #[] t)
        (constantIndex waveform) t).map (Sample.constant lane t)
  | .oscillator config images =>
      (Casper.Blocks.LoOscFamily.outputAt
        (Casper.Blocks.LoOscFamily.generate config images)
        (Casper.Blocks.LoOscFamily.portInputs reset) (childPort waveform) t).map
          (Sample.oscillator lane)
  | .emptyOscillator =>
      (Casper.Blocks.LoOscFamily.outputAt Casper.Blocks.LoOscFamily.emptyCircuit
        (Casper.Blocks.LoOscFamily.portInputs reset) (childPort waveform) t).map
          (Sample.oscillator lane)

def outputAt (g : Circuit) (ins : Inputs) (port : Port) (t : Nat) : Option Sample :=
  (g.driver port).bind (fun source =>
    childOutput (g.children source.lane) source.lane
      (sourceReset g.syncPort ins) source.waveform t)

/-- Inclusive finite traces over the generated named public output inventory. -/
def run (g : Circuit) (ins : Inputs) (horizon : Nat) : List (Port × List (Option Sample)) :=
  (publicPorts g.lanes).map (fun port =>
    (port, (List.range (horizon + 1)).map (outputAt g ins port)))

/-! Independent specification: direct word clamps/finite table lookup and
closed-form reset-age arithmetic, never the parent or child interpreters. -/

def childSpec (child : Child) (lane : Nat) (reset : Reset)
    (waveform : Waveform) (t : Nat) : Option Sample :=
  match child with
  | .constant request resolved =>
      if request.nBits = 0 then none else
      some (.constant lane t (Casper.LoConst.value
        (match waveform with | .sine => resolved.sin | .cosine => resolved.cos)))
  | .oscillator config images =>
      (Casper.Blocks.LoOscFamily.dataSpec config images reset waveform t).map
        (Sample.oscillator lane)
  | .emptyOscillator => none

def publicSpec (lanes : Nat) (children : Nat → Child) (reset : Reset)
    (port : Port) (t : Nat) : Option Sample :=
  if port.lane < lanes then childSpec (children port.lane) port.lane reset port.waveform t
  else none

def specRun (lanes : Nat) (children : Nat → Child) (reset : Reset)
    (horizon : Nat) : List (Port × List (Option Sample)) :=
  (publicPorts lanes).map (fun port =>
    (port, (List.range (horizon + 1)).map (publicSpec lanes children reset port)))

structure ConstantParams where
  lanes : Nat
  nBits : Int
  phase : Nat → String

def constantRequest (p : ConstantParams) (lane : Nat) : Casper.LoConst.Request :=
  ⟨p.nBits, p.phase lane⟩

def constantChildren (p : ConstantParams) (resolved : Nat → Casper.LoConst.Resolved) :
    Nat → Child :=
  fun lane => .constant (constantRequest p lane) (resolved lane)

def constantCircuit (p : ConstantParams) (resolved : Nat → Casper.LoConst.Resolved) :
    Circuit := generate p.lanes none (constantChildren p resolved)

/-- DDS forwards a common width, latency and step, with a lane-dependent start.
These are the effective integer-word parameters after the child's low-width
rewrite. The raw adapter separately proves their connection to the parent. -/
structure OscParams where
  lanes : Nat
  width : Nat
  bitWidth : Nat
  latency : Nat
  start : Nat → Int
  step : Int
  width_pos : 0 < width
  bitWidth_pos : 0 < bitWidth

def oscChild (p : OscParams) (lane : Nat) : Casper.Blocks.LoOscFamily.Config :=
  { width := p.width, bitWidth := p.bitWidth, latency := p.latency
    start := p.start lane, step := p.step
    width_pos := p.width_pos, bitWidth_pos := p.bitWidth_pos }

abbrev OscImages (p : OscParams) :=
  (lane : Nat) → Casper.Blocks.LoOscFamily.Images (oscChild p lane)

def oscillatorChildren (p : OscParams) (images : OscImages p) : Nat → Child :=
  fun lane => .oscillator (oscChild p lane) (images lane)

def oscillatorCircuit (p : OscParams) (images : OscImages p) : Circuit :=
  generate p.lanes (some 1) (oscillatorChildren p images)

/-- No loop iterations means no parent ports, children or active state. -/
def emptyCircuit : Circuit := generate 0 none (fun _ => .emptyOscillator)

/-! ## Structural parent drawing, node inventory, wire routing and parameters -/

inductive DrawOp where
  | reuse (block : Casper.Blocks.SincosFamily.Child)
  | deleteLegacy (path : String)
  | wire (src dst : String)
  deriving DecidableEq

def sinPosition (i : Nat) : List Nat := [175, 45 + i * 100, 205, 60 + 100 * i]
def cosPosition (i : Nat) : List Nat := [175, 70 + i * 100, 205, 85 + 100 * i]
def loPosition (i : Nat) : List Nat := [100, i * 100 + 50, 140, i * 100 + 90]
def syncPosition : List Nat := [30, 100, 60, 115]

def sinOutportNode (i : Nat) : Casper.Blocks.SincosFamily.Child :=
  ⟨"sin" ++ toString i, "built-in/outport", [], sinPosition i⟩

def cosOutportNode (i : Nat) : Casper.Blocks.SincosFamily.Child :=
  ⟨"cos" ++ toString i, "built-in/outport", [], cosPosition i⟩

def syncInportNode : Casper.Blocks.SincosFamily.Child :=
  ⟨"sync", "built-in/inport", [], syncPosition⟩

def loConstNode (i : Nat) (nBits phaseText : String) : Casper.Blocks.SincosFamily.Child :=
  ⟨"lo_const" ++ toString i, "casper_library_downconverter/lo_const",
    [("n_bits", nBits), ("phase", phaseText)], loPosition i⟩

def loOscNode (i : Nat) (nBits latency width startText stepText : String) :
    Casper.Blocks.SincosFamily.Child :=
  ⟨"lo_osc" ++ toString i, "casper_library_downconverter/lo_osc",
    [("n_bits", nBits), ("csp_latency", latency), ("counter_width", width),
     ("counter_start", startText), ("counter_step", stepText)], loPosition i⟩

def constantLanePrefixOps (i : Nat) : List DrawOp :=
  [.reuse (sinOutportNode i), .reuse (cosOutportNode i)]

def constantLaneOps (i : Nat) (nBits phaseText : String) : List DrawOp :=
  let lo := "lo_const" ++ toString i
  constantLanePrefixOps i ++
    [.reuse (loConstNode i nBits phaseText),
     .wire (lo ++ "/1") ("sin" ++ toString i ++ "/1"),
     .wire (lo ++ "/2") ("cos" ++ toString i ++ "/1")]

def oscillatorLanePrefixOps (blk : String) (legacy : Bool) (i : Nat) : List DrawOp :=
  [.reuse (sinOutportNode i), .reuse (cosOutportNode i), .reuse syncInportNode] ++
    (if legacy then [.deleteLegacy (blk ++ "/lo_osc" ++ toString i)] else [])

def oscillatorLaneOps (blk : String) (legacy : Bool) (i : Nat)
    (nBits latency width startText stepText : String) : List DrawOp :=
  let lo := "lo_osc" ++ toString i
  oscillatorLanePrefixOps blk legacy i ++
    [.reuse (loOscNode i nBits latency width startText stepText),
     .wire "sync/1" (lo ++ "/1"),
     .wire (lo ++ "/1") ("sin" ++ toString i ++ "/1"),
     .wire (lo ++ "/2") ("cos" ++ toString i ++ "/1")]

def constantDrawing (lanes : Nat) (nBits : String) (phaseText : Nat → String) : List DrawOp :=
  (List.range lanes).flatMap (fun i => constantLaneOps i nBits (phaseText i))

def oscillatorDrawing (blk : String) (legacy : Nat → Bool) (lanes : Nat)
    (nBits latency width : String) (startText : Nat → String) (stepText : String) :
    List DrawOp :=
  (List.range lanes).flatMap (fun i =>
    oscillatorLaneOps blk (legacy i) i nBits latency width (startText i) stepText)

def drawingNodes : List DrawOp → List Casper.Blocks.SincosFamily.Child
  | [] => []
  | .reuse b :: rest => b :: drawingNodes rest
  | _ :: rest => drawingNodes rest

def drawingWires : List DrawOp → List (String × String)
  | [] => []
  | .wire s d :: rest => (s, d) :: drawingWires rest
  | _ :: rest => drawingWires rest

def drawingDeletes : List DrawOp → List String
  | [] => []
  | .deleteLegacy p :: rest => p :: drawingDeletes rest
  | _ :: rest => drawingDeletes rest

def annotationText (freq freqDiv : Int) : String :=
  "lo at -" ++ toString freq ++ "/" ++ toString freqDiv

theorem drawingNodes_append (a b : List DrawOp) :
    drawingNodes (a ++ b) = drawingNodes a ++ drawingNodes b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [drawingNodes, ih]

theorem drawingWires_append (a b : List DrawOp) :
    drawingWires (a ++ b) = drawingWires a ++ drawingWires b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [drawingWires, ih]

theorem drawingDeletes_append (a b : List DrawOp) :
    drawingDeletes (a ++ b) = drawingDeletes a ++ drawingDeletes b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [drawingDeletes, ih]

theorem constantLaneOps_exact (i : Nat) (nBits phaseText : String) :
    constantLaneOps i nBits phaseText =
      [.reuse ⟨"sin" ++ toString i, "built-in/outport", [], [175, 45 + i * 100, 205, 60 + 100 * i]⟩,
       .reuse ⟨"cos" ++ toString i, "built-in/outport", [], [175, 70 + i * 100, 205, 85 + 100 * i]⟩,
       .reuse ⟨"lo_const" ++ toString i, "casper_library_downconverter/lo_const",
         [("n_bits", nBits), ("phase", phaseText)], [100, i * 100 + 50, 140, i * 100 + 90]⟩,
       .wire ("lo_const" ++ toString i ++ "/1") ("sin" ++ toString i ++ "/1"),
       .wire ("lo_const" ++ toString i ++ "/2") ("cos" ++ toString i ++ "/1")] := rfl

theorem oscillatorLaneOps_exact (blk : String) (legacy : Bool) (i : Nat)
    (nBits latency width startText stepText : String) :
    oscillatorLaneOps blk legacy i nBits latency width startText stepText =
      [.reuse ⟨"sin" ++ toString i, "built-in/outport", [], [175, 45 + i * 100, 205, 60 + 100 * i]⟩,
       .reuse ⟨"cos" ++ toString i, "built-in/outport", [], [175, 70 + i * 100, 205, 85 + 100 * i]⟩,
       .reuse ⟨"sync", "built-in/inport", [], [30, 100, 60, 115]⟩] ++
      (if legacy then [.deleteLegacy (blk ++ "/lo_osc" ++ toString i)] else []) ++
      [.reuse ⟨"lo_osc" ++ toString i, "casper_library_downconverter/lo_osc",
        [("n_bits", nBits), ("csp_latency", latency), ("counter_width", width),
         ("counter_start", startText), ("counter_step", stepText)],
        [100, i * 100 + 50, 140, i * 100 + 90]⟩,
       .wire "sync/1" ("lo_osc" ++ toString i ++ "/1"),
       .wire ("lo_osc" ++ toString i ++ "/1") ("sin" ++ toString i ++ "/1"),
       .wire ("lo_osc" ++ toString i ++ "/2") ("cos" ++ toString i ++ "/1")] := by
  cases legacy <;> rfl

theorem constantLanePrefix_exact (i : Nat) :
    constantLanePrefixOps i =
      [.reuse ⟨"sin" ++ toString i, "built-in/outport", [], [175, 45 + i * 100, 205, 60 + 100 * i]⟩,
       .reuse ⟨"cos" ++ toString i, "built-in/outport", [], [175, 70 + i * 100, 205, 85 + 100 * i]⟩] := rfl

theorem oscillatorLanePrefix_exact (blk : String) (legacy : Bool) (i : Nat) :
    oscillatorLanePrefixOps blk legacy i =
      [.reuse ⟨"sin" ++ toString i, "built-in/outport", [], [175, 45 + i * 100, 205, 60 + 100 * i]⟩,
       .reuse ⟨"cos" ++ toString i, "built-in/outport", [], [175, 70 + i * 100, 205, 85 + 100 * i]⟩,
       .reuse ⟨"sync", "built-in/inport", [], [30, 100, 60, 115]⟩] ++
      (if legacy then [.deleteLegacy (blk ++ "/lo_osc" ++ toString i)] else []) := rfl

theorem legacy_child_deleted_before_reuse (blk : String) (i : Nat)
    (nBits latency width startText stepText : String) :
    drawingDeletes (oscillatorLaneOps blk true i nBits latency width startText stepText) =
      [blk ++ "/lo_osc" ++ toString i] ∧
    drawingDeletes (oscillatorLaneOps blk false i nBits latency width startText stepText) =
      [] := ⟨rfl, rfl⟩

theorem constantDrawing_counts (lanes : Nat) (nBits : String) (phaseText : Nat → String) :
    (drawingNodes (constantDrawing lanes nBits phaseText)).length = 3 * lanes ∧
    (drawingWires (constantDrawing lanes nBits phaseText)).length = 2 * lanes ∧
    drawingDeletes (constantDrawing lanes nBits phaseText) = [] := by
  induction lanes with
  | zero => simp [constantDrawing, drawingNodes, drawingWires, drawingDeletes]
  | succ n ih =>
      simp only [constantDrawing, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, drawingNodes_append, drawingWires_append,
        drawingDeletes_append, List.length_append] at *
      have hn : (drawingNodes (constantLaneOps n nBits (phaseText n))).length = 3 := rfl
      have hw : (drawingWires (constantLaneOps n nBits (phaseText n))).length = 2 := rfl
      have hd : drawingDeletes (constantLaneOps n nBits (phaseText n)) = [] := rfl
      rw [hn, hw, hd]
      exact ⟨by omega, by omega, by simp [ih.2.2]⟩

theorem oscillatorDrawing_counts (blk : String) (legacy : Nat → Bool) (lanes : Nat)
    (nBits latency width : String) (startText : Nat → String) (stepText : String) :
    (drawingNodes (oscillatorDrawing blk legacy lanes nBits latency width startText stepText)).length =
      4 * lanes ∧
    (drawingWires (oscillatorDrawing blk legacy lanes nBits latency width startText stepText)).length =
      3 * lanes := by
  induction lanes with
  | zero => simp [oscillatorDrawing, drawingNodes, drawingWires]
  | succ n ih =>
      simp only [oscillatorDrawing, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, drawingNodes_append, drawingWires_append,
        List.length_append] at *
      have hn : (drawingNodes (oscillatorLaneOps blk (legacy n) n nBits latency width (startText n) stepText)).length = 4 := by
        cases legacy n <;> rfl
      have hw : (drawingWires (oscillatorLaneOps blk (legacy n) n nBits latency width (startText n) stepText)).length = 3 := by
        cases legacy n <;> rfl
      rw [hn, hw]
      exact ⟨by omega, by omega⟩

theorem annotationText_exact (freq freqDiv : Int) :
    annotationText freq freqDiv = "lo at -" ++ toString freq ++ "/" ++ toString freqDiv := rfl

theorem generated_route (lanes : Nat) (sync : Option Nat) (children : Nat → Child)
    (p : Port) (h : p.lane < lanes) :
    (generate lanes sync children).driver p = some ⟨p.lane, p.waveform⟩ := by
  simp [generate, routing, h]

theorem generated_absent_route (lanes : Nat) (sync : Option Nat) (children : Nat → Child)
    (p : Port) (h : lanes ≤ p.lane) :
    (generate lanes sync children).driver p = none := by
  simp [generate, routing, Nat.not_lt.mpr h]

theorem generated_child_ports : childPort .sine = 1 ∧ childPort .cosine = 2 :=
  ⟨rfl, rfl⟩

theorem sync_wiring (p : OscParams) (images : OscImages p) :
    (oscillatorCircuit p images).syncPort = some 1 := rfl

theorem constant_no_sync (p : ConstantParams) (resolved : Nat → Casper.LoConst.Resolved) :
    (constantCircuit p resolved).syncPort = none := rfl

theorem sourceReset_portInputs (reset : Reset) :
    sourceReset (some 1) (portInputs reset) = reset := by
  exact Casper.Blocks.LoOscFamily.portInputs_reset reset

theorem publicPorts_length (lanes : Nat) : (publicPorts lanes).length = 2 * lanes := by
  induction lanes with
  | zero => simp [publicPorts]
  | succ n ih =>
      simp only [publicPorts, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
        List.length_nil] at *
      omega

theorem publicPorts_mem (lanes : Nat) (p : Port) : p ∈ publicPorts lanes ↔ p.lane < lanes := by
  cases p with
  | mk lane waveform =>
      cases waveform <;> simp [publicPorts]

theorem publicPorts_nodup (lanes : Nat) : (publicPorts lanes).Nodup := by
  induction lanes with
  | zero => simp [publicPorts]
  | succ n ih =>
      rw [publicPorts, List.range_succ, List.flatMap_append]
      change (publicPorts n ++ [Port.mk n .sine, Port.mk n .cosine]).Nodup
      rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      have ha' := (publicPorts_mem n a).1 ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> intro heq <;> cases heq <;>
        exact (Nat.lt_irrefl n) ha'

end Casper.Dds
