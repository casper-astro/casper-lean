import CasperLean.Blocks.LoOscConfig
import CasperLean.Blocks.LoOscCounter
import CasperLean.Blocks.SincosContract
import CasperLean.Blocks.SincosSource

/-!
# Executable represented `lo_osc` circuit

The counter and the two ROM register chains are executed, rather than postulated
correct.  This is a family-local composition of the accepted sincos interpreter,
not `Casper.HW.Netlist.run`.  The public specification below uses an independent
reset-age formula and finite image functions, never the circuit generator,
counter recurrence, ROM-list reader, or register-chain interpreter.

Primitive resolution is explicit: modulo up-counting with synchronous reset,
signed ROM metadata, and zero-initialized ROM pipelines.  The MATLAB source
does not fix every inherited vendor setting.  The source contract and numerical
reference policies preserve that external correspondence boundary.
-/

namespace Casper.Blocks.LoOscFamily

abbrev Reset := Nat → Bool
abbrev PublicInputs := Nat → Nat → Bool
abbrev Token := SincosFamily.Token Unit

/-- Fixed child options from `lo_osc_init.m:66–71`. -/
def childConfig (c : Config) : SincosFamily.Config :=
  { mode := .both, negSin := true, negCos := false, symmetric := false
    handleSync := false, depthBits := c.width, bitWidth := c.bitWidth
    latency := c.latency }

abbrev Images (c : Config) := SincosFamily.Images (childConfig c)

/-- The two active stateful components and their actual connecting ports.
The lookup contains two materialized finite ROM lists, with their own delay
paths. The counter consumes the designated public reset port. -/
structure Circuit where
  counterWidth : Nat
  counterStart : Int
  counterStep : Int
  resetPort : Nat
  thetaPort : Nat
  lookup : SincosFamily.Drawing
  outputNames : List String

def generate (c : Config) (images : Images c) : Circuit :=
  { counterWidth := c.width, counterStart := c.start, counterStep := c.step
    resetPort := 1, thetaPort := 1
    lookup := SincosFamily.generate (childConfig c) images
    outputNames := ["sin", "cos"] }

/-- The single Boolean input is sync on port 1; no public enable or valid port
exists. Other input-port numbers are ignored by the generated circuit. -/
def portInputs (reset : Reset) : PublicInputs :=
  fun port t => if port = 1 then reset t else false

/-- Executable counter-to-ROM wire. Every clock contributes a request, including
reset clocks. The request at t reads the counter before edge t updates it. -/
def wiredInputs (g : Circuit) (ins : PublicInputs) : SincosFamily.Inputs Unit :=
  fun port t => if port = g.thetaPort then
    some (.address (counterAddress g.counterWidth g.counterStart g.counterStep
      (ins g.resetPort) t).val) else none

def outputAt (g : Circuit) (ins : PublicInputs) (port t : Nat) : Option Token :=
  SincosFamily.outputAt g.lookup (wiredInputs g ins) () port t

/-- Inclusive finite execution; each row retains its source output port label.
Unbounded pointwise semantics is `outputAt`; no simulation horizon enters it. -/
def run (g : Circuit) (ins : PublicInputs) (T : Nat) :=
  SincosFamily.run g.lookup (wiredInputs g ins) () T

def childInputs (c : Config) (reset : Reset) : SincosFamily.Inputs Unit :=
  SincosFamily.portInputs (childConfig c)
    (fun t => some (counterAddress c.width c.start c.step reset t).val)
    (fun _ => none)

/-- The independent decoded word format: two scalar signed words, no complex
packing, width `n_bits`, binary point `n_bits - 1`. -/
def word (c : Config) (bits : Nat) : SincosFamily.DataWord :=
  ⟨bits, c.bitWidth, (c.bitWidth : Int) - 1, true⟩

/-- Independent public sample: closed-form modular phase since the most recent
reset, direct finite-image lookup, and exact input-clock identity. -/
def sampleSpec (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) : Token :=
  ⟨.data (word c (images w (specAddress c.width c.start c.step reset t)).val),
    some t⟩

def dataSpec (c : Config) (images : Images c) (reset : Reset)
    (w : SincosFamily.Waveform) (t : Nat) : Option Token :=
  if t < c.latency then some ⟨.data (word c 0), none⟩
  else some (sampleSpec c images reset w (t - c.latency))

/-- Ports other than 1 and 2 are absent, at every time. -/
def publicSpec (c : Config) (images : Images c) (reset : Reset)
    (port t : Nat) : Option Token :=
  if port = 1 then dataSpec c images reset .sine t
  else if port = 2 then dataSpec c images reset .cosine t
  else none

def specRun (c : Config) (images : Images c) (reset : Reset) (T : Nat) :=
  [1, 2].map (fun port =>
    (port, (List.range (T + 1)).map (publicSpec c images reset port)))

/-- Successful empty source configuration has no active lookup paths or public
outputs. The uniform descriptor retains inert counter/port fields; they do not
contribute observable execution state. This differs from an out-of-domain input. -/
def emptyCircuit : Circuit :=
  { counterWidth := 0, counterStart := 0, counterStep := 0, resetPort := 1
    thetaPort := 1, lookup := ⟨[], []⟩, outputNames := [] }

theorem child_fixed_options (c : Config) :
    (childConfig c).mode = .both ∧ (childConfig c).negSin = true ∧
    (childConfig c).negCos = false ∧ (childConfig c).symmetric = false ∧
    (childConfig c).handleSync = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem generated_counter_parameters (c : Config) (images : Images c) :
    (generate c images).counterWidth = c.width ∧
    (generate c images).counterStart = c.start ∧
    (generate c images).counterStep = c.step ∧
    (generate c images).resetPort = 1 ∧
    (generate c images).thetaPort = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem generated_lookup_structure (c : Config) (images : Images c) :
    (generate c images).lookup.inputPorts = [1] ∧
    (generate c images).lookup.paths =
      [.rom (SincosFamily.makeROM (childConfig c) images "rom0" .sine),
       .rom (SincosFamily.makeROM (childConfig c) images "rom1" .cosine)] ∧
    (generate c images).outputNames = ["sin", "cos"] := by
  have hw : c.width ≠ 0 := Nat.ne_of_gt c.width_pos
  simp [generate, SincosFamily.generate, childConfig, SincosFamily.thetaPort, SincosFamily.inputBase, hw]

theorem generated_rom_metadata (c : Config) (images : Images c)
    (name : String) (w : SincosFamily.Waveform) :
    (SincosFamily.makeROM (childConfig c) images name w).width = c.bitWidth ∧
    (SincosFamily.makeROM (childConfig c) images name w).binaryPoint = (c.bitWidth : Int) - 1 ∧
    (SincosFamily.makeROM (childConfig c) images name w).latency = c.latency ∧
    (SincosFamily.makeROM (childConfig c) images name w).contents.length = 2 ^ c.width := by
  simp [SincosFamily.makeROM, childConfig, SincosFamily.binaryPoint, SincosFamily.coefficientBinPoint]

theorem generated_expressions (c : Config) :
    SincosFamily.expression (childConfig c) .sine = ⟨.sine, true, c.width⟩ ∧
    SincosFamily.expression (childConfig c) .cosine = ⟨.cosine, false, c.width⟩ := by
  exact ⟨rfl, rfl⟩

theorem portInputs_reset (reset : Reset) : (portInputs reset) 1 = reset := by
  funext t
  simp [portInputs]

theorem wiredInputs_generated (c : Config) (images : Images c) (reset : Reset) :
    wiredInputs (generate c images) (portInputs reset) = childInputs c reset := by
  funext port t
  simp [wiredInputs, generate, portInputs_reset, childInputs, SincosFamily.portInputs,
    childConfig, SincosFamily.thetaPort, SincosFamily.inputBase]

theorem childInputs_address (c : Config) (reset : Reset) (t : Nat) :
    SincosFamily.addressAt (childInputs c reset) (SincosFamily.thetaPort (childConfig c)) t =
      some (counterAddress c.width c.start c.step reset t).val := by
  exact SincosFamily.portInputs_theta (childConfig c) _ _ t

theorem empty_output (ins : PublicInputs) (port t : Nat) :
    outputAt emptyCircuit ins port t = none := rfl

theorem empty_run (ins : PublicInputs) (T : Nat) :
    run emptyCircuit ins T = [] := rfl

/- Source requests keep both set_param phases and the hierarchical edit order.
   Child port names are local to their containing subsystem. -/
open SincosFamily (Child Edit)

def countText (low : Bool) : String :=
  if low then "double(counter_width)+2" else "double(counter_width)"

def counterSettings (low : Bool) : List (String × String) :=
  let scale := if low then "*4" else ""
  [("n_bits", countText low), ("start_count", "double(counter_start)" ++ scale),
   ("cnt_by_val", "double(counter_step)" ++ scale)]

def childSettings (low : Bool) : List (String × String) :=
  [("func","sine and cosine"), ("neg_sin","on"), ("neg_cos","off"), ("symmetric","off"),
   ("handle_sync","off"), ("depth_bits", countText low), ("bit_width","n_bits"),
   ("bram_latency","csp_latency")]

def childRequest (raw : RawConfig) : SincosFamily.RawParameters :=
  { func := "sine and cosine", negSin := "on", negCos := "off", symmetric := "off"
    handleSync := "off", depthBits := effectiveWidth raw, bitWidth := raw.bitWidth
    latency := raw.latency }

def lookupEdits (raw : RawConfig) : List Edit :=
  let p := childRequest raw
  match SincosFamily.sourcePlan p with
  | .drawing d => SincosFamily.drawingEdits p d
  | _ => []

/-- Reuse, subsequent settings, recursive edits, then siblings in source order. -/
inductive Drawing where
  | done
  | block (b : Child) (update : List (String × String)) (inside rest : Drawing)
  | line (src dst : String) (rest : Drawing)

def insideDrawing : List Edit → Drawing
  | [] => .done
  | .reuse b :: es => .block b [] .done (insideDrawing es)
  | .wire s d :: es => .line s d (insideDrawing es)

def prefixDrawing (low : Bool) : Drawing :=
  .block ⟨"sync","built-in/Inport",[("Port","1")],[20,63,50,77]⟩ [] .done (
  .block ⟨"counter","xbsIndex_r4/Counter",[("rst","on"),("use_rpm","off")],[80,42,125,98]⟩
    (counterSettings low) .done .done)

def parentDrawing (low : Bool) (es : List Edit) : Drawing :=
  .block ⟨"sync","built-in/Inport",[("Port","1")],[20,63,50,77]⟩ [] .done (
  .block ⟨"counter","xbsIndex_r4/Counter",[("rst","on"),("use_rpm","off")],[80,42,125,98]⟩
    (counterSettings low) .done (
  .block ⟨"sincos","casper_library_downconverter/sincos",childSettings low,[150,42,200,98]⟩
    [] (insideDrawing es) (
  .block ⟨"sin","built-in/Outport",[("Port","1")],[235,48,265,62]⟩ [] .done (
  .block ⟨"cos","built-in/Outport",[("Port","2")],[235,78,265,92]⟩ [] .done (
  .line "sync/1" "counter/1" (
  .line "counter/1" "sincos/1" (
  .line "sincos/2" "cos/1" (
  .line "sincos/1" "sin/1" .done))))))))

def requestedDrawing (r : RawConfig) : Drawing :=
  if r.bitWidth = 0 then .done else parentDrawing (decide (r.counterWidth < 3)) (lookupEdits r)

def generatedNodes (path : List String) : Drawing → List (List String × Child)
  | .done => []
  | .block b more sub rest =>
    (path, {b with settings := b.settings ++ more}) ::
      (generatedNodes (path ++ [b.name]) sub ++ generatedNodes path rest)
  | .line _ _ rest => generatedNodes path rest

def generatedWires (path : List String) : Drawing → List (List String × String × String)
  | .done => []
  | .block b _ sub rest =>
    generatedWires (path ++ [b.name]) sub ++ generatedWires path rest
  | .line s d rest => (path,s,d) :: generatedWires path rest

theorem inventory_unfold (path : List String) (b : Child) (more : List (String × String))
    (sub rest : Drawing) (s d : String) :
    generatedNodes path .done = [] ∧ generatedWires path .done = [] ∧
    generatedNodes path (.block b more sub rest) =
      (path, ⟨b.name, b.reference, b.settings ++ more, b.position⟩) ::
        (generatedNodes (path ++ [b.name]) sub ++ generatedNodes path rest) ∧
    generatedNodes path (.line s d rest) = generatedNodes path rest ∧
    generatedWires path (.block b more sub rest) =
      generatedWires (path ++ [b.name]) sub ++ generatedWires path rest ∧
    generatedWires path (.line s d rest) = (path,s,d) :: generatedWires path rest :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem inside_unfold (b : Child) (s d : String) (es : List Edit) :
    insideDrawing [] = .done ∧
    insideDrawing (.reuse b :: es) = .block b [] .done (insideDrawing es) ∧
    insideDrawing (.wire s d :: es) = .line s d (insideDrawing es) := ⟨rfl,rfl,rfl⟩

theorem prefix_exact (low : Bool) :
    let width := if low then "double(counter_width)+2" else "double(counter_width)"
    let start := if low then "double(counter_start)*4" else "double(counter_start)"
    let step := if low then "double(counter_step)*4" else "double(counter_step)"
    prefixDrawing low =
      .block ⟨"sync","built-in/Inport",[("Port","1")],[20,63,50,77]⟩ [] .done (
      .block ⟨"counter","xbsIndex_r4/Counter",[("rst","on"),("use_rpm","off")],[80,42,125,98]⟩
        [("n_bits",width),("start_count",start),("cnt_by_val",step)] .done .done) := by
  cases low <;> rfl

theorem parent_exact (low : Bool) (es : List Edit) :
    let width := if low then "double(counter_width)+2" else "double(counter_width)"
    let start := if low then "double(counter_start)*4" else "double(counter_start)"
    let step := if low then "double(counter_step)*4" else "double(counter_step)"
    parentDrawing low es =
      .block ⟨"sync","built-in/Inport",[("Port","1")],[20,63,50,77]⟩ [] .done (
      .block ⟨"counter","xbsIndex_r4/Counter",[("rst","on"),("use_rpm","off")],[80,42,125,98]⟩
        [("n_bits",width),("start_count",start),("cnt_by_val",step)] .done (
      .block ⟨"sincos","casper_library_downconverter/sincos",
        [("func","sine and cosine"),("neg_sin","on"),("neg_cos","off"),("symmetric","off"),
         ("handle_sync","off"),("depth_bits",width),("bit_width","n_bits"),
         ("bram_latency","csp_latency")],[150,42,200,98]⟩ [] (insideDrawing es) (
      .block ⟨"sin","built-in/Outport",[("Port","1")],[235,48,265,62]⟩ [] .done (
      .block ⟨"cos","built-in/Outport",[("Port","2")],[235,78,265,92]⟩ [] .done (
      .line "sync/1" "counter/1" (
      .line "counter/1" "sincos/1" (
      .line "sincos/2" "cos/1" (
      .line "sincos/1" "sin/1" .done)))))))) := by cases low <;> rfl

/-- Independent transcript for the configured child, including every ROM parameter. -/
def expectedLookup : List Edit :=
  [.reuse ⟨"theta","built-in/inport",[("Port","1")],[80,130,110,150]⟩,
   .reuse ⟨"-sine","built-in/outport",[("Port","1")],[500,130,530,150]⟩,
   .reuse ⟨"cos","built-in/outport",[("Port","2")],[500,190,530,210]⟩,
   .reuse ⟨"rom0","xbsIndex_r4/ROM",
     [("depth","2^double(depth_bits)"),
      ("initVector","-sin(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"),
      ("latency","double(bram_latency)"),("n_bits","double(bit_width)"),
      ("bin_pt","double(bit_width)-1")],[180,120,240,160]⟩,
   .wire "theta/1" "rom0/1", .wire "rom0/1" "-sine/1",
   .reuse ⟨"rom1","xbsIndex_r4/ROM",
     [("depth","2^double(depth_bits)"),
      ("initVector","cos(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"),
      ("latency","double(bram_latency)"),("n_bits","double(bit_width)"),
      ("bin_pt","double(bit_width)-1")],[180,180,240,220]⟩,
   .wire "theta/1" "rom1/1", .wire "rom1/1" "cos/1"]

theorem child_request_exact (r : RawConfig) :
    childRequest r = ⟨"sincos","sine and cosine","on","off","off","off",
      effectiveWidth r,r.bitWidth,r.latency⟩ := rfl

theorem lookup_exact (r : RawConfig) :
    lookupEdits r = if effectiveWidth r = 0 then [] else expectedLookup := by
  by_cases hz : effectiveWidth r = 0
  · rw [lookupEdits, SincosFamily.sourcePlan_zero_priority _ rfl hz, ite_eq_left hz]
  · rw [lookupEdits, SincosFamily.sourcePlan_forwards_integers _ .both rfl hz rfl, ite_eq_right hz]
    exact SincosFamily.source_graph_exact (childRequest r) .both

theorem drawing_exact (r : RawConfig) :
    requestedDrawing r =
      if r.bitWidth = 0 then .done else parentDrawing (decide (r.counterWidth < 3))
        (if effectiveWidth r = 0 then [] else expectedLookup) := by
  rw [requestedDrawing, lookup_exact]

theorem running_graph (r : RawConfig) (c : Config) (h : resolve r = .running c)
    (images : Images c) :
    childRequest r = SincosFamily.rawOfConfig (childConfig c) ∧
    SincosFamily.sourcePlan (childRequest r) = .drawing (generate c images).lookup.request ∧
    SincosFamily.drawingEdits (childRequest r) (generate c images).lookup.request = expectedLookup ∧
    requestedDrawing r = parentDrawing (decide (r.counterWidth < 3)) expectedLookup := by
  obtain ⟨hb, hw, hl, _, _⟩ := resolve_running_preserves_integers r c h
  have hc : childRequest r = SincosFamily.rawOfConfig (childConfig c) := by
    rw [child_request_exact, ← hw, ← hb, ← hl]
    rfl
  have hp : SincosFamily.sourcePlan (childRequest r) = .drawing (generate c images).lookup.request := by
    rw [hc]
    exact SincosFamily.sourcePlan_generate_bridge _ _ c.width_pos
  have hd := (resolve_running_fields r c h).1
  have hx := lookup_exact r
  rw [ite_eq_right (ne_of_gt hd.2.1), lookupEdits, hp] at hx
  refine ⟨hc, hp, hx, ?_⟩
  rw [drawing_exact, ite_eq_right (ne_of_gt hd.1), ite_eq_right (ne_of_gt hd.2.1)]

theorem graph_inventory (low : Bool) :
    (generatedNodes [] (parentDrawing low expectedLookup)).map
      (fun n => (n.1,n.2.name)) =
      [([],"sync"),([],"counter"),([],"sincos"),(["sincos"],"theta"),(["sincos"],"-sine"),
       (["sincos"],"cos"),(["sincos"],"rom0"),(["sincos"],"rom1"),([],"sin"),([],"cos")] ∧
    generatedWires [] (parentDrawing low expectedLookup) =
      [(["sincos"],"theta/1","rom0/1"),(["sincos"],"rom0/1","-sine/1"),
       (["sincos"],"theta/1","rom1/1"),(["sincos"],"rom1/1","cos/1"),
       ([],"sync/1","counter/1"),([],"counter/1","sincos/1"),
       ([],"sincos/2","cos/1"),([],"sincos/1","sin/1")] := ⟨rfl,rfl⟩

theorem generator_exact (c : Config) (images : Images c) :
    childConfig c = ⟨.both,true,false,false,false,c.width,c.bitWidth,c.latency⟩ ∧
    generate c images = ⟨c.width,c.start,c.step,1,1,
      SincosFamily.generate (childConfig c) images,["sin","cos"]⟩ ∧
    emptyCircuit = ⟨0,0,0,1,1,⟨[],[]⟩,[]⟩ := ⟨rfl,rfl,rfl⟩

end Casper.Blocks.LoOscFamily
