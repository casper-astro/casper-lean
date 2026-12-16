import Std

/-!
# `casper_library_reorder/barrel_switcher`: pinned source inventory

Literal identities of the pinned CASPER `m2025a` source
(`6989d899ee09873333fdad1b6c182869bcfa027f`): the `barrel_switcher` SubSystem
(SID 1) of `casper_library/casper_library_reorder.slx`, its saved mask, and the
redraw script `casper_library/barrel_switcher_init.m`.

Lean does not read SLX or MATLAB. Each definition below is reviewed literal data,
comparing the literal Lean text with
byte-pinned snapshots of the upstream files. The executable circuit semantics are
in `BarrelSwitcherModel`; this module describes the generated blocks and wiring.
-/

namespace Casper.Blocks.BarrelSwitcher

/-- Catalog entry of the formalized family. -/
def sourceCatalog : String := "casper_library_reorder/barrel_switcher"

/-- Pinned upstream commit (branch `refs/heads/m2025a`). -/
def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"

/-- Library file that stores the masked block. -/
def sourceLibrary : String := "casper_library/casper_library_reorder.slx"

/-- Redraw script called by the mask initialization. -/
def sourceInitializer : String := "casper_library/barrel_switcher_init.m"

/-- SID of the `barrel_switcher` SubSystem in `system_root.xml`. -/
def sourceSid : Nat := 1

/-- `Mask/Type`, checked by `check_mask_type(blk, 'barrel_switcher')` (line 49). -/
def sourceMaskType : String := "barrel_switcher"

/-- Saved mask `Initialization` callback (XML entities decoded). -/
def maskInitialization : String :=
  "barrel_switcher_init(gcb,...\n    'n_inputs', n_inputs, ...\n    'async', async);"

/-- Saved mask `Description`. The theorems derive the direction from the wiring;
    this text is recorded, not assumed. -/
def maskDescription : String :=
  "Shifts input to right by amount specified on sel,\nwrapping around into higher order bits."

/-- Saved mask defaults: the library copy stores `n_inputs = 0` (empty storage
    drawing) and the `async` checkbox `off`. -/
def maskDefaults : List (String × String) := [("n_inputs", "0"), ("async", "off")]

/-- The `defaults` cell of `barrel_switcher_init.m` lines 41-46. These are used
    only when an argument is absent from the call (`get_var` fallback). -/
def initializerDefaults : List (String × String) :=
  [("n_inputs", "1"), ("async", "off"), ("reg_retiming", "on"), ("draw_version", "3")]

theorem mask_defaults_exact :
    maskDefaults = [⟨"n_inputs", "0"⟩, ⟨"async", "off"⟩] := rfl

theorem initializer_defaults_exact :
    initializerDefaults =
      [⟨"n_inputs", "1"⟩, ⟨"async", "off"⟩, ⟨"reg_retiming", "on"⟩, ⟨"draw_version", "3"⟩] := rfl

/-- `Mux` latency literal, line 96 (`'latency', '1'`). -/
def muxLatency : Nat := 1

/-- `Delay1 .. Delay(n-1)` are drawn without a latency argument (lines 99-102);
    one clock is the Xilinx Delay default, an explicit vendor boundary. -/
def selectorDelayLatency : Nat := 1

/-- `Delay_sync` and `den` latency literal `num2str(n_inputs)` (lines 81, 164). -/
def sidebandLatency (n : Nat) : Nat := n

/-- `Slice<j>_<group>` literal `bit1 = -(j-1)` (line 125), relative to the input MSB. -/
def sliceBitOffset (j : Nat) : Int := -((j : Int) - 1)

/-- The initializer uses sprintf('Mux%d_%d', lane, stage). -/
def muxIndex (i j : Nat) : String := "Mux" ++ Nat.repr i ++ "_" ++ Nat.repr j

def sliceName (j group : Nat) : String := "Slice" ++ Nat.repr j ++ "_" ++ Nat.repr group

theorem mux_spelling (i j : Nat) :
    muxIndex i j = "Mux" ++ Nat.repr i ++ "_" ++ Nat.repr j := rfl

theorem decimal_pair {p : String} {i j k m : Nat}
    (h : p ++ Nat.repr i ++ "_" ++ Nat.repr j = p ++ Nat.repr k ++ "_" ++ Nat.repr m) :
    i = k ∧ j = m := by
  have digits (n : Nat) : ∀ c ∈ (Nat.repr n).toList, c.isDigit := by
    simpa using fun c hc => Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc
  have eq := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq,
    String.reduceToList, List.cons_append, List.nil_append] at eq
  have first := congrArg (List.takeWhile Char.isDigit) eq
  rw [List.takeWhile_append_of_pos (digits i), List.takeWhile_append_of_pos (digits k),
    List.takeWhile_cons_of_neg (by decide), List.takeWhile_cons_of_neg (by decide),
    List.append_nil, List.append_nil] at first
  rw [first, List.append_cancel_left_eq, List.cons.injEq] at eq
  exact ⟨Nat.repr_injective (String.toList_inj.mp first),
    Nat.repr_injective (String.toList_inj.mp eq.2)⟩

theorem muxIndex_injective {i j k m : Nat} (h : muxIndex i j = muxIndex k m) :
    i = k ∧ j = m := decimal_pair (p := "Mux") h

/-- CASPER-335. No bound on the stage, lane or selector width. -/
theorem mux_names_collision_free (i j k m : Nat) :
    muxIndex i j = muxIndex k m ↔ i = k ∧ j = m := by
  refine ⟨muxIndex_injective, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem slice_names_collision_free {j g k h : Nat} (e : sliceName j g = sliceName k h) :
    j = k ∧ g = h := decimal_pair (p := "Slice") e

/-- Signed mod(i-1-shift, lanes), written by cases for natural indices.
    A legal row needs at most one wrap. -/
def swRow (n j i : Nat) : Nat :=
  if 2 ^ n / 2 ^ j < i then i - 2 ^ n / 2 ^ j else i + 2 ^ n - 2 ^ n / 2 ^ j

/-- Public port identities drawn by the populated branch. Data lanes are 0-based
    here; lane `l` is the source port `In<l+1>` or `Out<l+1>`. -/
inductive PortName where
  | sel
  | syncIn
  | dataIn (lane : Nat)
  | en
  | syncOut
  | dataOut (lane : Nat)
  | dvalid
  deriving DecidableEq

/-- Input ports and numbers on a fresh populated draw: `sel` (`'Port', '1'`),
    `sync_in` (`'Port', '2'`), then `In1 .. In(2^n)` in creation order, then
    `en` (`'Port', num2str(2^n+3)`) only when `async` is `on`. -/
def inputPorts (n : Nat) (async : Bool) : List (PortName × Nat) :=
  [(PortName.sel, 1), (PortName.syncIn, 2)] ++
    (List.range (2 ^ n)).map (fun l => (PortName.dataIn l, l + 3)) ++
    (if async then [(PortName.en, 2 ^ n + 3)] else [])

/-- Output ports and numbers on a fresh populated draw: `sync_out`
    (`'Port', '1'`), `Out1 .. Out(2^n)`, then `dvalid`
    (`'Port', num2str(2^n+2)`) only when `async` is `on`. -/
def outputPorts (n : Nat) (async : Bool) : List (PortName × Nat) :=
  [(PortName.syncOut, 1)] ++
    (List.range (2 ^ n)).map (fun l => (PortName.dataOut l, l + 2)) ++
    (if async then [(PortName.dvalid, 2 ^ n + 2)] else [])

/-- Number of `Mux` children drawn by the populated branch (lines 91-98). -/
def muxCount (n : Nat) : Nat := n * 2 ^ n

/-- Number of selector `Delay<j>` children (lines 99-102). -/
def selectorDelayCount (n : Nat) : Nat := n - 1

/-- Partition the one-based lanes into consecutive groups. -/
def groupCount (n : Nat) : Nat := (2 ^ n + 1023) / 1024

def firstLane (g : Nat) : Nat := 1 + 1024 * (g - 1)

def groupSize (n g : Nat) : Nat := min 1024 (2 ^ n + 1 - firstLane g)

def groupOf (i : Nat) : Nat := (i - 1) / 1024 + 1

def sliceCount (n : Nat) : Nat := n * groupCount n

def lineCount (n : Nat) (async : Bool) : Nat :=
  2 + (n - 1) + sliceCount n + n * 2 ^ n + 3 * 2 ^ n +
    2 * 2 ^ n * (n - 1) + (if async then 2 else 0)

theorem group_partition {i n : Nat} (hi : 1 ≤ i) (hl : i ≤ 2 ^ n) :
    1 ≤ groupOf i ∧ groupOf i ≤ groupCount n ∧
    (∀ g, 1 ≤ g → (firstLane g ≤ i ∧ i < firstLane g + groupSize n g ↔ g = groupOf i)) ∧
    groupSize n (groupOf i) ≤ 1024 := by
  unfold groupOf groupSize firstLane groupCount
  refine ⟨by omega, by omega, ?_, by omega⟩
  intro g hg
  omega

/-- One-based loop inventory, preserving the order of each iteration's emissions. -/
def drawLoop {α : Type} (count : Nat) (body : Nat → List α) : List α :=
  (List.range count).flatMap fun k => body (k + 1)

theorem loop_unfold {α : Type} (k : Nat) (body : Nat → List α) :
    drawLoop 0 body = [] ∧ drawLoop (k + 1) body = drawLoop k body ++ body (k + 1) := by
  simp [drawLoop, List.range_succ]

theorem loop_member {α : Type} {k i : Nat} {body : Nat → List α} {x : α}
    (hi : 1 ≤ i) (hk : i ≤ k) (hx : x ∈ body i) : x ∈ drawLoop k body := by
  exact List.mem_flatMap.mpr ⟨i - 1, List.mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hi]⟩

/-- Optional port parameters are distinct from fresh automatic port numbers. -/
structure Node where
  name : String
  template : String
  position : Nat × Nat × Nat × Nat
  parameters : List (String × String)
  deriving DecidableEq

def delayName (j : Nat) : String := "Delay" ++ Nat.repr j

def sideNodes (n : Nat) (valid : Bool) : List Node :=
  let lanes := 2 ^ n
  let row := lanes + (if valid then 2 else 1)
  let y := 80 * row + 95
  [⟨if valid then "en" else "sync_in", "built-in/inport", (15,y,45,y+14),
    [("Port", if valid then Nat.repr (lanes+3) else "2")]⟩,
   ⟨if valid then "dvalid" else "sync_out", "built-in/outport", (135,y,165,y+14),
    [("Port", if valid then Nat.repr (lanes+2) else "1")]⟩,
   ⟨if valid then "den" else "Delay_sync", "xbsIndex_r4/Delay", (75,y,105,y+14),
    [("reg_retiming","on"), ("latency",Nat.repr (sidebandLatency n))]⟩]

def muxNode (i j : Nat) : Node :=
  ⟨muxIndex i j, "xbsIndex_r4/Mux", (15+150*j,67+80*i,40+150*j,133+80*i),
    [("latency",Nat.repr muxLatency)]⟩

def laneNodes (n i : Nat) : List Node :=
  [⟨"In" ++ Nat.repr i, "built-in/inport", (15,95+80*i,45,109+80*i), []⟩,
   ⟨"Out" ++ Nat.repr i, "built-in/outport", (15+150*(n+1),95+80*i,45+150*(n+1),109+80*i), []⟩] ++
    drawLoop n (fun j => [muxNode i j])

def selectorNode (j : Nat) : Node :=
  ⟨delayName j, "xbsIndex_r4/Delay", (15+150*j,15,45+150*j,45), [("reg_retiming","on")]⟩

def sliceNode (j g : Nat) : Node :=
  let x := 85+150*(j-1)
  let y := 91+80*(firstLane g-1)
  ⟨sliceName j g, "xbsIndex_r4/Slice", (x,y,x+45,y+28), [("bit1","-" ++ Nat.repr (j-1))]⟩

def generatedNodes (n : Nat) (a : Bool) : List Node :=
  if n = 0 then [] else
  [⟨"sel", "built-in/inport", (15,23,45,37), [("Port","1")]⟩] ++ sideNodes n false ++
  drawLoop (2 ^ n) (laneNodes n) ++ drawLoop (n-1) (fun j => [selectorNode j]) ++
  drawLoop n (fun j => drawLoop (groupCount n) (fun g => [sliceNode j g])) ++
  (if a then sideNodes n true else [])

/-- All source endpoints use port 1. Store both port numbers explicitly. -/
structure Wire where
  src : String
  fromPort : Nat
  dst : String
  toPort : Nat

def selectSrc (j : Nat) : String := if j > 1 then delayName (j-1) else "sel"

def groupWires (n j g : Nat) : List Wire :=
  [⟨selectSrc j, 1, sliceName j g, 1⟩] ++
  drawLoop (groupSize n g) (fun k => [⟨sliceName j g, 1, muxIndex (firstLane g + k - 1) j, 1⟩])

def laneWires (n i : Nat) : List Wire :=
  [⟨"In" ++ Nat.repr i, 1, muxIndex i 1, 2⟩,
   ⟨"In" ++ Nat.repr i, 1, muxIndex (swRow n 1 i) 1, 3⟩,
   ⟨muxIndex i n, 1, "Out" ++ Nat.repr i, 1⟩]

def stageWires (n i j : Nat) : List Wire :=
  [⟨muxIndex i j, 1, muxIndex i (j+1), 2⟩,
   ⟨muxIndex i j, 1, muxIndex (swRow n (j+1) i) (j+1), 3⟩]

def generatedWires (n : Nat) (a : Bool) : List Wire :=
  if n = 0 then [] else
  [⟨"sync_in",1,"Delay_sync",1⟩, ⟨"Delay_sync",1,"sync_out",1⟩] ++
  drawLoop (n-1) (fun j => [⟨selectSrc j,1,delayName j,1⟩]) ++
  drawLoop n (fun j => drawLoop (groupCount n) (groupWires n j)) ++
  drawLoop (2 ^ n) (laneWires n) ++
  drawLoop (2 ^ n) (fun i => drawLoop (n-1) (stageWires n i)) ++
  (if a then [⟨"en",1,"den",1⟩, ⟨"den",1,"dvalid",1⟩] else [])

/-! Exact source equations. Each nested constructor and loop has its own contract so
changes in a child cannot be hidden by a parent equality mentioning that child. -/

theorem side_parameters (n : Nat) (v : Bool) :
    let m := 2 ^ n
    let y := 80 * (m + if v then 2 else 1) + 95
    sideNodes n v =
    [⟨if v then "en" else "sync_in", "built-in/inport", (15,y,45,y+14),
      [("Port", if v then Nat.repr (m+3) else "2")]⟩,
     ⟨if v then "dvalid" else "sync_out", "built-in/outport", (135,y,165,y+14),
      [("Port", if v then Nat.repr (m+2) else "1")]⟩,
     ⟨if v then "den" else "Delay_sync", "xbsIndex_r4/Delay", (75,y,105,y+14),
      [("reg_retiming","on"), ("latency",Nat.repr n)]⟩] := rfl

theorem lane_inventory (n i j : Nat) :
    laneNodes n i =
      [⟨"In" ++ Nat.repr i, "built-in/inport", (15,95+80*i,45,109+80*i), []⟩,
       ⟨"Out" ++ Nat.repr i, "built-in/outport", (15+150*(n+1),95+80*i,45+150*(n+1),109+80*i), []⟩] ++
      drawLoop n (fun k => [muxNode i k]) ∧
    muxNode i j = ⟨muxIndex i j, "xbsIndex_r4/Mux", (15+150*j,67+80*i,40+150*j,133+80*i),
      [("latency","1")]⟩ := ⟨rfl, rfl⟩

theorem selector_inventory (j g : Nat) :
    let x := 85+150*(j-1)
    let y := 91+80*(firstLane g-1)
    sliceName j g = "Slice" ++ Nat.repr j ++ "_" ++ Nat.repr g ∧
    sliceNode j g = ⟨sliceName j g, "xbsIndex_r4/Slice", (x,y,x+45,y+28),
      [("bit1","-" ++ Nat.repr (j-1))]⟩ ∧
    selectorNode j = ⟨"Delay" ++ Nat.repr j, "xbsIndex_r4/Delay",
      (15+150*j,15,45+150*j,45), [("reg_retiming","on")]⟩ ∧
    selectorDelayLatency = 1 ∧ sliceBitOffset j = -((j : Int) - 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem node_inventory (n : Nat) (a : Bool) :
    generatedNodes n a = if n = 0 then [] else
      [⟨"sel", "built-in/inport", (15,23,45,37), [("Port","1")]⟩] ++ sideNodes n false ++
      drawLoop (2 ^ n) (laneNodes n) ++ drawLoop (n-1) (fun j => [selectorNode j]) ++
      drawLoop n (fun j => drawLoop ((2 ^ n + 1023) / 1024) (fun g => [sliceNode j g])) ++
      (if a then sideNodes n true else []) := rfl

theorem route_inventory (n i j g : Nat) :
    selectSrc j = (if j > 1 then "Delay" ++ Nat.repr (j-1) else "sel") ∧
    firstLane g = 1 + 1024 * (g - 1) ∧ groupSize n g = min 1024 (2 ^ n + 1 - firstLane g) ∧
    groupWires n j g = [⟨selectSrc j,1,sliceName j g,1⟩] ++
      drawLoop (groupSize n g) (fun k => [⟨sliceName j g,1,muxIndex (firstLane g + k - 1) j,1⟩]) ∧
    laneWires n i = [⟨"In" ++ Nat.repr i,1,muxIndex i 1,2⟩,
      ⟨"In" ++ Nat.repr i,1,muxIndex (swRow n 1 i) 1,3⟩,
      ⟨muxIndex i n,1,"Out" ++ Nat.repr i,1⟩] ∧
    stageWires n i j = [⟨muxIndex i j,1,muxIndex i (j+1),2⟩,
      ⟨muxIndex i j,1,muxIndex (swRow n (j+1) i) (j+1),3⟩] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wire_inventory (n : Nat) (a : Bool) :
    generatedWires n a = if n = 0 then [] else
      [⟨"sync_in",1,"Delay_sync",1⟩, ⟨"Delay_sync",1,"sync_out",1⟩] ++
      drawLoop (n-1) (fun j => [⟨selectSrc j,1,"Delay" ++ Nat.repr j,1⟩]) ++
      drawLoop n (fun j => drawLoop (groupCount n) (groupWires n j)) ++
      drawLoop (2 ^ n) (laneWires n) ++
      drawLoop (2 ^ n) (fun i => drawLoop (n-1) (stageWires n i)) ++
      (if a then [⟨"en",1,"den",1⟩, ⟨"den",1,"dvalid",1⟩] else []) := rfl

theorem port_inventory (n : Nat) (a : Bool) :
    inputPorts n a = [(.sel,1),(.syncIn,2)] ++
      (List.range (2^n)).map (fun l => (PortName.dataIn l,l+3)) ++
      (if a then [(.en,2^n+3)] else []) ∧
    outputPorts n a = [(.syncOut,1)] ++
      (List.range (2^n)).map (fun l => (PortName.dataOut l,l+2)) ++
      (if a then [(.dvalid,2^n+2)] else []) ∧
    muxCount n = n * 2^n ∧ selectorDelayCount n = n-1 ∧
    sliceCount n = n * ((2^n+1023)/1024) ∧
    lineCount n a = 2 + (n-1) + sliceCount n + n * 2^n + 3 * 2^n +
      2 * 2^n * (n-1) + (if a then 2 else 0) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Casper.Blocks.BarrelSwitcher
