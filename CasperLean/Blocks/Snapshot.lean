/-
  `casper_library_scopes/snapshot` (`snapshot_init.m`): capture `2^nsamples` words of `din` into
  a shared BRAM after a trigger. The init script draws the top level; its parts `basic_ctrl` (with
  `dram_munge`), `delay`, `stop_gen` and `add_gen` are static library subsystems (their mask inits
  only set the DRAM switch, `data_choice`'s width and a DSP48/fabric choice), transcribed here from
  the library. Software registers are modelled as values from (`ext`) or to (`tap`) the processor;
  the BRAM as a `tap` on its write port (address, data, write enable).

  `ctrl` register bits (`ctrl_split`): 0 arm (a rising edge starts a capture), 1 trigger now
  (ignore `trig`), 2 every cycle valid (ignore `we`), 3 circular capture.
-/
import CasperLean.Blocks.Bus
import CasperLean.Blocks.Timing

namespace Casper.Blocks

open Casper.Fixed Casper.HW

namespace Snap

def bty : Ty := { w := 1, bool := true }

/-- A Boolean constant. -/
def cB (b : Bool) : Prim := .constant bty (if b then 1 else 0) (if b then "1" else "0")

def cU (w k : ℕ) : Prim := .constant { w := w } k (toString k)

/-- `"name/port"`. -/
def ep (s : String) : String × ℕ :=
  match s.splitOn "/" with
  | [n, p] => (n, p.toNat!)
  | _ => (s, 1)

/-- Wires from `"src/k"` to each `"dst/j"`. -/
def ws (src : String) (dsts : List String) : List (Wire String) :=
  let (s, sp) := ep src
  dsts.map fun d => let (dn, dp) := ep d; ⟨s, sp, dn, dp⟩

def mk (blocks : List (String × Prim)) (wires : List (Wire String)) : Netlist String :=
  ⟨blocks, wires, id⟩

def edgeLib (e : String) : Prim :=
  .lib "casper_library_misc/edge_detect" [("edge", e), ("polarity", "Active High")] 1 1
    (Netlist.sem 64 (edgeDetect e "Active High"))

def regR (init : ℤ := 0) : Prim := .regRE true true init
def regE : Prim := .regRE false true 0

/-- `basic_ctrl/dram_munge` (Goto/From pairs wired directly). With `dram` off it passes `vin`,
`din` (converted to `UFix_W_0`) and `we` through. -/
def dramMunge (W : ℕ) (dram : Bool) : Netlist String :=
  mk ([("vin", .inport 1), ("din", .inport 2), ("we", .inport 3), ("init", .inport 4),
    ("vout", .outport 1), ("dout", .outport 2), ("we_o", .outport 3),
    ("Concat", .concat 4), ("Concat1", .concat 4), ("Constant", cU 8 0),
    ("Delay", .delay 1 false), ("Delay1", .delay 1 false),
    ("Logical", .logical .and 2 1), ("Logical1", .logical .or 2 0), ("Logical2", .logical .and 2 0),
    ("Mux1", .mux 2 1), ("Register", regE), ("Register1", regE), ("Register2", regE),
    ("Register3", regE), ("Register4", regR), ("Register5", regE),
    ("data_choice", .muxUser 2 0 .unsigned W 0),
    ("dout_count", .counter { w := 1, rst := true, en := true }), ("dram", cB dram),
    ("input_count", .counter { w := 2, rst := true, en := true }),
    ("vout_choice", .mux 2 0), ("we_choice", .mux 2 0)] ++
    (List.range 4).map (fun k => (s!"con{k}", cU 2 k)) ++
    ["Relational", "Relational1", "Relational2", "Relational3"].map (·, .relational "a=b" 0))
  (ws "Concat/1" ["Mux1/2"] ++ ws "Concat1/1" ["Mux1/3"] ++
   ws "Constant/1" ["Concat/1", "Concat/3", "Concat1/1", "Concat1/3"] ++
   ws "Delay/1" ["Logical1/2"] ++ ws "Delay1/1" ["we_choice/3"] ++
   ws "init/1" ["dout_count/1", "Register4/1", "Register4/3", "input_count/1"] ++
   ws "we/1" ["we_choice/2", "Logical2/2", "Register4/2", "Logical/2", "input_count/2"] ++
   ws "din/1" ["data_choice/2", "Register/1", "Register1/1", "Register2/1", "Register3/1"] ++
   ws "vin/1" ["vout_choice/2", "Register5/1"] ++
   ws "Logical/1" ["Delay/1", "Logical1/1"] ++ ws "Logical1/1" ["Delay1/1", "dout_count/2"] ++
   ws "Logical2/1" ["Register5/2"] ++ ws "Mux1/1" ["data_choice/3"] ++
   ws "Register/1" ["Concat/2"] ++ ws "Register1/1" ["Concat/4"] ++
   ws "Register2/1" ["Concat1/2"] ++ ws "Register3/1" ["Concat1/4"] ++
   ws "Register4/1" ["Logical2/1"] ++ ws "Register5/1" ["vout_choice/3"] ++
   ws "Relational/1" ["Register/2"] ++ ws "Relational1/1" ["Register1/2"] ++
   ws "Relational2/1" ["Register2/2"] ++ ws "Relational3/1" ["Logical/1", "Register3/2"] ++
   ws "con0/1" ["Relational/2"] ++ ws "con1/1" ["Relational1/2"] ++ ws "con2/1" ["Relational2/2"] ++
   ws "con3/1" ["Relational3/2"] ++ ws "data_choice/1" ["dout/1"] ++ ws "dout_count/1" ["Mux1/1"] ++
   ws "dram/1" ["data_choice/1", "vout_choice/1", "we_choice/1"] ++
   ws "input_count/1" ["Relational/1", "Relational1/1", "Relational2/1", "Relational3/1"] ++
   ws "vout_choice/1" ["vout/1"] ++ ws "we_choice/1" ["we_o/1"])

/-- `basic_ctrl`: arms on a rising edge of `ctrl` bit 0 (`init`), then latches `go` at the first
trigger (`trig`, or immediately with bit 1) after arming; `we` is replaced by 1 with bit 2. -/
def basicCtrl (W : ℕ) (dram : Bool) : Netlist String :=
  mk [("vin", .inport 1), ("din", .inport 2), ("we", .inport 3), ("trig", .inport 4),
    ("ctrl", .inport 5), ("stopi", .inport 6),
    ("vout", .outport 1), ("dout", .outport 2), ("we_o", .outport 3), ("go", .outport 4),
    ("stop", .outport 5), ("init", .outport 6),
    ("dram_munge", .lib "casper_library_scopes/snapshot/basic_ctrl/dram_munge" [] 4 3
      (Netlist.sem 64 (pure (dramMunge W dram) : Except String _))),
    ("Constant", cB true), ("Constant1", cB true), ("Constant2", cB true),
    ("Delay1", .delay 1 false), ("Delay2", .delay 1 false), ("Delay3", .delay 1 false),
    ("Inverter", .inverter 0), ("Logical", .logical .and 2 0), ("Mux1", .mux 2 0), ("Mux2", .mux 2 0),
    ("Register1", regR), ("Register6", regR), ("edge_detect", edgeLib "Rising"),
    ("enable", .sliceL 1 0 true), ("trig_src", .sliceL 1 1 true), ("valid_src", .sliceL 1 2 true)]
  (ws "Constant/1" ["Register1/1"] ++ ws "Constant1/1" ["Mux2/3"] ++ ws "Constant2/1" ["Mux1/3"] ++
   ws "Delay1/1" ["edge_detect/1"] ++ ws "Delay2/1" ["Mux2/1"] ++ ws "Delay3/1" ["Mux1/1"] ++
   ws "Inverter/1" ["Logical/2"] ++ ws "Logical/1" ["Register1/2"] ++ ws "Mux1/1" ["dram_munge/3"] ++
   ws "Mux2/1" ["Logical/1", "Register6/1"] ++ ws "Register1/1" ["Register6/3"] ++
   ws "Register6/1" ["go/1"] ++ ws "ctrl/1" ["enable/1", "trig_src/1", "valid_src/1"] ++
   ws "din/1" ["dram_munge/2"] ++ ws "dram_munge/1" ["vout/1"] ++ ws "dram_munge/2" ["dout/1"] ++
   ws "dram_munge/3" ["we_o/1"] ++
   ws "edge_detect/1" ["Inverter/1", "Register1/3", "Register6/2", "dram_munge/4", "init/1"] ++
   ws "enable/1" ["Delay1/1"] ++ ws "stopi/1" ["stop/1"] ++ ws "trig/1" ["Mux2/2"] ++
   ws "trig_src/1" ["Delay2/1"] ++ ws "valid_src/1" ["Delay3/1"] ++ ws "vin/1" ["dram_munge/1"] ++
   ws "we/1" ["Mux1/2"])

/-- `delay`: holds `go` back until a byte counter (`word_size` per valid word after `go`) exceeds
the `trig_offset` register; everything else is delayed 5 cycles to match. -/
def delayBlk (wordSize : ℕ) : Netlist String :=
  mk ([("vin", .inport 1), ("din", .inport 2), ("we", .inport 3), ("go", .inport 4),
    ("stopi", .inport 5), ("init", .inport 6), ("delay", .inport 7),
    ("vout", .outport 1), ("dout", .outport 2), ("we_o", .outport 3), ("del_go", .outport 4),
    ("stop", .outport 5), ("del_init", .outport 6),
    ("Constant", cB true), ("Logical5", .logical .and 2 1), ("Register", regR),
    ("Relational", .relational "a>b" 1),
    ("counter", .counter { w := 32, step := wordSize, rst := true, en := true })] ++
    [("Delay1", 5), ("Delay10", 5), ("Delay16", 5), ("Delay9", 5), ("Delay2", 1), ("Delay3", 1),
     ("Delay4", 1), ("Delay5", 1), ("Delay6", 1), ("Delay7", 1), ("Delay8", 1)].map
      fun (n, l) => (n, .delay l false))
  (ws "Constant/1" ["Register/1"] ++ ws "Delay1/1" ["vout/1"] ++ ws "Delay10/1" ["stop/1"] ++
   ws "Delay16/1" ["we_o/1"] ++ ws "Delay2/1" ["Delay3/1", "Register/2"] ++
   ws "Delay3/1" ["del_init/1"] ++ ws "Delay4/1" ["Delay8/1", "counter/1"] ++
   ws "Delay5/1" ["Delay2/1"] ++ ws "Delay6/1" ["Relational/1"] ++ ws "Delay7/1" ["Relational/2"] ++
   ws "Delay8/1" ["Delay5/1"] ++ ws "Delay9/1" ["dout/1"] ++ ws "Logical5/1" ["counter/2"] ++
   ws "Register/1" ["del_go/1"] ++ ws "Relational/1" ["Register/3"] ++ ws "counter/1" ["Delay6/1"] ++
   ws "delay/1" ["Delay7/1"] ++ ws "din/1" ["Delay9/1"] ++ ws "go/1" ["Logical5/1"] ++
   ws "init/1" ["Delay4/1"] ++ ws "stopi/1" ["Delay10/1"] ++ ws "vin/1" ["Delay1/1"] ++
   ws "we/1" ["Delay16/1", "Logical5/2"])

/-- `stop_gen`: `cont` = circular mode (`ctrl` bit 3, latched at arming) and no `stop` since. -/
def stopGen : Netlist String :=
  mk ([("vin", .inport 1), ("din", .inport 2), ("wei", .inport 3), ("goi", .inport 4),
    ("stop", .inport 5), ("init", .inport 6), ("ctrl", .inport 7),
    ("vout", .outport 1), ("dout", .outport 2), ("weo", .outport 3), ("go", .outport 4),
    ("cont", .outport 5), ("inito", .outport 6),
    ("Constant", cB true), ("Delay5", .delay 1 false), ("Inverter4", .inverter 0),
    ("Logical1", .logical .and 2 0), ("Logical4", .logical .and 2 1), ("Register2", regE),
    ("Register3", regR), ("circ_cap", .sliceL 1 3 true)] ++
    ["Delay", "Delay1", "Delay2", "Delay3", "Delay4"].map (·, .delay 2 false))
  (ws "Constant/1" ["Register3/1"] ++ ws "Delay/1" ["go/1"] ++ ws "Delay1/1" ["weo/1"] ++
   ws "Delay2/1" ["dout/1"] ++ ws "Delay3/1" ["vout/1"] ++ ws "Delay4/1" ["inito/1"] ++
   ws "Delay5/1" ["Register2/1"] ++ ws "Inverter4/1" ["Logical4/1"] ++
   ws "Logical1/1" ["Register3/3"] ++ ws "Logical4/1" ["cont/1"] ++ ws "Register2/1" ["Logical4/2"] ++
   ws "Register3/1" ["Inverter4/1"] ++ ws "circ_cap/1" ["Delay5/1"] ++ ws "ctrl/1" ["circ_cap/1"] ++
   ws "din/1" ["Delay2/1"] ++ ws "goi/1" ["Delay/1", "Logical1/1"] ++
   ws "init/1" ["Delay4/1", "Register2/2", "Register3/2"] ++ ws "stop/1" ["Logical1/2"] ++
   ws "vin/1" ["Delay3/1"] ++ ws "wei/1" ["Delay1/1"])

/-- `add_gen`: the byte address counter (step `increment`) and write enable. Writing stops when
the address passes `2^nsamples` words (`slice3` toggles) unless `cont`. `status` is
`[running (k bits, at the top) | ¬running | byte address]`, `k = 32 - nsamples - log2(increment) - 1`. -/
def addGen (ns cs bs inc : ℕ) : Netlist String :=
  let l := Nat.log2 inc
  let k := 32 - ns - l - 1
  mk ([("vin", .inport 1), ("din", .inport 2), ("we", .inport 3), ("go", .inport 4),
    ("cont", .inport 5), ("init", .inport 6),
    ("vout", .outport 1), ("add", .outport 2), ("dout", .outport 3), ("we_o", .outport 4),
    ("status", .outport 5), ("en_cnt", .outport 6), ("done", .outport 7),
    ("edge_detect", edgeLib "Both"), ("edge_detect1", edgeLib "Both"), ("Concat", .concat 3),
    ("Convert", .xconvert .unsigned k 0 .truncate .wrap 0),
    ("Inverter", .inverter 1), ("Inverter1", .inverter 0),
    ("Logical1", .logical .and 2 1), ("Logical2", .logical .and 2 1),
    ("Logical4", .logical .or 2 0), ("Logical6", .logical .and 3 0),
    ("Register3", regR), ("Register4", regE), ("Register5", regR 1),
    ("Shift", .shift true (k - 1) 1),
    ("add_gen", .counter { w := cs, step := inc, rst := true, en := true }),
    ("slice1", .sliceL (ns + l) 0 false), ("slice2", .sliceL (ns - bs) (l + bs : ℕ) false),
    ("slice3", .sliceL 1 (ns + l : ℕ) true)] ++
    ["Delay", "Delay1", "Delay2", "Delay3", "Delay4", "Delay5", "Delay6", "Delay7"].map
      (·, .delay 1 false))
  (ws "Concat/1" ["status/1"] ++ ws "Convert/1" ["Shift/1"] ++ ws "Delay/1" ["Register5/2"] ++
   ws "Delay1/1" ["Concat/3"] ++ ws "Delay2/1" ["en_cnt/1"] ++
   ws "Delay3/1" ["Logical4/1", "Register5/1"] ++
   ws "Delay4/1" ["Delay/1", "Register3/1", "Register3/3", "add_gen/1"] ++
   ws "Delay5/1" ["Delay7/1"] ++ ws "Delay6/1" ["dout/1"] ++ ws "Delay7/1" ["Register4/1"] ++
   ws "Inverter/1" ["Concat/2"] ++ ws "Inverter1/1" ["Logical4/2"] ++ ws "Logical1/1" ["Logical6/3"] ++
   ws "Logical2/1" ["Register4/2"] ++ ws "Logical4/1" ["Logical6/2"] ++
   ws "Logical6/1" ["Logical2/1", "Register3/2", "add_gen/2", "we_o/1"] ++
   ws "Register3/1" ["Logical2/2"] ++ ws "Register4/1" ["vout/1"] ++
   ws "Register5/1" ["Convert/1", "Inverter/1", "Logical6/1", "edge_detect1/1"] ++
   ws "Shift/1" ["Concat/1"] ++ ws "add_gen/1" ["Delay2/1", "slice1/1", "slice2/1", "slice3/1"] ++
   ws "cont/1" ["Delay3/1"] ++ ws "din/1" ["Delay6/1"] ++
   ws "edge_detect/1" ["Inverter1/1", "Register5/3"] ++ ws "edge_detect1/1" ["done/1"] ++
   ws "go/1" ["Logical1/2"] ++ ws "init/1" ["Delay4/1"] ++ ws "slice1/1" ["Delay1/1"] ++
   ws "slice2/1" ["add/1"] ++ ws "slice3/1" ["edge_detect/1"] ++ ws "vin/1" ["Delay5/1"] ++
   ws "we/1" ["Logical1/1"])

end Snap

open Snap

structure SnapshotP where
  storage : String := "bram"
  nsamples : ℕ := 10
  dataWidth : ℕ := 32
  offset : Bool := true
  circap : Bool := true
  value : Bool := false
  extArm : Bool := false
  extCirc : Bool := false
  useDsp48 : Bool := true

/-- Software-register input streams: `ctrl` is `ext 11`, `trig_offset` is `ext 12`. Taps: the BRAM
write port (address, data, we) on outports 2..4, `status` on 5, `tr_en_cnt` on 6, `val` on 7. -/
def snapCtrlIn : ℕ := 11
def snapOffsetIn : ℕ := 12

def swregFrom (n : ℕ) : Prim :=
  .ext n { w := 32 } "xps_library/Memory/software_register"
    [("io_dir", "From Processor"), ("arith_types", "0")]

def swregTo (n : ℕ) : Prim :=
  .tap n "xps_library/Memory/software_register" [("io_dir", "To Processor"), ("arith_types", "0")] 1 0

def snapshot (p : SnapshotP) : Except String (Netlist String) := do
  if p.storage = "dram" then throw "dram: not modelled"
  let circ := p.circap || p.extCirc
  let dw := p.dataWidth
  let ns := p.nsamples
  let l := Nat.log2 (dw / 8)
  let wordSize := dw
  let mut blocks : List (String × Prim) :=
    [("din", .inport 1), ("ri", .reinterpret .unsigned 0),
     ("cast", .xconvert .unsigned dw 0 .truncate .wrap 0), ("trig", .inport 3), ("we", .inport 2),
     ("basic_ctrl", .lib "casper_library_scopes/snapshot/basic_ctrl"
        [("dram", "off"), ("data_width", toString wordSize)] 6 6
        (Netlist.sem 64 (pure (basicCtrl wordSize false) : Except String _)))]
  let mut wires : List (Wire String) :=
    ws "din/1" ["ri/1"] ++ ws "ri/1" ["cast/1"] ++ ws "cast/1" ["basic_ctrl/2"] ++
    ws "we/1" ["basic_ctrl/3"] ++ ws "trig/1" ["basic_ctrl/4"] ++
    ws "ctrl_combine/1" ["basic_ctrl/5"]
  let mut portCount := 3
  if circ then
    portCount := portCount + 1
    blocks := blocks ++ [("stop", .inport portCount)]
    wires := wires ++ ws "stop/1" ["basic_ctrl/6"]
  else
    blocks := blocks ++ [("never", cB false)]
    wires := wires ++ ws "never/1" ["basic_ctrl/6"]
  if p.extArm then
    portCount := portCount + 1
    blocks := blocks ++ [("arm", .inport portCount)]
  else blocks := blocks ++ [("arm", cB false)]
  wires := wires ++ ws "arm/1" ["arm_or/2"]
  blocks := blocks ++ [("arm_out", .outport 1)]
  wires := wires ++ ws "arm_or/1" ["arm_out/1"]
  if p.extCirc then
    portCount := portCount + 1
    blocks := blocks ++ [("circ", .inport portCount)]
  else blocks := blocks ++ [("circ", cB false)]
  wires := wires ++ ws "circ/1" ["circ_or/2"]
  blocks := blocks ++ [("ctrl", swregFrom snapCtrlIn),
    ("ctrl_split", .lib "casper_library_flow_control/bus_expand" [] 1 4
      (Netlist.sem 64 (busExpand ⟨false, 0, [28, 1, 2, 1], [0], [0, 2, 0, 2]⟩))),
    ("ctrl_combine", .lib "casper_library_flow_control/bus_create" [] 4 1 (Netlist.sem 64 (busCreate 4))),
    ("circ_or", .logical .or 2 0), ("arm_or", .logical .or 2 0)]
  wires := wires ++ ws "ctrl/1" ["ctrl_split/1"] ++ ws "ctrl_split/1" ["ctrl_combine/1"] ++
    ws "ctrl_split/2" ["circ_or/1"] ++ ws "ctrl_split/3" ["ctrl_combine/3"] ++
    ws "ctrl_split/4" ["arm_or/1"] ++ ws "circ_or/1" ["ctrl_combine/2"] ++
    ws "arm_or/1" ["ctrl_combine/4"]
  if p.offset then
    blocks := blocks ++ [("trig_offset", swregFrom snapOffsetIn),
      ("delay", .lib "casper_library_scopes/snapshot/delay"
        [("word_size", toString (dw / 8)), ("use_dsp48", Prim.onOff p.useDsp48)] 7 6
        (Netlist.sem 64 (pure (delayBlk (dw / 8)) : Except String _)))]
    wires := wires ++ (List.range 6).map (fun k => ⟨"basic_ctrl", k + 1, "delay", k + 1⟩) ++
      ws "trig_offset/1" ["delay/7"]
  blocks := blocks ++ [("g_tr_en_cnt", .sink "Terminator" [])]
  if circ then
    blocks := blocks ++ [("stop_gen", .lib "casper_library_scopes/snapshot/stop_gen" [] 7 6
        (Netlist.sem 64 (pure stopGen : Except String _))), ("tr_en_cnt", swregTo 6)]
    let src := if p.offset then "delay" else "basic_ctrl"
    wires := wires ++ (List.range 6).map (fun k => ⟨src, k + 1, "stop_gen", k + 1⟩) ++
      ws "ctrl_combine/1" ["stop_gen/7"]
  let cs := if circ then 32 else ns + l + 1
  -- passed as `'10+2+1'`, stored evaluated
  let csStr := toString cs
  blocks := blocks ++ [("add_gen", .lib "casper_library_scopes/snapshot/add_gen"
      [("nsamples", toString ns), ("counter_size", csStr), ("burst_size", "0"),
       ("increment", toString (dw / 8))] 6 7
      (Netlist.sem 64 (pure (addGen ns cs 0 (dw / 8)) : Except String _)))]
  let src := if circ then "stop_gen" else if p.offset then "delay" else "basic_ctrl"
  wires := wires ++ (List.range 6).map fun k => ⟨src, k + 1, "add_gen", k + 1⟩
  blocks := blocks ++ [("status", swregTo 5), ("gval", .sink "Terminator" [])]
  wires := wires ++ ws "add_gen/5" ["status/1"]
  if p.value then
    -- `vin` takes port `3 + circular_capture + 1` whatever `arm`/`circ` hold; setting a taken port
    -- number inserts the port there and moves the others up
    let pv := 3 + (if circ then 1 else 0) + 1
    blocks := blocks.map fun (nm, pr) => match pr with
      | .inport k => (nm, .inport (if k ≥ pv then k + 1 else k))
      | pr => (nm, pr)
    blocks := blocks ++ [("vin", .inport pv), ("val", swregTo 7)]
    wires := wires ++ ws "vin/1" ["basic_ctrl/1"] ++ ws "add_gen/1" ["val/1"]
  else
    blocks := blocks ++ [("vin_const", cB false)]
    wires := wires ++ ws "vin_const/1" ["basic_ctrl/1"] ++ ws "add_gen/1" ["gval/1"]
  wires := wires ++ (if circ then ws "add_gen/6" ["tr_en_cnt/1"] else ws "add_gen/6" ["g_tr_en_cnt/1"])
  blocks := blocks ++ [("add_del", .delay 1 true), ("dat_del", .delay 1 true), ("we_del", .delay 1 true),
    ("bram", .tap 2 "xps_library/Memory/shared_bram"
      [("data_width", toString dw), ("addr_width", toString ns), ("init_vals", s!"[0:2^{ns}-1]")] 3 1),
    ("gbram", .sink "Terminator" [])]
  wires := wires ++ ws "add_gen/2" ["add_del/1"] ++ ws "add_gen/3" ["dat_del/1"] ++
    ws "add_gen/4" ["we_del/1"] ++ ws "add_del/1" ["bram/1"] ++ ws "dat_del/1" ["bram/2"] ++
    ws "we_del/1" ["bram/3"] ++ ws "bram/1" ["gbram/1"]
  let nl := (mk blocks wires).clean
  -- the debug Gotos, added after `clean_blocks`; one driven by a constant if its source is gone
  let srcs := [("basic_ctrl", 3), ("delay", 3), ("stop_gen", 3), ("add_gen", 4)]
  let mut gb : List (String × Prim) := []
  let mut gw : List (Wire String) := []
  for (k, (s, sp)) in (List.range 4).zip srcs do
    let g := s!"goto_ss_we{k + 1}"
    gb := gb ++ [(g, .sink "Goto" [("TagVisibility", "global")])]
    if nl.blocks.any (·.1 = s) then gw := gw ++ [⟨s, sp, g, 1⟩]
    else
      gb := gb ++ [(g ++ "_const", cB false)]
      gw := gw ++ ws (g ++ "_const/1") [g ++ "/1"]
  return { nl with blocks := nl.blocks ++ gb, wires := nl.wires ++ gw }

end Casper.Blocks
