import CasperLean.Blocks.DelayBramFamilyConfig

namespace Casper.DelayBram

open Casper.HW Casper.Blocks

/-- Physical top-level input numbers, not a count of a child's data inputs. -/
def publicInputs (nl : Netlist DelayBramV) : List ℕ :=
  nl.blocks.filterMap fun b => match b.2 with | .inport k => some k | _ => none

/-- Physical top-level output numbers. -/
def publicOutputs (nl : Netlist DelayBramV) : List ℕ :=
  nl.blocks.filterMap fun b => match b.2 with | .outport k => some k | _ => none

def namedKinds (nl : Netlist DelayBramV) : List (String × String) :=
  nl.blocks.map fun b => (nodeName b.1, b.2.kind)

theorem empty_structure :
    emptyDrawing.blocks = [] ∧ emptyDrawing.wires = [] ∧
    publicInputs emptyDrawing = [] ∧ publicOutputs emptyDrawing = [] := by
  simp [emptyDrawing,publicInputs,publicOutputs]

theorem empty_run (ins : Array (Array (Option TV))) (T : ℕ) :
    emptyDrawing.run ins T = #[] := by
  rw [Netlist.run_eq_schedule]
  simp [Netlist.runCollect,emptyDrawing]

theorem checked_zero_run (p : Config) (h : p.delayLen = 0)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (checked p) ins T = #[] := by
  rw [checked_zero p h]
  exact empty_run ins T

theorem direct_structure (D : ℕ) (dsp : Bool) :
    publicInputs (directDrawing D dsp) = [1,2] ∧
    publicOutputs (directDrawing D dsp) = [1] ∧
    (directDrawing D dsp).driver .dout 1 = some (.ram,1) ∧
    (directDrawing D dsp).prim (.d 0) = none := by
  simp [publicInputs,publicOutputs,directDrawing,Netlist.driver,Netlist.prim,
    delayBramEnabledCounter,delayBramEnabledRam]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem direct_run (D : ℕ) (dsp : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (directDrawing D dsp).run ins T = #[delayBramEnabledRamStream D 1 ins T] := by
  have hf : ∀ (i : ℕ) (_h : i < 5), [false,false,false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf,Netlist.run,directDrawing,Netlist.driver,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,Prim.evalComb,
    List.range_succ,List.findIdx?_cons,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    delayBramEnabledCounter,delayBramEnabledRam,delayBramEnabledRamStream,
    delayBramEnabledCounterStream,delayBramEnabledInputStream]

theorem width_iff (D b : ℕ) :
    delayBramBitwidth D ≤ b ↔ 2 ≤ b ∧ D ≤ 2^b := by
  constructor
  · intro h
    exact ⟨le_trans (le_max_left _ _) h,
      le_trans (delayBramBitwidth_fits D) (Nat.pow_le_pow_right (by decide) h)⟩
  · rintro ⟨hb,hd⟩
    unfold delayBramBitwidth
    have : 0 < 2^b := by positivity
    rw [Nat.log2_eq_log_two]
    exact max_le hb (Nat.log_lt_of_lt_pow' (by omega) (by omega))

theorem width_exact (D : ℕ) :
    delayBramBitwidth D = max 2 (Nat.clog 2 D) := by
  apply eq_of_forall_ge_iff
  intro b
  rw [width_iff,max_le_iff,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

theorem width_boundary (n : ℕ) (hn : 2 ≤ n) :
    delayBramBitwidth (2^n) = n ∧ delayBramBitwidth (2^n+1) = n+1 := by
  constructor
  · rw [width_exact,Nat.clog_pow _ _ (by decide),max_eq_right hn]
  · simp [delayBramBitwidth,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2),
      max_eq_right (show 2 ≤ n+1 by omega)]

theorem sync_names (D L : ℕ) (dsp : Bool) (v : DelayBramV) :
    (delayBramSyncDrawing D L dsp).name v = nodeName v := by
  cases v <;> rfl

theorem enabled_names (D L : ℕ) (dsp : Bool) (v : DelayBramV) :
    (delayBramEnabledDrawing D L dsp).name v = nodeName v := by
  cases v <;> rfl

/-- Exact five-node synchronous circuit and its sole public data interface. -/
theorem sync_structure (D L : ℕ) (dsp : Bool) :
    namedKinds (delayBramSyncDrawing D L dsp) =
      [("din","Inport"),("constant","xbsIndex_r4/Constant"),
       ("counter","xbsIndex_r4/Counter"),("ram","xbsIndex_r4/Single Port RAM"),
       ("dout","Outport")] ∧
    publicInputs (delayBramSyncDrawing D L dsp) = [1] ∧
    publicOutputs (delayBramSyncDrawing D L dsp) = [1] ∧
    (delayBramSyncDrawing D L dsp).blocks.length = 5 := by
  simp [namedKinds,publicInputs,publicOutputs,delayBramSyncDrawing,nodeName,Prim.kind]

theorem sync_drivers (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).driver .ram 1 = some (.counter,1) ∧
    (delayBramSyncDrawing D L dsp).driver .ram 2 = some (.din,1) ∧
    (delayBramSyncDrawing D L dsp).driver .ram 3 = some (.const,1) ∧
    (delayBramSyncDrawing D L dsp).driver .dout 1 = some (.ram,1) := by
  simp [Netlist.driver,delayBramSyncDrawing]

/-- Counter and RAM primitive semantics are definitions, not child-correctness
assumptions. Their parameter dictionaries are preserved in the drawing. -/
theorem sync_children (D L : ℕ) (dsp : Bool) :
    (delayBramSyncDrawing D L dsp).prim .counter =
      some (.lib "xbsIndex_r4/Counter" (delayBramSyncCounterParams D L dsp) 0 1
        (countLimitedSem (delayBramBitwidth D) (D-L-1) false)) ∧
    (delayBramSyncDrawing D L dsp).prim .ram =
      some (.lib "xbsIndex_r4/Single Port RAM" (delayBramSyncRamParams D L) 3 1
        (spramSem (2^delayBramBitwidth D) L false)) := by
  simp [Netlist.prim,delayBramSyncDrawing]

/-- Exact source labels and family-sized unit-register chain. -/
theorem enabled_structure (D L : ℕ) (dsp : Bool) (hL : 2 ≤ L) :
    namedKinds (delayBramEnabledDrawing D L dsp) =
      [("din","Inport"),("en","Inport"),("counter","xbsIndex_r4/Counter"),
       ("ram","xbsIndex_r4/Single Port RAM")] ++
      (List.range (L-1)).map (fun k => (s!"d{k+1}","xbsIndex_r4/Delay")) ++
      [("dout","Outport")] ∧
    publicInputs (delayBramEnabledDrawing D L dsp) = [1,2] ∧
    publicOutputs (delayBramEnabledDrawing D L dsp) = [1] ∧
    (delayBramEnabledDrawing D L dsp).blocks.length = L+4 := by
  refine ⟨?_,?_,?_,delayBramEnabledDrawing_length D L dsp hL⟩
  · simp [namedKinds,delayBramEnabledDrawing,nodeName,Prim.kind,
      delayBramEnabledCounter,delayBramEnabledRam,delayBramEnabledRegister,
      List.map_map,Function.comp_def]
  · simp [publicInputs,delayBramEnabledDrawing,delayBramEnabledCounter,
      delayBramEnabledRam,delayBramEnabledRegister,List.filterMap_map]
  · simp [publicOutputs,delayBramEnabledDrawing,delayBramEnabledCounter,
      delayBramEnabledRam,delayBramEnabledRegister,List.filterMap_map]

theorem enabled_drivers (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).driver .counter 1 = some (.en,1) ∧
    (delayBramEnabledDrawing D L dsp).driver .ram 1 = some (.counter,1) ∧
    (delayBramEnabledDrawing D L dsp).driver .ram 2 = some (.din,1) ∧
    (delayBramEnabledDrawing D L dsp).driver .ram 3 = some (.en,1) ∧
    (delayBramEnabledDrawing D L dsp).driver .ram 4 = some (.en,1) :=
  ⟨delayBramEnabled_driver_counter D L dsp,delayBramEnabled_driver_ram_addr D L dsp,
   delayBramEnabled_driver_ram_data D L dsp,delayBramEnabled_driver_ram_write D L dsp,
   delayBramEnabled_driver_ram_enable D L dsp⟩

/-- Every unit delay receives the same enable and the preceding stage's data;
the output is driven by the final unit delay, for every legal chain length. -/
theorem enabled_chain (D L : ℕ) (dsp : Bool) :
    (∀ k < L-1,
      (delayBramEnabledDrawing D L dsp).driver (.d (k+1)) 2 = some (.en,1) ∧
      (delayBramEnabledDrawing D L dsp).driver (.d (k+1)) 1 =
        some (if k = 0 then .ram else .d k,1)) ∧
    (delayBramEnabledDrawing D L dsp).driver .dout 1 = some (.d (L-1),1) := by
  constructor
  · intro k hk
    exact ⟨delayBramEnabled_driver_register_enable D L k dsp hk,
      delayBramEnabled_driver_register_data D L k dsp hk⟩
  · exact delayBramEnabled_driver_out D L dsp

theorem enabled_register (D L k : ℕ) (dsp : Bool) (hk : k < L-1) :
    (delayBramEnabledDrawing D L dsp).blocks[k+4]? =
      some (.d (k+1), .lib "xbsIndex_r4/Delay"
        [("latency","1"),("en","on"),("reg_retiming","on")] 2 1 delayEnSem) := by
  have hL : 2 ≤ L := by omega
  have hreg : k+4 < L+3 := by omega
  have hb := delayBramEnabledDrawing_block D L dsp hL (k+4) (by omega)
  simpa [delayBramEnabledNode,delayBramEnabledPrim,delayBramEnabledRegister,
    show k+4 ≠ 0 by omega,show k+4 ≠ 1 by omega,show k+4 ≠ 2 by omega,
    show k+4 ≠ 3 by omega,hreg,show k+4-3 = k+1 by omega] using hb

theorem enabled_children (D L : ℕ) (dsp : Bool) :
    (delayBramEnabledDrawing D L dsp).prim .counter =
      some (.lib "xbsIndex_r4/Counter" (delayBramEnabledCounterParams D L dsp) 1 1
        (countLimitedSem (delayBramBitwidth D) (D-L-1) true)) ∧
    (delayBramEnabledDrawing D L dsp).prim .ram =
      some (.lib "xbsIndex_r4/Single Port RAM" (delayBramEnabledRamParams D) 4 1
        (spramSem (2^delayBramBitwidth D) 1 true)) := by
  simp [Netlist.prim,delayBramEnabledDrawing,delayBramEnabledCounter,delayBramEnabledRam]

/-- Address capacity and the minimum two-word ring follow from the source
guard; physical RAM capacity is separate from the counter modulus. -/
theorem address_capacity (D L : ℕ) (hD : L+1 < D) :
    2 ≤ delayBramBitwidth D ∧ D ≤ 2^delayBramBitwidth D ∧
    2 ≤ D-L ∧ D-L-1 < 2^delayBramBitwidth D := by
  refine ⟨le_max_left _ _,delayBramBitwidth_fits D,?_,delayBramSync_limit_fits D L hD⟩
  omega

/-- DSP48 and Fabric select identical executable stream semantics even for
optional or malformed input arrays; only the drawn counter annotations differ. -/
theorem sync_dsp_invariant (D L : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayBramSyncDrawing D L true).run ins T =
      (delayBramSyncDrawing D L false).run ins T := by
  rw [delayBramSyncDrawing_run,delayBramSyncDrawing_run]

theorem enabled_dsp_invariant (D L : ℕ) (hL : 2 ≤ L)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (delayBramEnabledDrawing D L true).run ins T =
      (delayBramEnabledDrawing D L false).run ins T := by
  rw [delayBramEnabledDrawing_run D L true hL,delayBramEnabledDrawing_run D L false hL]


/-- Ordered place requests for stock primitives. Positions have their own
field so numeric rectangles never pass through a string conversion. -/
structure Child where
  id : DelayBramV
  source : String
  params : List (String × String)
  position : List ℕ

def din : Child := ⟨.din,"built-in/inport",[("Port","1")],[40,113,70,127]⟩
def enablePort : Child := ⟨.en,"built-in/inport",[("Port","2")],[40,73,70,87]⟩
def one : Child := ⟨.const,"xbsIndex_r4/Constant",
  [("gui_display_data_type","Boolean"),("arith_type","Boolean"),("n_bits","1"),
   ("bin_pt","0"),("const","1"),("explicit_period","on"),("period","1")],[95,148,130,172]⟩

def counter (D L : ℕ) (dsp a resetless : Bool) : Child :=
  ⟨.counter,"xbsIndex_r4/Counter",
    [("cnt_type","Count Limited"),("operation","Up"),
     ("cnt_to",if resetless then toString (D-L-1) else "double(DelayLen) - double(bram_latency) - 1"),
     ("start_count","0"),("cnt_by_val","1"),("en",Prim.onOff a),
     ("use_behavioral_HDL",Prim.onOff (!dsp)),("n_bits",toString (delayBramBitwidth D)),
     ("bin_pt","0"),("use_rpm",Prim.onOff dsp),
     ("implementation",if dsp then "DSP48" else "Fabric")] ++
    (if resetless then [] else [("rst","off"),("load_pin","off")]),[95,64,130,96]⟩

def ram (D : ℕ) (a : Bool) : Child :=
  ⟨.ram,"xbsIndex_r4/Single Port RAM",
    [("depth",s!"2^{delayBramBitwidth D}"),("initVector","0"),
     ("distributed_mem","Block RAM"),("write_mode","Read Before Write"),("en",Prim.onOff a),
     ("optimize","Area"),("latency",if a then "1" else "double(bram_latency)")],[150,62,215,178]⟩

def stage (k : ℕ) : Child :=
  let x := 255 + 50*k
  ⟨.d (k+1),"xbsIndex_r4/Delay",[("latency","1"),("en","on"),("reg_retiming","on")],
    [x,113,x+30,137]⟩

def dout (n : ℕ) (a : Bool) : Child :=
  let x := if a then 255 + 50*n else 240
  ⟨.dout,"built-in/outport",[("Port","1")],[x,113,x+30,127]⟩

def stages : ℕ → List Child
  | 0 => []
  | k+1 => stages k ++ [stage k]

def generatedNodes (D L : ℕ) (dsp a : Bool) : List Child :=
  [din,if a then enablePort else one,counter D L dsp a false,ram D a] ++
    (if a then stages (L-1) else []) ++ [dout (L-1) a]

def producer (k : ℕ) : DelayBramV := if k = 0 then .ram else .d k

/-- Group by input port for the existing runner's driver table. -/
def stageWires (control : Bool) : ℕ → List (Wire DelayBramV)
  | 0 => []
  | n+1 => stageWires control n ++
      [if control then ⟨.en,1,.d (n+1),2⟩ else ⟨producer n,1,.d (n+1),1⟩]

def generatedWires (L : ℕ) (a : Bool) : List (Wire DelayBramV) :=
  [⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩] ++
  if a then [⟨.en,1,.counter,1⟩,⟨.en,1,.ram,3⟩,⟨.en,1,.ram,4⟩] ++
    stageWires true (L-1) ++ stageWires false (L-1) ++ [⟨producer (L-1),1,.dout,1⟩]
  else [⟨.const,1,.ram,3⟩,⟨.ram,1,.dout,1⟩]

def tapWire : Netlist DelayBramV :=
  Netlist.mk [(.din,.inport 1),(.dout,.outport 1)] [⟨.din,1,.dout,1⟩] nodeName

theorem port_parameters (k : ℕ) (a : Bool) :
    din = ⟨.din,"built-in/inport",[("Port","1")],[40,113,70,127]⟩ ∧
    enablePort = ⟨.en,"built-in/inport",[("Port","2")],[40,73,70,87]⟩ ∧
    dout k a = ⟨.dout,"built-in/outport",[("Port","1")],
      [if a then 255+50*k else 240,113,(if a then 255+50*k else 240)+30,127]⟩ ∧
    tapWire = Netlist.mk [(.din,.inport 1),(.dout,.outport 1)] [⟨.din,1,.dout,1⟩] nodeName :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem constant_parameters :
    one = ⟨.const,"xbsIndex_r4/Constant",
      [("gui_display_data_type","Boolean"),("arith_type","Boolean"),("n_bits","1"),
       ("bin_pt","0"),("const","1"),("explicit_period","on"),("period","1")],[95,148,130,172]⟩ := rfl

theorem counter_parameters (D L : ℕ) (dsp a custom : Bool) :
    counter D L dsp a custom = ⟨.counter,"xbsIndex_r4/Counter",
      [("cnt_type","Count Limited"),("operation","Up"),
       ("cnt_to",if custom then toString (D-L-1) else "double(DelayLen) - double(bram_latency) - 1"),
       ("start_count","0"),("cnt_by_val","1"),("en",if a then "on" else "off"),
       ("use_behavioral_HDL",if dsp then "off" else "on"),
       ("n_bits",toString (delayBramBitwidth D)),("bin_pt","0"),
       ("use_rpm",if dsp then "on" else "off"),("implementation",if dsp then "DSP48" else "Fabric")] ++
      (if custom then [] else [("rst","off"),("load_pin","off")]),[95,64,130,96]⟩ := by
  cases dsp <;> rfl

theorem ram_parameters (D : ℕ) (a : Bool) :
    ram D a = ⟨.ram,"xbsIndex_r4/Single Port RAM",
      [("depth","2^" ++ toString (delayBramBitwidth D)),("initVector","0"),
       ("distributed_mem","Block RAM"),("write_mode","Read Before Write"),
       ("en",if a then "on" else "off"),("optimize","Area"),
       ("latency",if a then "1" else "double(bram_latency)")],[150,62,215,178]⟩ := rfl

theorem stage_parameters (k : ℕ) :
    stage k = ⟨.d (k+1),"xbsIndex_r4/Delay",[("latency","1"),("en","on"),("reg_retiming","on")],
      [255+50*k,113,255+50*k+30,137]⟩ := rfl

theorem stage_equations (n : ℕ) :
    stages 0 = [] ∧ stages (n+1) = stages n ++ [stage n] ∧
    producer 0 = .ram ∧ producer (n+1) = .d (n+1) ∧
    stageWires true 0 = [] ∧ stageWires false 0 = [] ∧
    stageWires true (n+1) = stageWires true n ++ [⟨.en,1,.d (n+1),2⟩] ∧
    stageWires false (n+1) = stageWires false n ++
      [⟨if n = 0 then .ram else .d n,1,.d (n+1),1⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stage_inventory (n : ℕ) :
    stages n = (List.range n).map stage ∧
    stageWires true n = (List.range n).map (fun k => ⟨.en,1,.d (k+1),2⟩) ∧
    stageWires false n = (List.range n).map (fun k =>
      if k = 0 then ⟨.ram,1,.d 1,1⟩ else ⟨.d k,1,.d (k+1),1⟩) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp [stages,stageWires,List.range_succ,ih.1,ih.2.1,ih.2.2,producer]
    split <;> simp_all

theorem generated_inventory (D L : ℕ) (dsp a : Bool) :
    generatedNodes D L dsp a =
      [din,if a then enablePort else one,counter D L dsp a false,ram D a] ++
      (if a then (List.range (L-1)).map stage else []) ++ [dout (L-1) a] ∧
    generatedWires L a =
      if a then [⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩,⟨.en,1,.counter,1⟩,
        ⟨.en,1,.ram,3⟩,⟨.en,1,.ram,4⟩] ++ stageWires true (L-1) ++
          stageWires false (L-1) ++ [⟨if L-1 = 0 then .ram else .d (L-1),1,.dout,1⟩]
      else [⟨.counter,1,.ram,1⟩,⟨.din,1,.ram,2⟩,⟨.const,1,.ram,3⟩,⟨.ram,1,.dout,1⟩] := by
  rw [generatedNodes,(stage_inventory _).1]
  cases a <;> exact ⟨rfl,rfl⟩

/-- Select the implementation settings without comparing the stock mask's
symbolic terminal expression with the runner's resolved numeric terminal. -/
def counterImplementation (params : List (String × String)) : List (String × String) :=
  params.filter fun kv => ["use_behavioral_HDL","use_rpm","implementation"].contains kv.1

/-- Compare the actual counter with the counter found in the placement list.
The explicit result also rules out agreement through two missing counters. -/
theorem latency_one_counter_agreement (D : ℕ) (dsp : Bool) :
    let executable := ((drawing D 1 dsp true).prim .counter).map
      (fun p => counterImplementation p.params)
    let placed := ((generatedNodes D 1 dsp true).find? (fun c => c.id = .counter)).map
      (fun c => counterImplementation c.params)
    executable = placed ∧ executable = some
      [("use_behavioral_HDL",if dsp then "off" else "on"),
       ("use_rpm",if dsp then "on" else "off"),
       ("implementation",if dsp then "DSP48" else "Fabric")] := by
  cases dsp <;> exact ⟨rfl,rfl⟩

/-- Exact graph bridge to the executable drawing, including every edge and
every vertex, in the runner's canonical order. -/
theorem drawing_inventory (D L : ℕ) (dsp a : Bool) (h : 1 ≤ L) :
    (drawing D L dsp a).blocks.map Prod.fst = (generatedNodes D L dsp a).map Child.id ∧
    (drawing D L dsp a).wires = generatedWires L a := by
  cases a with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    by_cases he : L = 1
    · subst L; exact ⟨rfl,rfl⟩
    · have hi := stage_inventory (L-1)
      simp [drawing,he,delayBramEnabledDrawing,generatedNodes,generatedWires,
        hi.1,hi.2.1,hi.2.2,List.map_map,Function.comp_def,din,enablePort,counter,ram,stage,dout,
        show producer (L-1) = .d (L-1) by simp [producer,show L-1 ≠ 0 by omega]]

theorem checked_inventory (p : Config) (hp : HasOutput p) :
    ∃ g, checked p = .ok g ∧ g.blocks.map Prod.fst =
      (generatedNodes p.delayLen.toNat p.bramLatency.toNat p.useDsp48 p.async).map Child.id ∧
      g.wires = generatedWires p.bramLatency.toNat p.async :=
  ⟨_,checked_active p hp,drawing_inventory _ _ _ _ (by unfold HasOutput at hp; omega)⟩

end Casper.DelayBram
