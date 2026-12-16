/- Exact node primitives and source-order tables for butterfly_direct. -/
import CasperLean.Blocks.ButterflyGraph
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original child primitives, including every source mask and actual child semantics. -/
def butterflyRunPrims (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) : BF → Prim :=
  let n := p.nInputs
  let iw : ℤ := p.inputBitWidth
  let muxL : ℕ := if p.bitgrowth ∨ p.hardcodeShifts then 0 else 1
  let addL := if p.dsp48Adders then 2 else p.addLatency
  let tt := p.twiddleType
  let (bw, bd) : ℤ × ℤ :=
    if tt = "twiddle_general" then (iw + 3, p.binPtIn + 1) else (iw + 2, p.binPtIn + 1)
  let abw := bw - 2
  let abp := bd - 1
  let nAddOut := abw + 1
  let bpAddOut := abp
  let (cib, cip) : ℤ × ℤ :=
    if ¬ p.bitgrowth then
      if p.hardcodeShifts then
        if p.downshift then (nAddOut, bpAddOut + 1) else (nAddOut, bpAddOut)
      else (nAddOut + 1, bpAddOut + 1)
    else (nAddOut, bpAddOut)
  let oo (b : Bool) := Prim.onOff b
  let rep (x : ℤ) (k : ℕ) : List ℤ := List.replicate k x
  -- twiddle parameters, as the script assembles them
  let common := [("n_inputs", toString n), ("async", oo p.async)]
  let lats := [("add_latency", toString addL), ("mult_latency", toString p.multLatency),
    ("bram_latency", toString p.bramLatency), ("conv_latency", toString p.convLatency)]
  let flt := [("floating_point", "off"), ("float_type", "single"), ("exp_width", "8"),
    ("frac_width", "24")]
  let tparams := common ++ (if tt = "twiddle_pass_through" then [] else lats) ++
    (if tt = "twiddle_coeff_1" then
      [("input_bit_width", toString iw), ("bin_pt_in", toString p.binPtIn)] ++ flt
    else if tt = "twiddle_stage_2" then
      [("FFTSize", toString p.FFTSize), ("input_bit_width", toString iw),
       ("bin_pt_in", toString p.binPtIn)] ++ flt
    else if tt = "twiddle_general" then
      [("FFTSize", toString p.FFTSize), ("Coeffs", mat2str p.coeffs),
       ("StepPeriod", toString p.stepPeriod), ("coeff_bit_width", toString p.coeffBitWidth),
       ("input_bit_width", toString iw), ("bin_pt_in", toString p.binPtIn),
       ("coeffs_bit_limit", toString p.coeffsBitLimit), ("coeff_sharing", oo p.coeffSharing),
       ("coeff_decimation", oo p.coeffDecimation), ("coeff_generation", oo p.coeffGeneration),
       ("cal_bits", toString p.calBits), ("n_bits_rotation", toString p.nBitsRotation)] ++ flt ++
      [("add_pipe_latency", toString p.addPipeLatency),
       ("mult_pipe_latency", toString p.multPipeLatency), ("max_fanout", toString p.maxFanout),
       ("use_hdl", oo p.useHdl), ("use_embedded", oo p.useEmbedded),
       ("quantization", p.quantization), ("overflow", p.overflow)]
    else [])
  let addsub (sub : Bool) : Prim :=
    .lib "casper_library_bus/bus_addsub"
      [("opmode", if sub then "1" else "0"), ("csp_latency", toString addL),
       ("n_bits_a", mat2str (rep iw n)), ("bin_pt_a", toString p.binPtIn), ("type_a", "1"),
       ("misc", "off"), ("n_bits_b", mat2str (rep abw n)), ("bin_pt_b", toString abp),
       ("type_b", "1"), ("n_bits_out", toString (abw + 1)), ("bin_pt_out", toString abp),
       ("type_out", "1"), ("quantization", "0"), ("overflow", "0")] 2 1
      (Netlist.sem 64 (busAddsub ⟨[if sub then 1 else 0], rep iw n, [p.binPtIn], [1],
        rep abw n, [abp], [1], [abw + 1], [abp], [1], [0], [0], addL, false, true, false, false,
        false⟩))
  let nOut : ℤ := if p.bitgrowth then iw + 1 else iw
  let conv (nbi bpi : ℤ) (nbo bpo q o : ℤ) (of : Bool) (lat : ℕ) (latStr : String) : Prim :=
    .lib "casper_library_bus/bus_convert"
      [("n_bits_in", mat2str (rep nbi (2 * n))), ("bin_pt_in", mat2str (rep bpi (2 * n))),
       ("cmplx", "on"), ("n_bits_out", toString nbo), ("bin_pt_out", toString bpo),
       ("quantization", toString q), ("overflow", toString o), ("misc", "off"),
       ("of", oo of), ("csp_latency", latStr)] (1) (if of then 2 else 1)
      (Netlist.sem 64 (busConvert ⟨rep nbi (2 * n), rep bpi (2 * n), [1], true, [nbo], [bpo], [1],
        [o], [q], lat, false, of⟩))
  let fanL : ℕ := max 1 (clog2 ((4 * n + p.maxFanout - 1) / p.maxFanout))
  let scaleP : Prim := .lib "casper_library_bus/bus_scale"
    [("n_bits_in", mat2str (rep (abw + 1) (2 * n))), ("bin_pt_in", toString abp),
     ("cmplx", "on"), ("scale_factor", "-1"), ("misc", "off")] 1 1
    (Netlist.sem 64 (busScale ⟨rep (abw + 1) (2 * n), [abp], [1], [-1], true, false⟩))
  let ew := (n : ℤ) * nOut * 2
  let order := (List.range n).flatMap fun k => [(k : ℤ), (n + k : ℤ)]
  fun key => match key with
  | .a => .inport 1 | .b => .inport 2 | .syncIn => .inport 3 | .shift => .inport 4
  | .apbw => .outport 1 | .ambw => .outport 2 | .of => .outport 3 | .syncOut => .outport 4
  | .twiddle => .lib s!"casper_library_ffts_twiddle/{tt}" tparams 3 3 twSem
  | .busAdd => addsub false | .busSub => addsub true | .concat => .concat 2
  | .busConvert => conv cib cip nOut p.binPtIn quant ofl true p.convLatency (toString p.convLatency)
  | .shiftReplicate => .lib "casper_library_bus/bus_replicate"
      [("replication", toString (4 * n)), ("csp_latency", toString fanL), ("misc", "off")] 1 1
      (Netlist.sem 64 (busReplicate ⟨4 * n, fanL, false, false⟩))
  | .busNorm0 => conv (abw + 1) abp (abw + 2) (abp + 1) 0 0 false 0 "0"
  | .busScale => scaleP
  | .busNorm1 => conv (abw + 1) (abp + 1) (abw + 2) (abp + 1) 0 0 false 0 "0"
  | .mux => .lib "casper_library_bus/bus_mux"
      [("n_inputs", "2"), ("n_bits", mat2str (rep cib (4 * n))), ("cmplx", "off"),
       ("misc", "off"), ("mux_latency", toString muxL)] 3 1
      (Netlist.sem 64 (busMux ⟨2, rep cib (4 * n), false, false, muxL⟩))
  | .terminator => .lib "Terminator" [] 1 0 (fun _ _ => #[])
  | .busExpand => .lib "casper_library_flow_control/bus_expand"
      [("mode", "divisions of equal size"), ("outputNum", "2"), ("outputWidth", mat2str [ew, ew]),
       ("outputBinaryPt", "[0,0]"), ("outputArithmeticType", "[0,0]")] 1 2
      (Netlist.sem 64 (busExpand ⟨true, 2, [ew, ew], [0, 0], [0, 0]⟩))
  | .munge => .lib "casper_library_flow_control/munge"
      [("divisions", toString (2 * n)), ("div_size", mat2str (rep 2 (2 * n))),
       ("order", mat2str order)] 1 1
      (Netlist.sem 64 (munge ⟨2 * n, rep 2 (2 * n), order, .unsigned, 0⟩))
  | .constant => .constant {w:=4} 0 "0"
  | .busRelational => .lib "casper_library_bus/bus_relational"
      [("n_bits_a", "4"), ("bin_pt_a", "0"), ("type_a", "0"), ("n_bits_b", mat2str (rep 4 n)),
       ("bin_pt_b", "0"), ("type_b", "0"), ("mode", "a!=b"), ("misc", "off"), ("en", "off"),
       ("csp_latency", "1")] 2 1
      (Netlist.sem 64 (busRelational ⟨[4], [0], [0], rep 4 n, [0], [0], "a!=b", 1, false, false⟩))
  | .delay0 => .delay (addL + muxL + p.convLatency) true

/-- Original node order, including the early physical outports and converter. -/
def butterflyRunNodes (p : ButterflyP) : List BF :=
  [.a,.b,.syncIn,.shift,.apbw,.ambw,.of,.syncOut,.twiddle,.busAdd,.busSub,.concat,.busConvert] ++
    (if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then [.shiftReplicate,.busNorm0,.busScale,.busNorm1,.mux]
     else [.terminator] ++ if ¬p.bitgrowth ∧ p.downshift then [.busScale] else []) ++
    [.busExpand,.munge,.constant,.busRelational,.delay0]

/-- The source wires; output port numbers are preserved for all multi-output children. -/
def butterflyRunWires (p : ButterflyP) : List (Wire BF) :=
  [⟨.a,1,.twiddle,1⟩,⟨.b,1,.twiddle,2⟩,⟨.syncIn,1,.twiddle,3⟩,
   ⟨.twiddle,1,.busAdd,1⟩,⟨.twiddle,2,.busAdd,2⟩,⟨.twiddle,1,.busSub,1⟩,⟨.twiddle,2,.busSub,2⟩,
   ⟨.busAdd,1,.concat,1⟩,⟨.busSub,1,.concat,2⟩] ++
    (if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then
      [⟨.shift,1,.shiftReplicate,1⟩,⟨.concat,1,.busNorm0,1⟩,⟨.concat,1,.busScale,1⟩,
       ⟨.busScale,1,.busNorm1,1⟩,⟨.shiftReplicate,1,.mux,1⟩,⟨.busNorm0,1,.mux,2⟩,
       ⟨.busNorm1,1,.mux,3⟩,⟨.mux,1,.busConvert,1⟩]
     else [⟨.shift,1,.terminator,1⟩] ++ if ¬p.bitgrowth ∧ p.downshift then
       [⟨.concat,1,.busScale,1⟩,⟨.busScale,1,.busConvert,1⟩] else [⟨.concat,1,.busConvert,1⟩]) ++
    [⟨.busConvert,1,.busExpand,1⟩,⟨.busExpand,1,.apbw,1⟩,⟨.busExpand,2,.ambw,1⟩,
     ⟨.busConvert,2,.munge,1⟩,⟨.constant,1,.busRelational,1⟩,⟨.munge,1,.busRelational,2⟩,
     ⟨.busRelational,1,.of,1⟩,⟨.twiddle,3,.delay0,1⟩,⟨.delay0,1,.syncOut,1⟩]

set_option maxHeartbeats 1000000 in
theorem butterflyRaw_blocks (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    (butterflyRaw p quant ofl twSem).blocks =
      (butterflyRunNodes p).map (fun key => (key,butterflyRunPrims p quant ofl twSem key)) := by
  cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift <;>
    simp [butterflyRaw,butterflyRunNodes,butterflyRunPrims,hb,hh,hd]

set_option maxHeartbeats 1000000 in
theorem butterflyRaw_wires (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    (butterflyRaw p quant ofl twSem).wires = butterflyRunWires p := by
  cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift <;>
    simp [butterflyRaw,butterflyRunWires,hb,hh,hd]

def butterflyRunArity : BF → ℕ
  | .a | .b | .syncIn | .shift | .constant => 0
  | .twiddle | .mux => 3
  | .busAdd | .busSub | .concat | .busRelational => 2
  | _ => 1

@[simp] theorem butterflyRunPrims_arity (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) (key : BF) :
    (butterflyRunPrims p quant ofl twSem key).arity = butterflyRunArity key := by
  cases key <;> rfl

def butterflyRunDeps (p : ButterflyP) : BF → List (BF × ℕ)
  | .twiddle => [(.a,1),(.b,1),(.syncIn,1)]
  | .busAdd | .busSub => [(.twiddle,1),(.twiddle,2)]
  | .concat => [(.busAdd,1),(.busSub,1)]
  | .busConvert => if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then [(.mux,1)]
      else if ¬p.bitgrowth ∧ p.downshift then [(.busScale,1)] else [(.concat,1)]
  | .shiftReplicate | .terminator => [(.shift,1)]
  | .busNorm0 | .busScale => [(.concat,1)]
  | .busNorm1 => [(.busScale,1)]
  | .mux => [(.shiftReplicate,1),(.busNorm0,1),(.busNorm1,1)]
  | .busExpand => [(.busConvert,1)] | .munge => [(.busConvert,2)]
  | .busRelational => [(.constant,1),(.munge,1)] | .delay0 => [(.twiddle,3)]
  | .apbw => [(.busExpand,1)] | .ambw => [(.busExpand,2)]
  | .of => [(.busRelational,1)] | .syncOut => [(.delay0,1)]
  | _ => []

@[simp] theorem butterflyRunDeps_length (p : ButterflyP) (key : BF) :
    (butterflyRunDeps p key).length = butterflyRunArity key := by
  cases key <;> simp [butterflyRunDeps,butterflyRunArity]
  split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem butterflyRaw_driver (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (key : BF) (hk : key ∈ butterflyRunNodes p) (j : ℕ) (hj : j<butterflyRunArity key) :
    (butterflyRaw p quant ofl twSem).driver key (j+1) = (butterflyRunDeps p key)[j]? := by
  cases key <;> simp only [butterflyRunArity] at hj
  all_goals try omega
  all_goals interval_cases j
  all_goals cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
  all_goals simp [butterflyRunNodes,hb,hh,hd] at hk
  all_goals simp [Netlist.driver,butterflyRaw_wires,butterflyRunWires,butterflyRunDeps,hb,hh,hd]

set_option maxHeartbeats 1000000 in
theorem butterflyRaw_clean (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV))) :
    (butterflyRaw p quant ofl twSem).clean = butterflyRaw p quant ofl twSem := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    rw [butterflyRaw_blocks] at hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [butterflyRunPrims_arity] at hj
    rw [butterflyRaw_driver p quant ofl twSem key hk j hj]
    simp [hj]
  · intro key prim hp
    rw [butterflyRaw_blocks] at hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [butterflyRaw_wires]
    cases key <;> cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
    all_goals simp [butterflyRunNodes,hb,hh,hd] at hk
    all_goals simp [butterflyRunWires,hb,hh,hd]

def butterflyRunTail (p : ButterflyP) : ℕ :=
  if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then 18 else if ¬p.bitgrowth ∧ p.downshift then 15 else 14

def butterflyRunIndex (p : ButterflyP) : BF → ℕ
  | .a => 0 | .b => 1 | .syncIn => 2 | .shift => 3
  | .apbw => 4 | .ambw => 5 | .of => 6 | .syncOut => 7
  | .twiddle => 8 | .busAdd => 9 | .busSub => 10 | .concat => 11 | .busConvert => 12
  | .shiftReplicate | .terminator => 13 | .busNorm0 => 14
  | .busScale => if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then 15 else 14
  | .busNorm1 => 16 | .mux => 17
  | .busExpand => butterflyRunTail p | .munge => butterflyRunTail p+1
  | .constant => butterflyRunTail p+2 | .busRelational => butterflyRunTail p+3
  | .delay0 => butterflyRunTail p+4

@[simp] theorem butterflyRunNodes_length (p : ButterflyP) :
    (butterflyRunNodes p).length = butterflyRunTail p+5 := by
  cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift <;>
    simp [butterflyRunNodes,butterflyRunTail,hb,hh,hd]

theorem butterflyRunIndex_get (p : ButterflyP) :
    (butterflyRunNodes p).map (butterflyRunIndex p) = List.range (butterflyRunTail p+5) := by
  cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift <;>
    simp [butterflyRunNodes,butterflyRunIndex,butterflyRunTail,hb,hh,hd,List.range_succ]

theorem butterflyRunIndex_node (p : ButterflyP) (key : BF) (hk : key ∈ butterflyRunNodes p) :
    (butterflyRunNodes p)[butterflyRunIndex p key]? = some key := by
  cases key <;> cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
  all_goals simp [butterflyRunNodes,hb,hh,hd] at hk
  all_goals simp [butterflyRunNodes,butterflyRunIndex,butterflyRunTail,hb,hh,hd]

theorem butterflyRaw_get (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (key : BF) (hk : key ∈ butterflyRunNodes p) :
    (butterflyRaw p quant ofl twSem).blocks[butterflyRunIndex p key]? =
      some (key,butterflyRunPrims p quant ofl twSem key) := by
  rw [butterflyRaw_blocks,List.getElem?_map,butterflyRunIndex_node p key hk]
  rfl

theorem butterflyRaw_find (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (key : BF) (hk : key ∈ butterflyRunNodes p) :
    (butterflyRaw p quant ofl twSem).blocks.toArray.findIdx? (·.1=key) = some (butterflyRunIndex p key) := by
  rw [butterflyRaw_blocks]
  cases key <;> cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
  all_goals simp [butterflyRunNodes,hb,hh,hd] at hk
  all_goals simp [butterflyRunNodes,butterflyRunIndex,butterflyRunTail,hb,hh,hd,List.findIdx?_cons]

theorem butterflyRunDeps_mem (p : ButterflyP) (key : BF) (hk : key ∈ butterflyRunNodes p)
    (src : BF × ℕ) (hs : src ∈ butterflyRunDeps p key) : src.1 ∈ butterflyRunNodes p := by
  cases key <;> cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
  all_goals simp [butterflyRunNodes,hb,hh,hd] at hk
  all_goals simp [butterflyRunDeps,hb,hh,hd] at hs
  all_goals rcases hs with rfl | rfl | rfl
  all_goals simp [butterflyRunNodes,hb,hh,hd]

theorem butterflyRaw_runPrim (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (key : BF) (hk : key ∈ butterflyRunNodes p) :
    runPrim (butterflyRaw p quant ofl twSem) (butterflyRunIndex p key) = butterflyRunPrims p quant ofl twSem key := by
  simp [runPrim,butterflyRaw_get p quant ofl twSem key hk]

theorem butterflyRaw_runDrivers (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))
    (key : BF) (hk : key ∈ butterflyRunNodes p) :
    (runDrivers (butterflyRaw p quant ofl twSem))[butterflyRunIndex p key]? =
      some (((butterflyRunDeps p key).map fun v => some (butterflyRunIndex p v.1,v.2)).toArray) := by
  unfold runDrivers
  rw [Array.getElem?_map]
  simp only [List.getElem?_toArray,butterflyRaw_get p quant ofl twSem key hk,Option.map_some,
    butterflyRunPrims_arity]
  congr 2
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hjA : j<butterflyRunArity key := by simpa using hj
    have hjD : j<(butterflyRunDeps p key).length := by simpa using hj'
    simp only [List.getElem_map,List.getElem_range]
    rw [butterflyRaw_driver p quant ofl twSem key hk j hjA,
      List.getElem?_eq_getElem hjD]
    have hs := butterflyRunDeps_mem p key hk _ (List.getElem_mem hjD)
    have hf : (butterflyRaw p quant ofl twSem).blocks.findIdx? (·.1=(butterflyRunDeps p key)[j].1) =
        some (butterflyRunIndex p (butterflyRunDeps p key)[j].1) := by
      simpa using butterflyRaw_find p quant ofl twSem _ hs
    simp [hf]

end Casper.Blocks
