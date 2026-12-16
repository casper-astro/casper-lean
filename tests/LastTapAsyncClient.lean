import CasperLean.Candidates

namespace Casper.Blocks.LastTapAsync.Client

open Casper.Blocks.LastTapAsync

example (c : Config) (input : Nat → Input c) (t : Nat) :
    runCircuit c input t = specification c input t := stream_contract c input t

example (c : Config) : c.leadingLatency = c.validLatency :=
  c.latency_alignment

example (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.validLatency)).valid = (input n).dvin :=
  valid_delivery c input n

example (c : Config) (input : Nat → Input c) (t : Nat) :
    c.format.Contains (runCircuit c input t).data.re ∧
    c.format.Contains (runCircuit c input t).data.im := output_range c input t

example (x y : BitVec 8) : splitComplex (packComplex x y) = (x, y) :=
  split_packComplex x y

example (c : Config) (input : Nat → Packing.BusInput c) (t : Nat) :
    Packing.runPacked c input t =
      specification c (fun n => Packing.decodeInput c (input n)) t :=
  Packing.packed_stream_contract c input t

example (c : Config) (input : Nat → Input c) (t : Nat) :
    Bounds.PairFits c.raw.debug (c.productWidth + c.levels) (treeOutput c input t) :=
  Bounds.treeOutput_fits c input t

example (c : Config) :
    c.leadingLatency = c.raw.multLatency.toNat +
      (ceilLog2 c.raw.totalTaps.toNat + 1) * c.raw.addLatency.toNat :=
  Config.latency_formula c

example (c : Config) (t : Nat) :
    (origins c t).1 = (origins c t).2.2 ∧
    (origins c t).2.2 = origin (c.multDelay + (ceilLog2 c.taps + 1) * c.addDelay) t :=
  sideband_origins_aligned c t

example (c : Config) (input : Nat → Input c) (n : Nat) :
    runCircuit c input (n + (c.multDelay + (ceilLog2 c.taps + 1) * c.addDelay)) =
      ⟨convertedSpec c (addPair
        (productSpec c (input n).dinRe (input n).dinIm (input n).coeff)
        (sumPairs (tailPairs c (input (n + c.multDelay))))),
       (input n).sync, (input n).dvin⟩ :=
  aligned_delivery c input n

example (c : Config) (input : Nat → Input c) (t : Nat)
    (h : t < c.multDelay + (ceilLog2 c.taps + 1) * c.addDelay) :
    (runCircuit c input t).sync = false ∧ (runCircuit c input t).valid = false :=
  aligned_startup c input t h

example :
    twoCycleConfig.leadingLatency = 6 ∧ twoCycleConfig.validLatency = 6 ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 5).valid = false ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 5).sync = false ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 6).sync = true ∧
    (runCircuit twoCycleConfig (pulseInput twoCycleConfig) 6).valid = true :=
  aligned_pulse_execution

example (c : Config) :
    (generatedGraph c).nodes =
      [("split_data","bus_expand"), ("interpret_coeff","Reinterpret"),
       ("Mult1","Mult"), ("Mult","Mult"), ("ri_to_c","ri_to_c"),
       ("Concat","Concat"), ("Delay","Delay"), ("Delay1","Delay"),
       ("pfb_add_tree_async","pfb_add_tree_async")] :=
  generated_nodes c

example (c : Config) :
    (generatedGraph c).wires =
      [("din",1,"split_data",1), ("coeff",1,"interpret_coeff",1),
       ("split_data",1,"Mult1",1), ("split_data",2,"Mult",1),
       ("interpret_coeff",1,"Mult1",2), ("interpret_coeff",1,"Mult",2),
       ("Mult1",1,"ri_to_c",1), ("Mult",1,"ri_to_c",2),
       ("ri_to_c",1,"Concat",1), ("taps_in",1,"Concat",2),
       ("Concat",1,"pfb_add_tree_async",1), ("sync",1,"Delay",1),
       ("Delay",1,"pfb_add_tree_async",2), ("dvin",1,"Delay1",1),
       ("Delay1",1,"pfb_add_tree_async",3),
       ("pfb_add_tree_async",1,"dout",1), ("pfb_add_tree_async",2,"sync_out",1),
       ("pfb_add_tree_async",3,"dv_out",1)] :=
  generated_wires c

example (c : Config) :
    (generatedGraph c).wires.filter (fun w => w.1 == "Concat" || w.2.2.1 == "Concat") =
      [("ri_to_c",1,"Concat",1), ("taps_in",1,"Concat",2),
       ("Concat",1,"pfb_add_tree_async",1)] :=
  tail_wiring c

example (c : Config) :
    (generatedGraph c).wires.filter (fun w => w.1 == "pfb_add_tree_async") =
      [("pfb_add_tree_async",1,"dout",1), ("pfb_add_tree_async",2,"sync_out",1),
       ("pfb_add_tree_async",3,"dv_out",1)] :=
  output_wiring c

example (c : Config) :
    (generatedGraph c).debugLogger = c.raw.debug ∧
    (generatedGraph c).asyncMetadata = c.raw.async ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded :=
  generated_flags c

example (c : Config) :
    (generatedGraph c).tapCount = c.taps ∧
    (generatedGraph c).adderLevels = ceilLog2 c.taps ∧
    (generatedGraph c).multiplierLatency = c.multDelay ∧
    (generatedGraph c).adderLatency = c.addDelay ∧
    (generatedGraph c).convertLatency = c.addDelay ∧
    (generatedGraph c).validChildLatency = (ceilLog2 c.taps + 1) * c.addDelay ∧
    (generatedGraph c).scaleShift = -(1 + (c.levels : Int)) :=
  generated_child_parameters c

example :
    singleCombinationalConfig.levels = 0 ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 0).data = ⟨-1,1⟩ ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 0).sync = true ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 0).valid = true ∧
    (runCircuit singleCombinationalConfig (fun _ => singleCombinationalInput) 1).valid = true :=
  one_tap_zero_latency_execution

open Frontend

example (m : Mask) (xs : Args) (k : String) (v : Value) :
    getVar m ((k,v) :: xs) k = some v :=
  first_key m xs k v

example (m : Mask) (xs : Args) (k j : String) (h : k ≠ j) :
    getVar m ((j,.text k) :: xs) k = getVar m xs k :=
  skip_value m xs k j h

example (m : Mask) (k : String) :
    getVar m [] k = (defaults m).lookup k :=
  fallback m k

example (k : String) :
    getVar .parent [] k = none ∧
    getVar .child [] k = (if k = "block_version" then some (.num 2) else none) :=
  parent_child_fallbacks k

example :
    defaults .adder = [("n_inputs", .num 3), ("csp_latency", .num 1),
      ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
      ("dvalid_en", .text "off"), ("floating_point", .text "off"),
      ("float_type", .text "single"), ("exp_width", .num 8), ("frac_width", .num 24)] :=
  adder_fallbacks

example :
    defaults .bus = [("mode", .text "divisions of equal size"), ("outputNum", .num 2),
      ("outputWidth", .num 8), ("outputBinaryPt", .num 7), ("outputArithmeticType", .num 1),
      ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
      ("outputToModelAsWell", .text "off"), ("block_version", .num 1), ("draw_version", .num 3)] ∧
    getVar .bus [] "show_format" = none :=
  bus_fallbacks

example (xs : Args) :
    latencyArg xs = (xs.lookup "csp_latency").or ((xs.lookup "latency").or (some (.num 1))) :=
  latency_precedence xs

example :
    quantName .truncate = "Truncate" ∧ quantName .nearestAway = "Round  (unbiased: +/- Inf)" ∧
    quantName .nearestEven = "Round  (unbiased: Even Values)" ∧
    sourceQuantization .truncate = .truncate ∧ sourceQuantization .nearestAway = .nearestAway ∧
    sourceQuantization .nearestEven = .nearestEven :=
  quantization_choices

example (r : RawConfig) :
    hdlCallback { r with useHDL := true } =
      ({ r with useHDL := true, useEmbedded := false },
       [true,true,true,true,true,true,true,true,true,false,true,true]) ∧
    hdlCallback { r with useHDL := false } =
      ({ r with useHDL := false }, List.replicate 12 true) :=
  hdl_callback_branches r

example (xs : Args) (k : String) (ks : List String)
    (h : xs.lookup k = none) : propagate xs (k :: ks) = propagate xs ks :=
  propagate_missing xs k ks h

example (r : RawConfig) :
    parentArgs r =
      [("input_num", .num r.inputNum), ("total_taps", .num r.totalTaps),
       ("data_in_bits", .num r.dataInBits), ("data_out_bits", .num r.dataOutBits),
       ("coeff_bits", .num r.coeffBits), ("add_latency", .num r.addLatency),
       ("mult_latency", .num r.multLatency), ("quantization", .text (quantName r.quantization)),
       ("use_hdl", .text (onOff r.useHDL)), ("use_embedded", .text (onOff r.useEmbedded)),
       ("async", .text (onOff r.async)), ("debug_mode", .text (onOff r.debug))] :=
  parent_callback r

example (r : RawConfig) :
    childArgs r =
      [("input_num", .num r.inputNum), ("total_taps", .num r.totalTaps),
       ("data_in_bits", .num r.dataInBits), ("data_out_bits", .num r.dataOutBits),
       ("coeff_bits", .num r.coeffBits), ("add_latency", .num r.addLatency),
       ("quantization", .text (quantName r.quantization)), ("debug_mode", .text (onOff r.debug))] :=
  child_callback r

example :
    parentArgs defaultRaw =
      [("input_num", .num 1), ("total_taps", .num 2), ("data_in_bits", .num 8),
       ("data_out_bits", .num 18), ("coeff_bits", .num 8), ("add_latency", .num 1),
       ("mult_latency", .num 2), ("quantization", .text "Truncate"),
       ("use_hdl", .text "on"), ("use_embedded", .text "off"),
       ("async", .text "on"), ("debug_mode", .text "off")] ∧
    childArgs defaultRaw =
      [("input_num", .num 1), ("total_taps", .num 2), ("data_in_bits", .num 8),
       ("data_out_bits", .num 18), ("coeff_bits", .num 8), ("add_latency", .num 1),
       ("quantization", .text "Truncate"), ("debug_mode", .text "off")] :=
  library_defaults

example (n a : Int) (fresh : Bool) :
    adderArgs n a fresh =
      [("n_inputs", .num n), ("csp_latency", .num a), ("adder_imp", .text "Fabric"),
       ("dvalid_en", .num 0), ("floating_point", .num 0), ("float_type", .num 1),
       ("exp_width", .num 0), ("frac_width", .num 0),
       ("first_stage_hdl", .text (if fresh then "on" else "off"))] ∧
    latencyArg (adderArgs n a fresh) = some (.num a) :=
  adder_callback n a fresh

example (r : RawConfig) :
    splitArgs r = [("mode", .text "divisions of equal size"), ("outputNum", .num 2),
      ("outputWidth", .num r.dataInBits), ("outputBinaryPt", .num (if r.debug then 0 else r.dataInBits - 1)),
      ("outputArithmeticType", .num (if r.debug then 0 else 1)), ("show_format", .text "off"),
      ("outputToWorkspace", .text "off"), ("variablePrefix", .text "out"),
      ("outputToModelAsWell", .text "on")] :=
  split_callback r

example (r : RawConfig) :
    workspaceArgs { r with debug := false } = none ∧
    workspaceArgs { r with debug := true } = some
      [("mode", .text "divisions of equal size"), ("outputNum", .num (r.totalTaps * 2)),
       ("outputWidth", .num (r.coeffBits + r.dataInBits)), ("outputBinaryPt", .num 0),
       ("outputArithmeticType", .num 0), ("show_format", .text "off"),
       ("outputToWorkspace", .text "on"), ("variablePrefix", .text ("lasttap" ++ toString r.inputNum)),
       ("outputToModelAsWell", .text "off")] :=
  workspace_callback r

example :
    adderDialog true = [("n_inputs","2"), ("csp_latency","add_latency"), ("adder_imp","Fabric"),
      ("first_stage_hdl","off"), ("floating_point","off"), ("dvalid_en","off"),
      ("float_type","single"), ("frac_width","0"), ("exp_width","0")] ∧
    adderDialog false = [("n_inputs","2"), ("csp_latency","1"), ("adder_imp","Fabric"),
      ("first_stage_hdl","on"), ("floating_point","off"), ("dvalid_en","off"),
      ("float_type","single"), ("frac_width","0"), ("exp_width","0")] :=
  adder_dialogs

example :
    busDialog true = [("mode","divisions of equal size"), ("outputNum","2"),
      ("outputWidth","data_in_bits"), ("outputBinaryPt","data_in_bits - 1"),
      ("outputArithmeticType","1"), ("show_format","off"), ("outputToWorkspace","off"),
      ("variablePrefix","out"), ("outputToModelAsWell","on")] ∧
    busDialog false = [("mode","divisions of equal size"), ("outputNum","2"),
      ("outputWidth","16"), ("outputBinaryPt","0"), ("outputArithmeticType","0"),
      ("show_format","off"), ("outputToWorkspace","off"), ("variablePrefix","out"),
      ("outputToModelAsWell","on")] :=
  bus_dialogs

example (k : String) (v : Value) (xs : Args) :
    ordered ((k,v) :: xs) = (k, .inr v) :: ordered xs ∧ ordered [] = [] :=
  ordered_pairs k v xs

example (xs : Args) :
    stateArgs .parent xs = ("defaults", .inl []) :: ordered xs ∧
    stateArgs .child xs = ("defaults", .inl [("block_version", .num 2)]) :: ordered xs ∧
    stateArgs .adder xs = ("defaults", .inl (defaults .adder)) ::
      ("adder_tree_draw_version", .inr (.num 5)) ::
      ("draw_version", .inr (.num 3)) :: ordered xs ∧
    stateArgs .bus xs = ("defaults", .inl (defaults .bus)) :: ordered xs :=
  state_keys xs

example (m : Mask) (hash : Hash) (old : Cache) (xs : Args) :
    hit m hash old xs = true ↔
      old.version = some 3 ∧ old.state = some (hash (stateArgs m xs)) ∧
      old.snapshot = some (stateArgs m xs) ∧
      (m = .bus → exactFields old.parameters (stateArgs m xs) = true) :=
  hit_iff m hash old xs

example (ps key : Key) :
    exactFields (some ps) key = true ↔
      (ps.map Prod.fst).eraseDups.length = key.length ∧
      ∀ p ∈ key, ps.reverse.lookup p.1 = some p.2 :=
  exact_fields_iff ps key

example (m : Mask) (hash : Hash) (old : Cache) (xs : Args)
    (h : old.version ≠ some 3 ∨ old.state ≠ some (hash (stateArgs m xs)) ∨
      old.snapshot ≠ some (stateArgs m xs)) : hit m hash old xs = false :=
  stale_or_collision m hash old xs h

example (hash : Hash) (key : Key) :
    saveState hash false key = ⟨some 3, some (hash key), some key, some key, true⟩ ∧
    saveState hash true key = ⟨none,none,none,some key,true⟩ :=
  save_branches hash key

example (hash : Hash) (m : Mask) (xs : Args) :
    hit m hash (saveState hash true (stateArgs m xs)) xs = false ∧
    (hit m hash (saveState hash false (stateArgs m xs)) xs = true ↔
      (m = .bus → exactFields (some (stateArgs m xs)) (stateArgs m xs) = true)) :=
  save_then_lookup hash m xs

example (hash : Hash) :
    hit .bus hash (saveState hash false (stateArgs .bus (splitArgs defaultRaw)))
      (splitArgs defaultRaw) = true ∧
    hit .bus hash { saveState hash false (stateArgs .bus []) with parameters := none } [] = false ∧
    exactFields (some (stateArgs .bus [])) (stateArgs .bus [("n", .num 1)]) = false ∧
    exactFields (some (ordered [("n",.num 1)])) (ordered [("n",.num 2)]) = false :=
  bus_exact_cases hash

example :
    sameState (fun _ => 0) (saveState (fun _ => 0) false
      (ordered [("k",.array "uint8" [1,2] [some 0,none])]))
      (ordered [("k",.array "int8" [1,2] [some 0,none])]) = false ∧
    sameState (fun _ => 0) (saveState (fun _ => 0) false
      (ordered [("k",.array "uint8" [1,2] [some 0,none])]))
      (ordered [("k",.array "uint8" [2,1] [some 0,none])]) = false ∧
    sameState (fun _ => 0) (saveState (fun _ => 0) false
      (ordered [("a",.num 1),("b",.num 2)]))
      (ordered [("b",.num 2),("a",.num 1)]) = false :=
  typed_snapshot_cases

example (old : Cache) :
    invalidate old =
      (if old.parameters = none ∨ old.state = none then old else { old with state := none }) :=
  invalidation_cases old

example (e a t : Bool) (r : Option Bool) :
    emptyCheck e a t r =
      (if e ∧ a ∧ t then
        if r = none then some .unresolved else if r = some false then some .emptyValue else none
       else none) :=
  empty_check_cases e a t r

example (ok cached : Bool) (v e : Option Error) :
    let result : Plan := e.elim (if cached then .retain else if ok then .draw else .reject .wrongMask) Plan.reject
    plan .parent ok v e cached = result ∧ plan .child ok v e cached = result :=
  cache_first ok cached v e

example (ok cached : Bool) (v e : Option Error) :
    let result : Plan := if ok then (v.or e).elim (if cached then .retain else .draw) Plan.reject
                          else .reject .wrongMask
    plan .adder ok v e cached = result ∧ plan .bus ok v e cached = result :=
  validation_first ok cached v e

example (m : Mask) (hash : Hash) (old : Cache) (xs : Args) (lib done : Bool) (e : Error) :
    let before := if m = .parent then old else invalidate old
    trace m hash old xs lib done .retain = (old,old) ∧
    trace m hash old xs lib done (.reject e) = (old,old) ∧
    trace m hash old xs lib false .draw = (before,before) ∧
    trace m hash old xs lib true .draw = (before,saveState hash lib (stateArgs m xs)) :=
  trace_cases m hash old xs lib done e

example (n a e f : Int) :
    adderCheck n a false e f =
      (if 0 < n ∧ n ≤ 2^53 then
        if 0 ≤ a ∧ a ≤ 2^53 then none else some .latency
       else some .count) :=
  fixed_adder_validation n a e f

example :
    adderCheck 1 0 true 1 1 = none ∧ adderCheck 1 0 true 0 1 = some .exponent ∧
    adderCheck 1 1 true 1 2147483648 = some .fraction ∧
    adderCheck 2 1 true 3 4 = some .exponent ∧ adderCheck 2 1 true 17 4 = some .exponent ∧
    adderCheck 3 1 true 8 3 = some .fraction ∧ adderCheck 3 1 true 8 65 = some .fraction ∧
    adderCheck 2 0 true 4 6 = some .normalization ∧ adderCheck 2 0 true 4 5 = none ∧
    adderCheck 2 1 true 16 64 = none ∧ adderCheck 1 1 true 2147483648 8 = some .exponent ∧
    adderCheck 1 0 true 4 0 = some .fraction :=
  custom_adder_validation

example (used w bp ar : Int) :
    laneCheck used w bp ar =
      (if w ≤ 0 then some .width else if used + w > 2^53 then some .total
       else if bp > w then some .point
       else if ar = 0 ∨ ar = 1 ∨ ar = 2 ∨ ar = 9 then
         if ar = 2 ∧ ¬ (w = 1 ∧ bp = 0) then some .boolean else none
       else some .arithmetic) :=
  lane_cases used w bp ar

example (n w bp ar : Int) (log nameOK : Bool) :
    busCheck n w bp ar log nameOK =
      (if 0 < n then (laneCheck 0 w bp ar).or
        (if n ≤ 2^53 / w then if log ∧ ¬ nameOK then some .identifier else none
         else some .total) else some .outputs) :=
  bus_validation n w bp ar log nameOK

example :
    arbitraryBus [1,2] [0] [0] true true = none ∧
    arbitraryBus [1,2] [0,1,2] [0] false true = some .vectorLength ∧
    arbitraryBus [1,2] [0] [] false true = some .vectorLength ∧
    arbitraryBus [1,2] [0] [2] true false = some .boolean ∧
    arbitraryBus [1,2] [0,3] [2,9] false true = some .point ∧
    arbitraryBus [1,2] [0] [2,9] true false = some .identifier ∧
    arbitraryBus [9007199254740992,1] [0] [9,1] false true = some .total :=
  arbitrary_bus_cases

example (log also : Bool) :
    route 0 log also = (true, log, !log || also) ∧
    route 1 log also = (true, log, !log || also) ∧
    route 2 log also = (false, log, !log || also) ∧
    route 9 log also = (false,false,false) :=
  lane_routes log also

example :
    (splitArgs { defaultRaw with debug := true }).lookup "outputArithmeticType" = some (.num 0) ∧
    splitCheck { defaultRaw with debug := true } = none ∧
    ∀ r : RawConfig, splitCheck { r with debug := true } =
      busCheck 2 r.dataInBits 0 0 false true :=
  debug_split_validation

example :
    (2 : Int) * 281474976710656 * (defaultRaw.coeffBits + defaultRaw.dataInBits) = 2^53 ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 281474976710656 } true = none ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 281474976710657 } true =
      some .total :=
  workspace_width_limit

example :
    splitCheck defaultRaw = none ∧ splitCheck { defaultRaw with dataInBits := 0 } = some .width ∧
    splitCheck { defaultRaw with dataInBits := 4503599627370496 } = none ∧
    splitCheck { defaultRaw with dataInBits := 4503599627370497 } = some .total ∧
    workspaceCheck defaultRaw false = none ∧
    workspaceCheck { defaultRaw with debug := true } false = some .identifier ∧
    workspaceCheck { defaultRaw with debug := true } true = none ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 0 } false = some .outputs ∧
    workspaceCheck { defaultRaw with debug := true, totalTaps := 281474976710657 } true =
      some .total :=
  child_validation_cases

example (a r k : String) (ha : a ≠ "") :
    template "inactive" a r k = a ∧ template "resolved" a r k = r ∧
    template "none" a r k = builtinSource k ∧ template "implicit" a r k = a ∧
    template "implicit" "" r k = builtinSource k ∧ template "unresolved" a r k = "" ∧
    builtinSource "SubSystem" = "" ∧ builtinSource "S-Function" = "" ∧
    builtinSource "Inport" = "built-in/Inport" :=
  template_cases a r k ha

example (p name ref : String) (id : Nat) (source : Nat → String) (force : Bool) :
    reuse p name ref [⟨true,p,id⟩] source force =
      if templateMatches (source id) ref || force then .configure id
      else .replace id (p ++ "/" ++ name.replace "/" "//") :=
  reuse_decision p name ref id source force

example :
    templateMatches "xbsIndex_r4/Delay" "xbsIndex_r4/Delay" = true ∧
    templateMatches "xbsindex_r4/delay" "xbsIndex_r4/Delay" = true ∧
    reuse "tree" "delay_dv" "xbsIndex_r4/Delay" [⟨true,"tree",7⟩]
      (fun _ => "xbsIndex_r4/Delay") false = .configure 7 :=
  delay_template_match

example :
    reuse "P" "a/b" "x" [⟨false,"P",3⟩,⟨true,"Q",4⟩] (fun _ => "x") true = .create ("P/" ++ "a/b".replace "/" "//") ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩,⟨true,"P",3⟩] (fun _ => "X") false = .configure 3 ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩,⟨true,"P",4⟩] (fun _ => "x") true = .multiple ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩] (fun _ => "y") true = .configure 3 ∧
    reuse "P" "a/b" "x" [⟨true,"P",3⟩] (fun _ => "y") false = .replace 3 ("P/" ++ "a/b".replace "/" "//") ∧
    templateMatches "A\nB" "a b" = true :=
  reuse_paths

example (m : Mask) (hash : Hash) (old : Cache) (xs : Args) (ok : Bool)
    (v e : Option Error) :
    let decision := if hit m hash old xs then Plan.retain else if ok then .draw else .reject .wrongMask
    probe m hash old xs ok v e =
      if m = .parent ∨ m = .child then e.elim decision Plan.reject
      else if ok then (v.or e).elim decision Plan.reject else .reject .wrongMask :=
  probe_contract m hash old xs ok v e

example (hash : Hash) (r : RawConfig) :
    probe .parent hash (saveState hash false (stateArgs .parent (parentArgs r)))
      (parentArgs r) false none none = .retain ∧
    probe .child hash (saveState hash false (stateArgs .child (childArgs r)))
      (childArgs { r with async := !r.async }) true none none = .retain ∧
    probe .parent hash (saveState hash false (stateArgs .parent (parentArgs r)))
      (parentArgs { r with async := !r.async }) true none none = .draw :=
  callback_cache hash r

example (hash : Hash) (old : Cache) (r : RawConfig) (fresh : Bool) :
    let a := adderArgs r.totalTaps r.addLatency fresh
    probe .adder hash old a true (adderCheck r.totalTaps r.addLatency false 0 0) none =
      (adderCheck r.totalTaps r.addLatency false 0 0).elim
        (if hit .adder hash old a then .retain else .draw) Plan.reject ∧
    probe .bus hash old (splitArgs r) true (splitCheck r) none =
      (splitCheck r).elim (if hit .bus hash old (splitArgs r) then .retain else .draw) Plan.reject :=
  lower_probes hash old r fresh

example (r : RawConfig) :
    multiplierWrites r =
      [("Mult","use_embedded",onOff r.useEmbedded), ("Mult","use_behavioral_HDL",onOff r.useHDL),
       ("Mult1","use_embedded",onOff r.useEmbedded), ("Mult1","use_behavioral_HDL",onOff r.useHDL)] :=
  multiplier_order r

example (c : Config) :
    adderControls c.taps c.addDelay false = (c.treeDelay == 0,false,false) ∧
    adderControls c.taps c.addDelay true =
      (c.treeDelay == 0,c.treeDelay == 0,decide (0 < c.addDelay)) :=
  fixed_sync c

example (c : Config) :
    (generatedGraph c).validChildLatency = c.dataDelay ∧
    (generatedGraph c).multiplierLatency + (generatedGraph c).validChildLatency = c.leadingLatency ∧
    drawDelays c =
      [("delay_dv","latency",toString ((ceilLog2 c.taps + 1) * c.addDelay)),
       ("adder_tree1","csp_latency",toString c.addDelay), ("adder_tree2","csp_latency",toString c.addDelay),
       ("convert1","latency",toString c.addDelay), ("convert2","latency",toString c.addDelay),
       ("delay_convert","latency",toString c.addDelay)] :=
  drawn_alignment c

example (c : Config) (p : Nat) (imag : Bool) :
    laneSettings c p imag =
      (c.productWidth, -(((2*p + if imag then 1 else 0) * c.productWidth : Nat) : Int),
       if c.raw.debug then 0 else (c.productWidth : Int) - 2,
       if c.raw.debug then "Unsigned" else "Signed  (2's comp)",
       if c.raw.debug then "0" else "double(data_out_bits)-1") :=
  lane_settings c p imag

example (custom : Bool) :
    floatControls false custom = (false,false,false) ∧
    floatControls true custom = (true,custom,custom) :=
  float_callback custom

example (s : String) (h : s ≠ "dumbdown") (h' : s ≠ "unmask") :
    Frontend.munge true s = (false,false,false) ∧ Frontend.munge false s = (true,false,false) ∧
    Frontend.munge false "dumbdown" = (true,true,false) ∧ Frontend.munge false "unmask" = (true,false,true) :=
  munge_cases s h h'

example (hash : Hash) (old : Cache) (lib : Bool) (params : Key) (eq cls : Bool) :
    saveAction hash old lib false none params eq cls = none ∧
    saveAction hash old lib true none params eq cls = some (saveState hash lib params) :=
  ordinary_save hash old lib params eq cls

example (hash : Hash) (old : Cache) (lib : Bool) (key params : Key) (eq cls : Bool) :
    saveAction hash old lib false (some key) params eq cls = none ∧
    saveAction hash old lib true (some key) params eq cls =
      (if old.persistent ∧ eq ∧ sameState hash old key ∧ cls then none
       else some { saveState hash lib key with parameters := some params }) :=
  separate_save hash old lib key params eq cls

example (first : String) :
    adderImplementation "on" first = ("on","off","on") ∧
    adderImplementation "Behavioral" first = (first,"on","Fabric") ∧
    adderImplementation "Fabric" first = (first,"off","Fabric") ∧
    adderImplementation "DSP48" first = (first,"off","DSP48") :=
  adder_implementation first

example (ok : Bool) :
    captureSink true ok = some "built-in/To Workspace" ∧
    captureSink false true = some "simulink/Sinks/To Workspace" ∧
    captureSink false false = none :=
  workspace_sink ok

example :
    display .parent = ("",false) ∧ display .child = ("",false) ∧
    display .adder = ("",false) ∧ display .bus = ("",true) ∧
    busEdits true = [("mode","bus_expand_callback();"),("outputWidth","bus_expand_callback();"),
      ("outputToWorkspace","bus_expand_callback();")] ∧
    busEdits false = [("mode","%bus_expand_callback();"),("outputWidth","%bus_expand_callback();"),
      ("outputToWorkspace","%bus_expand_callback();")] :=
  mask_disclosures

end Casper.Blocks.LastTapAsync.Client
