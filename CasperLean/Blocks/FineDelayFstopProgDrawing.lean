import CasperLean.Blocks.FineDelayFstopProgFrontend

/-! Resolved, non-layout block requests. Counter metadata comes from either
the index or a scratch instance if forwarding prevents the direct query. -/
namespace Casper.Blocks.FineDelayFstopProg

structure PeriodInfo where
  defaultValue : String
  enumeration : Option (List String)

def supportsExplicit (p : PeriodInfo) : Bool :=
  p.enumeration.any fun names => names.any (fun n => lowerRef n == "explicit")

def periodToken (p : PeriodInfo) : String :=
  if supportsExplicit p || !(["on","off"].contains p.defaultValue) then "Explicit" else "on"

def probePeriod (cached : Option String) (direct scratch : Option PeriodInfo) : Option String :=
  match cached with
  | some v => some v
  | none => (direct.orElse fun _ => scratch).map periodToken

theorem period_paths (v : String) (p : PeriodInfo) (d s : Option PeriodInfo) :
    probePeriod (some v) d s = some v ∧
    probePeriod none (some p) s = some (periodToken p) ∧
    probePeriod none none (some p) = some (periodToken p) ∧
    probePeriod none none none = none := ⟨rfl,rfl,rfl,rfl⟩

theorem explicit_enum_iff (p : PeriodInfo) :
    supportsExplicit p = true ↔
      ∃ options, p.enumeration = some options ∧ ∃ opt ∈ options, lowerRef opt = "explicit" := by
  cases e : p.enumeration <;> simp [supportsExplicit, e]

theorem checkbox_period (p : PeriodInfo) (h : supportsExplicit p = false)
    (hd : p.defaultValue = "on" ∨ p.defaultValue = "off") :
    periodToken p = "on" := by
  rcases hd with hd|hd <;> simp [periodToken,h,hd]

theorem enum_period (p : PeriodInfo)
    (h : supportsExplicit p = true ∨ (p.defaultValue ≠ "on" ∧ p.defaultValue ≠ "off")) :
    periodToken p = "Explicit" := by
  rcases h with h | ⟨h1,h2⟩ <;> simp_all [periodToken]

theorem token_examples :
    periodToken ⟨"on",none⟩ = "on" ∧ periodToken ⟨"off",some ["on","off"]⟩ = "on" ∧
    periodToken ⟨"off",some ["eXpLiCiT"]⟩ = "Explicit" ∧
    periodToken ⟨"ON",none⟩ = "Explicit" := by decide +kernel

abbrev Settings := List (String × String)

def counterArgs (width : Nat) (start : Settings) (stride : Nat) : Settings :=
  [("cnt_type","Free Running"), ("n_bits",toString width), ("bin_pt","0"),
   ("arith_type","Unsigned")] ++ start ++ [("cnt_by_val",toString stride), ("operation","Up")]

def constantArgs (value width : Nat) : Settings :=
  [("const",toString value), ("gui_display_data_type","Fixed-point"), ("arith_type","Unsigned"),
   ("n_bits",toString width), ("bin_pt","0"), ("explicit_period","on"), ("period","1")]

def logicalArgs (op : String) : Settings :=
  [("logical_function",op), ("inputs","2"), ("precision","Full"), ("arith_type","Unsigned"),
   ("n_bits","1"), ("bin_pt","0"), ("align_bp","on"), ("latency","0")]

def periodArgs (p : PeriodInfo) : Settings :=
  [("explicit_period",periodToken p), ("period","1")]

def laneSettings (c : Config) (i : Nat) (p : PeriodInfo) : LaneNode → Settings
  | .fractionReg | .rateReg => [("en","on")]
  | .channelCount => counterArgs (channelBits c) [("start_count",toString i)] c.lanes ++ [("rst","on")]
  | .resetOr | .phaseAdvanceOr => logicalArgs "OR"
  | .frameCount => counterArgs (frameBits c) [("start_count","0")] 1 ++ [("rst","on")]
  | .frameTerminal => constantArgs c.terminal (frameBits c)
  | .fractionMult =>
    [("en","off"), ("precision","User Defined"), ("arith_type","Unsigned"),
     ("n_bits",toString c.thetaBits), ("bin_pt","0"), ("use_embedded","on"),
     ("pipeline","on"), ("use_rpm","on")]
  | .pulseExt => [("pulse_len","2^27")]
  | .resetCast => [("gui_display_data_type","Boolean"), ("arith_type","Boolean"), ("latency","0")]
  | .frameEq | .rateEq => [("mode","a=b"), ("latency","0")]
  | .loadAnd => logicalArgs "AND"
  | .cycleCount => counterArgs c.fftCycleBits [] 1 ++ [("rst","on"), ("en","on")]
  | .loadDelay | .syncDelay => [("latency","1")]
  | .rateEdge | .pack | .dataIn | .dataOut => []
  | .zeroRate => constantArgs 0 c.fftCycleBits
  | .liveRateNe => [("mode","a!=b"), ("latency","0")]
  | .rateMux => [("inputs","2"), ("precision","Full")]
  | .fringeCount => counterArgs c.thetaBits [] 1 ++ periodArgs p ++ [("load_pin","on"), ("en","on")]
  | .fringeDelay => [("latency",toString fringeDelay)]
  | .phaseAdd =>
    [("en","off"), ("mode","Addition"), ("precision","User Defined"), ("arith_type","Unsigned"),
     ("n_bits",toString c.thetaBits), ("bin_pt","0"), ("quantization","Truncate"),
     ("overflow","Wrap"), ("latency",toString phaseAddLatency)]
  | .sincos =>
    [("func","sine and cosine"), ("neg_sin","off"), ("neg_cos","off"),
     ("bit_width",toString c.sineCosBits), ("depth_bits",toString c.thetaBits),
     ("bram_latency",toString lookupLatency), ("symmetric","off"), ("handle_sync","off")]
  | .dataDelay => [("latency",toString inputDelay)]
  | .unpack => [("n_bits",toString c.fftBits), ("bin_pt",toString (Int.ofNat c.fftBits - 1))]
  | .cmult => [("mult_latency",toString complexMultLatency), ("add_latency","0")]
  | .realCast | .imagCast =>
    [("arith_type","Signed"), ("n_bits","double(fft_bits)"), ("bin_pt","double(fft_bits)-1"),
     ("latency","0"), ("ShowName","off")]

theorem fringe_counter_alignment (c : Config) (i : Nat) (p : PeriodInfo) :
    laneSettings c i p .fringeCount =
      [("cnt_type","Free Running"), ("n_bits",toString c.thetaBits), ("bin_pt","0"),
       ("arith_type","Unsigned"), ("cnt_by_val","1"), ("operation","Up"),
       ("explicit_period",periodToken p), ("period","1"), ("load_pin","on"), ("en","on")] ∧
    laneSettings c i p .fringeDelay = [("latency","2")] ∧
    laneSettings c i p .loadDelay = [("latency","1")] ∧
    laneSettings c i p .syncDelay = [("latency","1")] := ⟨rfl,rfl,rfl,rfl⟩

theorem channel_and_rate_settings (c : Config) (i : Nat) (p : PeriodInfo) :
    laneSettings c i p .channelCount =
      [("cnt_type","Free Running"), ("n_bits",toString (ceilLog2 c.fftLength)), ("bin_pt","0"),
       ("arith_type","Unsigned"), ("start_count",toString i), ("cnt_by_val",toString c.lanes),
       ("operation","Up"), ("rst","on")] ∧
    laneSettings c i p .frameCount =
      [("cnt_type","Free Running"), ("n_bits",toString (ceilLog2 (ceilDiv c.fftLength c.lanes))),
       ("bin_pt","0"), ("arith_type","Unsigned"), ("start_count","0"), ("cnt_by_val","1"),
       ("operation","Up"), ("rst","on")] ∧
    laneSettings c i p .cycleCount =
      [("cnt_type","Free Running"), ("n_bits",toString c.fftCycleBits), ("bin_pt","0"),
       ("arith_type","Unsigned"), ("cnt_by_val","1"), ("operation","Up"), ("rst","on"), ("en","on")] ∧
    laneSettings c i p .frameTerminal =
      [("const",toString c.terminal), ("gui_display_data_type","Fixed-point"), ("arith_type","Unsigned"),
       ("n_bits",toString (frameBits c)), ("bin_pt","0"), ("explicit_period","on"), ("period","1")] ∧
    laneSettings c i p .zeroRate =
      [("const","0"), ("gui_display_data_type","Fixed-point"), ("arith_type","Unsigned"),
       ("n_bits",toString c.fftCycleBits), ("bin_pt","0"), ("explicit_period","on"), ("period","1")] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem phase_and_output_settings (c : Config) (i : Nat) (p : PeriodInfo) :
    laneSettings c i p .fractionMult =
      [("en","off"),("precision","User Defined"),("arith_type","Unsigned"),
       ("n_bits",toString c.thetaBits),("bin_pt","0"),("use_embedded","on"),
       ("pipeline","on"),("use_rpm","on")] ∧
    laneSettings c i p .phaseAdd =
      [("en","off"),("mode","Addition"),("precision","User Defined"),("arith_type","Unsigned"),
       ("n_bits",toString c.thetaBits),("bin_pt","0"),("quantization","Truncate"),
       ("overflow","Wrap"),("latency","2")] ∧
    laneSettings c i p .sincos =
      [("func","sine and cosine"),("neg_sin","off"),("neg_cos","off"),
       ("bit_width",toString c.sineCosBits),("depth_bits",toString c.thetaBits),
       ("bram_latency","2"),("symmetric","off"),("handle_sync","off")] ∧
    laneSettings c i p .dataDelay = [("latency","7")] ∧
    laneSettings c i p .unpack = [("n_bits",toString c.fftBits),("bin_pt",toString (Int.ofNat c.fftBits - 1))] ∧
    laneSettings c i p .cmult = [("mult_latency","2"),("add_latency","0")] ∧
    laneSettings c i p .realCast =
      [("arith_type","Signed"),("n_bits","double(fft_bits)"),("bin_pt","double(fft_bits)-1"),
       ("latency","0"),("ShowName","off")] ∧
    laneSettings c i p .imagCast = laneSettings c i p .realCast :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem control_settings (c : Config) (i : Nat) (p : PeriodInfo) :
    laneSettings c i p .fractionReg = [("en","on")] ∧
    laneSettings c i p .rateReg = [("en","on")] ∧
    laneSettings c i p .pulseExt = [("pulse_len","2^27")] ∧
    laneSettings c i p .resetCast =
      [("gui_display_data_type","Boolean"),("arith_type","Boolean"),("latency","0")] ∧
    laneSettings c i p .frameEq = [("mode","a=b"),("latency","0")] ∧
    laneSettings c i p .rateEq = [("mode","a=b"),("latency","0")] ∧
    laneSettings c i p .liveRateNe = [("mode","a!=b"),("latency","0")] ∧
    laneSettings c i p .rateMux = [("inputs","2"),("precision","Full")] ∧
    laneSettings c i p .resetOr = logicalArgs "OR" ∧
    laneSettings c i p .phaseAdvanceOr = logicalArgs "OR" ∧
    laneSettings c i p .loadAnd = logicalArgs "AND" ∧
    (∀ op, logicalArgs op = [("logical_function",op),("inputs","2"),("precision","Full"),
       ("arith_type","Unsigned"),("n_bits","1"),("bin_pt","0"),("align_bp","on"),("latency","0")]) ∧
    laneSettings c i p .rateEdge = [] ∧ laneSettings c i p .pack = [] ∧
    laneSettings c i p .dataIn = [] ∧ laneSettings c i p .dataOut = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩

structure Request where
  name : String
  source : String
  settings : Settings

def sharedRequest : SharedNode → Request
  | .sync => ⟨"sync","built-in/Inport",[]⟩
  | .thetaFract => ⟨"theta_fract","built-in/Inport",[]⟩
  | .thetaFs => ⟨"theta_fs","built-in/Inport",[]⟩
  | .fftFs => ⟨"fft_fs","built-in/Inport",[]⟩
  | .enThetaFs => ⟨"en_theta_fs","built-in/Inport",[]⟩
  | .syncDelay => ⟨"sync_delay","casper_library_delays/sync_delay",[("DelayLen","3+4+2")]⟩
  | .syncOut => ⟨"sync_out","built-in/Outport",[]⟩

def request (c : Config) (p : PeriodInfo) : DrawingNode → Request
  | .shared n => sharedRequest n
  | .lane i n => ⟨laneSourceName c.lanes i n, laneSourceBlock n, laneSettings c i p n⟩

def generate (c : Config) (p : PeriodInfo) : List Request × List DrawingEdge :=
  ((drawingNodes c.lanes).map (request c p), drawingEdges c.lanes)

theorem generated_drawing (c : Config) (p : PeriodInfo) (h : 0 < c.lanes) :
    generate c p =
      (([DrawingNode.shared .sync, DrawingNode.shared .thetaFract, DrawingNode.shared .thetaFs, DrawingNode.shared .fftFs,
         DrawingNode.shared .enThetaFs, DrawingNode.shared .syncDelay, DrawingNode.shared .syncOut] ++
       (List.range c.lanes).flatMap (fun i => laneNodes.map (DrawingNode.lane i))).map (request c p),
       [⟨⟨.shared .sync,1⟩, ⟨.shared .syncDelay,1⟩⟩,
        ⟨⟨.shared .syncDelay,1⟩, ⟨.shared .syncOut,1⟩⟩] ++ (List.range c.lanes).flatMap laneEdges) := by
  simp only [generate, drawingNodes, Nat.ne_of_gt h, ↓reduceIte]
  rfl

theorem shared_inventory (c : Config) (p : PeriodInfo) :
    activeSharedNodes.map (request c p) =
      [⟨"sync","built-in/Inport",[]⟩, ⟨"theta_fract","built-in/Inport",[]⟩,
       ⟨"theta_fs","built-in/Inport",[]⟩, ⟨"fft_fs","built-in/Inport",[]⟩,
       ⟨"en_theta_fs","built-in/Inport",[]⟩,
       ⟨"sync_delay","casper_library_delays/sync_delay",[("DelayLen","3+4+2")]⟩,
       ⟨"sync_out","built-in/Outport",[]⟩] := rfl

theorem interface_inventory (n : Nat) (h : 0 < n) :
    sourceInputNodes n = [.shared .sync,.shared .thetaFract,.shared .thetaFs,.shared .fftFs,
      .shared .enThetaFs] ++ (List.range n).map (fun i => .lane i .dataIn) ∧
    sourceOutputNodes n = .shared .syncOut :: (List.range n).map (fun i => .lane i .dataOut) ∧
    activeSharedNodes.map sourceInputPort =
      [some 1,some 2,some 3,some 4,some 5,none,none] ∧
    activeSharedNodes.map sourceOutputPort = [none,none,none,none,none,none,some 1] := by
  simp only [sourceInputNodes, Nat.ne_of_gt h, ↓reduceIte]
  exact ⟨trivial,rfl,rfl,rfl⟩

/-- sincos is called without a same_state short circuit. Its generated mask
orders symmetric and handle_sync ahead of the three numeric parameters. -/
def sincosKey (c : Config) : Args :=
  [("defaults",cell [0,0] []), ("func",chars "sine and cosine"),
   ("neg_sin",chars "off"), ("neg_cos",chars "off"), ("symmetric",chars "off"),
   ("handle_sync",chars "off"), ("depth_bits",number c.thetaBits),
   ("bit_width",number c.sineCosBits), ("bram_latency",number lookupLatency)]

def romSettings (fn : String) : Settings :=
  let depth := "2^double(depth_bits)"
  [("depth",depth), ("initVector",fn ++ "(2*pi*(0:" ++ depth ++ "-1)/" ++ depth ++ ")"),
   ("latency","double(bram_latency)"), ("n_bits","double(bit_width)"),
   ("bin_pt","double(bit_width)-1")]

def sincosDrawing (depth : Nat) : List Request × List (String × String) :=
  if depth = 0 then ([],[]) else
    ([⟨"theta","built-in/inport",[("Port","1")]⟩,
      ⟨"sine","built-in/outport",[("Port","1")]⟩,
      ⟨"cos","built-in/outport",[("Port","2")]⟩,
      ⟨"rom0","xbsIndex_r4/ROM",romSettings "sin"⟩,
      ⟨"rom1","xbsIndex_r4/ROM",romSettings "cos"⟩],
     [("theta/1","rom0/1"),("rom0/1","sine/1"),("theta/1","rom1/1"),("rom1/1","cos/1")])

theorem sincos_contract (c : Config) (h : 0 < c.thetaBits) :
    sincosKey c =
      [("defaults",cell [0,0] []), ("func",chars "sine and cosine"),
       ("neg_sin",chars "off"),("neg_cos",chars "off"),("symmetric",chars "off"),
       ("handle_sync",chars "off"),("depth_bits",number c.thetaBits),
       ("bit_width",number c.sineCosBits),("bram_latency",number 2)] ∧
    sincosDrawing 0 = ([],[]) ∧
    sincosDrawing c.thetaBits =
      ([⟨"theta","built-in/inport",[("Port","1")]⟩,
        ⟨"sine","built-in/outport",[("Port","1")]⟩,
        ⟨"cos","built-in/outport",[("Port","2")]⟩,
        ⟨"rom0","xbsIndex_r4/ROM",
          [("depth","2^double(depth_bits)"),
           ("initVector","sin(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"),
           ("latency","double(bram_latency)"),("n_bits","double(bit_width)"),("bin_pt","double(bit_width)-1")]⟩,
        ⟨"rom1","xbsIndex_r4/ROM",
          [("depth","2^double(depth_bits)"),
           ("initVector","cos(2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits))"),
           ("latency","double(bram_latency)"),("n_bits","double(bit_width)"),("bin_pt","double(bit_width)-1")]⟩],
       [("theta/1","rom0/1"),("rom0/1","sine/1"),("theta/1","rom1/1"),("rom1/1","cos/1")]) := by
  simp only [sincosDrawing, Nat.ne_of_gt h, ↓reduceIte]
  exact ⟨rfl,trivial,rfl⟩

theorem lane_inventory (c : Config) (p : PeriodInfo) (i : Nat) :
    (drawnLaneNodes i).map (request c p) =
     [⟨"Fract_Theta_Reg" ++ toString (i + 1), "xbsIndex_r4/Register", laneSettings c i p .fractionReg⟩,
      ⟨"FFT_Chnl_Cnt" ++ toString (2 * i + 1), "xbsIndex_r4/Counter", laneSettings c i p .channelCount⟩,
      ⟨"Logical" ++ toString (i + 1), "xbsIndex_r4/Logical", laneSettings c i p .resetOr⟩,
      ⟨"FFT_Chnl_Cnt" ++ toString (2 * i + 2), "xbsIndex_r4/Counter", laneSettings c i p .frameCount⟩,
      ⟨"FFT_Length" ++ toString (i + 1), "xbsIndex_r4/Constant", laneSettings c i p .frameTerminal⟩,
      ⟨"Fract_Theta_Mult" ++ toString (i + 1), "xbsIndex_r4/Mult", laneSettings c i p .fractionMult⟩,
      ⟨"pulse_ext" ++ toString (i + 1), "casper_library_misc/pulse_ext", laneSettings c i p .pulseExt⟩,
      ⟨"Convert" ++ toString (3 * i + 1), "xbsIndex_r4/Convert", laneSettings c i p .resetCast⟩,
      ⟨"Relational" ++ toString (2 * i + 1), "xbsIndex_r4/Relational", laneSettings c i p .frameEq⟩,
      ⟨"Logical" ++ toString (i + 1 + c.lanes), "xbsIndex_r4/Logical", laneSettings c i p .loadAnd⟩,
      ⟨"FFT_Cycle_Cnt" ++ toString (i + 1), "xbsIndex_r4/Counter", laneSettings c i p .cycleCount⟩,
      ⟨"Fringe_Rate_Reg" ++ toString (i + 1), "xbsIndex_r4/Register", laneSettings c i p .rateReg⟩,
      ⟨"Delay" ++ toString (i + 1), "xbsIndex_r4/Delay", laneSettings c i p .loadDelay⟩,
      ⟨"Delay" ++ toString (i + 1 + c.lanes), "xbsIndex_r4/Delay", laneSettings c i p .syncDelay⟩,
      ⟨"Relational" ++ toString (2 * i + 2), "xbsIndex_r4/Relational", laneSettings c i p .rateEq⟩,
      ⟨"Logical" ++ toString (i + 1 + 2 * c.lanes), "xbsIndex_r4/Logical", laneSettings c i p .phaseAdvanceOr⟩,
      ⟨"posedge" ++ toString (i + 1), "casper_library_misc/posedge", laneSettings c i p .rateEdge⟩,
      ⟨"fstop_sel" ++ toString (i + 1), "xbsIndex_r4/Constant", laneSettings c i p .zeroRate⟩,
      ⟨"Relational_sel" ++ toString (i + 1), "xbsIndex_r4/Relational", laneSettings c i p .liveRateNe⟩,
      ⟨"fstop_mux" ++ toString (i + 1), "xbsIndex_r4/Mux", laneSettings c i p .rateMux⟩,
      ⟨"Fringe_Theta_Cnt" ++ toString (i + 1), "xbsIndex_r4/Counter", laneSettings c i p .fringeCount⟩,
      ⟨"Delay" ++ toString (i + 1 + 2 * c.lanes), "xbsIndex_r4/Delay", laneSettings c i p .fringeDelay⟩,
      ⟨"Fract_Fringe_Adder" ++ toString (i + 1), "xbsIndex_r4/AddSub", laneSettings c i p .phaseAdd⟩,
      ⟨"SineCosine" ++ toString (i + 1), "casper_library_downconverter/sincos", laneSettings c i p .sincos⟩,
      ⟨"Input_Del" ++ toString (i + 1), "xbsIndex_r4/Delay", laneSettings c i p .dataDelay⟩,
      ⟨"c_to_ri" ++ toString (i + 1), "casper_library_misc/c_to_ri", laneSettings c i p .unpack⟩,
      ⟨"cmult" ++ toString (i + 1), "casper_library_multipliers/cmult_4bit_hdl", laneSettings c i p .cmult⟩,
      ⟨"Convert" ++ toString (3 * i + 2), "xbsIndex_r4/Convert", laneSettings c i p .realCast⟩,
      ⟨"Convert" ++ toString (3 * i + 3), "xbsIndex_r4/Convert", laneSettings c i p .imagCast⟩,
      ⟨"ri_to_c" ++ toString (i + 1), "casper_library_misc/ri_to_c", laneSettings c i p .pack⟩,
      ⟨"pol" ++ toString (i) ++ "_in", "built-in/Inport", laneSettings c i p .dataIn⟩,
      ⟨"out" ++ toString (i), "built-in/Outport", laneSettings c i p .dataOut⟩] := rfl

theorem all_lane_wires (i : Nat) :
    laneEdges i =
     [⟨⟨.shared .sync,1⟩, ⟨.lane i .fractionReg,2⟩⟩,
      ⟨⟨.shared .sync,1⟩, ⟨.lane i .channelCount,1⟩⟩,
      ⟨⟨.shared .sync,1⟩, ⟨.lane i .loadAnd,1⟩⟩,
      ⟨⟨.shared .sync,1⟩, ⟨.lane i .resetOr,2⟩⟩,
      ⟨⟨.shared .sync,1⟩, ⟨.lane i .frameCount,1⟩⟩,
      ⟨⟨.shared .sync,1⟩, ⟨.lane i .rateReg,2⟩⟩,
      ⟨⟨.shared .sync,1⟩, ⟨.lane i .syncDelay,1⟩⟩,
      ⟨⟨.shared .thetaFract,1⟩, ⟨.lane i .fractionReg,1⟩⟩,
      ⟨⟨.lane i .fractionReg,1⟩, ⟨.lane i .fractionMult,1⟩⟩,
      ⟨⟨.lane i .channelCount,1⟩, ⟨.lane i .fractionMult,2⟩⟩,
      ⟨⟨.shared .enThetaFs,1⟩, ⟨.lane i .pulseExt,1⟩⟩,
      ⟨⟨.lane i .rateEdge,1⟩, ⟨.lane i .resetOr,1⟩⟩,
      ⟨⟨.lane i .resetOr,1⟩, ⟨.lane i .resetCast,1⟩⟩,
      ⟨⟨.lane i .frameCount,1⟩, ⟨.lane i .frameEq,1⟩⟩,
      ⟨⟨.lane i .frameTerminal,1⟩, ⟨.lane i .frameEq,2⟩⟩,
      ⟨⟨.lane i .resetCast,1⟩, ⟨.lane i .cycleCount,1⟩⟩,
      ⟨⟨.lane i .frameEq,1⟩, ⟨.lane i .cycleCount,2⟩⟩,
      ⟨⟨.shared .fftFs,1⟩, ⟨.lane i .rateReg,1⟩⟩,
      ⟨⟨.lane i .cycleCount,1⟩, ⟨.lane i .rateEq,1⟩⟩,
      ⟨⟨.lane i .rateReg,1⟩, ⟨.lane i .rateEq,2⟩⟩,
      ⟨⟨.lane i .rateEq,1⟩, ⟨.lane i .rateEdge,1⟩⟩,
      ⟨⟨.lane i .pulseExt,1⟩, ⟨.lane i .loadAnd,2⟩⟩,
      ⟨⟨.lane i .loadAnd,1⟩, ⟨.lane i .loadDelay,1⟩⟩,
      ⟨⟨.lane i .loadDelay,1⟩, ⟨.lane i .fringeCount,1⟩⟩,
      ⟨⟨.shared .thetaFs,1⟩, ⟨.lane i .fringeCount,2⟩⟩,
      ⟨⟨.lane i .syncDelay,1⟩, ⟨.lane i .phaseAdvanceOr,1⟩⟩,
      ⟨⟨.lane i .rateEdge,1⟩, ⟨.lane i .phaseAdvanceOr,2⟩⟩,
      ⟨⟨.lane i .zeroRate,1⟩, ⟨.lane i .liveRateNe,1⟩⟩,
      ⟨⟨.shared .fftFs,1⟩, ⟨.lane i .liveRateNe,2⟩⟩,
      ⟨⟨.lane i .liveRateNe,1⟩, ⟨.lane i .rateMux,1⟩⟩,
      ⟨⟨.lane i .loadDelay,1⟩, ⟨.lane i .rateMux,2⟩⟩,
      ⟨⟨.lane i .phaseAdvanceOr,1⟩, ⟨.lane i .rateMux,3⟩⟩,
      ⟨⟨.lane i .rateMux,1⟩, ⟨.lane i .fringeCount,3⟩⟩,
      ⟨⟨.lane i .fractionMult,1⟩, ⟨.lane i .phaseAdd,1⟩⟩,
      ⟨⟨.lane i .fringeCount,1⟩, ⟨.lane i .fringeDelay,1⟩⟩,
      ⟨⟨.lane i .fringeDelay,1⟩, ⟨.lane i .phaseAdd,2⟩⟩,
      ⟨⟨.lane i .phaseAdd,1⟩, ⟨.lane i .sincos,1⟩⟩,
      ⟨⟨.lane i .dataIn,1⟩, ⟨.lane i .dataDelay,1⟩⟩,
      ⟨⟨.lane i .dataDelay,1⟩, ⟨.lane i .unpack,1⟩⟩,
      ⟨⟨.lane i .unpack,1⟩, ⟨.lane i .cmult,1⟩⟩,
      ⟨⟨.lane i .unpack,2⟩, ⟨.lane i .cmult,2⟩⟩,
      ⟨⟨.lane i .sincos,2⟩, ⟨.lane i .cmult,3⟩⟩,
      ⟨⟨.lane i .sincos,1⟩, ⟨.lane i .cmult,4⟩⟩,
      ⟨⟨.lane i .cmult,1⟩, ⟨.lane i .realCast,1⟩⟩,
      ⟨⟨.lane i .cmult,2⟩, ⟨.lane i .imagCast,1⟩⟩,
      ⟨⟨.lane i .realCast,1⟩, ⟨.lane i .pack,1⟩⟩,
      ⟨⟨.lane i .imagCast,1⟩, ⟨.lane i .pack,2⟩⟩,
      ⟨⟨.lane i .pack,1⟩, ⟨.lane i .dataOut,1⟩⟩] := rfl


/-- Physical profile of a completed parent redraw. Inherited binary points
are independent of the mask. The graph is a normalized inventory, separate
from the order in which Simulink receives its block requests. -/
def sourceConfig (r : RawConfig) (frac rate : Int) : Config :=
  ⟨laneCount r, r.fftLen.toNat, r.fftBits.toNat, r.thetaBits.toNat, r.sineCosBits.toNat,
   r.fftCycleBits.toNat, frac, rate, r.fftLen.toNat / laneCount r - 1⟩

def redrawDrawing (ctx : Context) (args : Args) (frac rate : Int) (p : PeriodInfo) :
    Option (List Request × List DrawingEdge) :=
  match planDisposition ctx args with
  | .redraw .populated => some (generate (sourceConfig (rawFields (resolveFields args)) frac rate) p)
  | _ => none

theorem drawing_on_redraw (ctx : Context) (args : Args) (frac rate : Int) (p : PeriodInfo) :
    let r := rawFields (resolveFields args)
    redrawDrawing ctx args frac rate p =
      if planDisposition ctx args = .redraw .populated then
        some (generate ⟨r.nInput.toNat, r.fftLen.toNat, r.fftBits.toNat, r.thetaBits.toNat,
          r.sineCosBits.toNat, r.fftCycleBits.toNat, frac, rate, r.fftLen.toNat / r.nInput.toNat - 1⟩ p)
      else none := by
  cases e : planDisposition ctx args with
  | redraw d => cases d <;> rw [redrawDrawing,e] <;> rfl
  | _ => rw [redrawDrawing,e] <;> rfl

theorem source_counter_geometry (r : RawConfig) (frac rate : Int) (hg : validateGeometry r = none) :
    let c := sourceConfig r frac rate
    0 < c.lanes ∧ 0 < frameBits c ∧ modulus (channelBits c) = c.fftLength ∧
    modulus (frameBits c) = c.fftLength / c.lanes ∧ c.terminal + 1 = modulus (frameBits c) := by
  obtain ⟨⟨hn,_⟩,_,_,⟨a,ha⟩,⟨b,hb⟩,hlt⟩ := (geometry_iff r).mp hg
  have hab : b < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hs : a = b + (a - b) := by omega
  have he : r.fftLen.toNat = 2^b * 2^(a-b) := by rw [ha, ← Nat.pow_add, ← hs]
  have hw := (exact_counter_widths b (a-b) 0 0 0 0).2.1
  change ceilLog2 (ceilDiv (2^b * 2^(a-b)) (2^b)) = a-b at hw
  have hp := Nat.two_pow_pos b
  have hq := Nat.two_pow_pos (a-b)
  simp only [sourceConfig, laneCount, frameBits, channelBits, he, hb, hw, modulus,
    Nat.mul_div_cancel_left _ hp]
  rw [← Nat.pow_add, ceilLog2_power, Nat.pow_add]
  exact ⟨hp,Nat.sub_pos_of_lt hab,rfl,trivial,Nat.sub_add_cancel hq⟩
end Casper.Blocks.FineDelayFstopProg
