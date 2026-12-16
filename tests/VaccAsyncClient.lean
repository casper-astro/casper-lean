import CasperLean.Candidates

namespace Casper.VaccAsync.Client

example (c : Config) (x : Sample) (feedback : BitVec c.width) :
    addWord c x feedback = BitVec.ofInt c.width (scaledInput c x) + feedback :=
  addWord_bits c x feedback

example (c : Config) (input : Nat → ControlInput) (t : Nat) :
    controlRun c input t = controlSpec c input t := control_refinement c input t

example (c : Config) (input : Nat → Input) : FullContract c input :=
  complete_contract c input

example (c : Config) (input : Nat → Input) (t : Nat) :
    execute c input t = specification c input t := complete_output_contract c input t

example (c : Config) :
    ∃ input : Nat → Input, (execute c input 10).word ≠ 0 ∧
      (execute c input 10).valid = true ∧ (execute c input 10).sync = true ∧
      outputEvents c input 10 = [0] := nonzero_productive_witness c

example (c : Config) (s : State c) (i : Input) :
    sourcePublicOutputs c s i =
      [("dout", some (.word (output c s).word)),
       ("valid_out", some (.flag (output c s).valid)),
       ("sync_out", some (.flag (output c s).sync))] :=
  source_public_output_composition c s i

example (c : Config) : 0 < depth c :=
  depth_positive c

example (c : Config) : 0 < c.width :=
  width_positive c

example (r : RawConfig) :
    numericFault r =
      if r.vecLen < 1 then some .vecLen
      else if ¬ (1 ≤ r.width ∧ r.width ≤ 4096) then some .nBits
      else if ¬ (0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width) then some .binPt
      else none :=
  numeric_validation_order r

example (e : Int) :
    depthFault e =
      if e < 3 ∨ 1023 < e then some .depthRange
      else if 54 ≤ e then some .terminalPrecision
      else none :=
  depth_validation_order e

example (r : RawConfig) :
    resolve r = .error .vecLen ∨ resolve r = .error .nBits ∨
    resolve r = .error .binPt ∨ resolve r = .error .depthRange ∨
    resolve r = .error .terminalPrecision ∨ (∃ c, resolve r = .ok c) :=
  complete_configuration_partition r

example (r : RawConfig) (err : ResolutionError)
    (h : numericFault r = some err) : resolve r = .error err :=
  invalid_values_abort r err h

example (r : RawConfig) (ok : numericFault r = none)
    (h : r.vecLen ≤ 2) : resolve r = .error .depthRange :=
  short_vector_rejected r ok h

example (r : RawConfig) :
    (numericFault r = none ∧ depthFault r.vecLen = none) ↔
    3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧ 1 ≤ r.width ∧ r.width ≤ 4096 ∧
    0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width :=
  guards_iff r

example (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧ 1 ≤ r.width ∧ r.width ≤ 4096 ∧
    0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width ∧
    (c.exponent : Int) = r.vecLen ∧ (c.width : Int) = r.width ∧
    c.binaryPoint = r.binaryPoint ∧ c.arithmetic = r.arithmetic :=
  resolved_parameters r c h

example (r : RawConfig) :
    (∃ c, resolve r = .ok c) ↔ 3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧
      1 ≤ r.width ∧ r.width ≤ 4096 ∧ 0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width :=
  resolvable_iff r

example (c : Config) :
    (∃ r, resolve r = .ok c) ↔ 3 ≤ c.exponent ∧ c.exponent ≤ 53 ∧
      c.width ≤ 4096 ∧ 0 ≤ c.binaryPoint ∧ c.binaryPoint ≤ c.width :=
  every_resolved_configuration_represented c

example : initializerDefaultKeys = [] :=
  no_initializer_fallbacks

example :
    libraryDefaults = ⟨8, 64, 32, .signed⟩ ∧
    resolve libraryDefaults = .ok ⟨8, 64, by decide, 32, .signed⟩ :=
  mask_defaults_exact

example (r : RawConfig) (c : Config) (ok : resolve r = .ok c) :
    8 ≤ depth c ∧ depth c - 1 ≤ 9007199254740991 :=
  legal_depth_bounds r c ok

example (c : Config) (h : c.exponent = 0) :
    depth c = 1 :=
  zero_exponent_boundary c h

example (c : Config) (h : 0 < c.exponent) :
    2 ≤ depth c :=
  positive_exponent_depth c h

example (k : String) (v : Value) (tail : Args) :
    lookupArg ((k,v) :: tail) k = v ∧ lookupArg [] k = .nan :=
  lookup_first k v tail

example (k name : String) (v : Value) (tail : Args) (h : k ≠ name) :
    lookupArg ((k,v) :: tail) name = lookupArg tail name :=
  lookup_names_only k name v tail h

example (e a w b : Value) :
    callback e a w b = [("vec_len", e), ("arith_type", a), ("n_bits", w), ("bin_pt", b)] ∧
    readMask (callback e a w b) = ⟨e, a, w, b⟩ :=
  callback_order e a w b

example (cls : String) (n : Int) (s : String) (b : Bool) (ts : List KeyToken) :
    asInteger (.number cls n) = some n ∧ asInteger (.logical true) = some 1 ∧
    asInteger (.logical false) = some 0 ∧ asInteger (.text s) = none ∧
    asInteger .nan = none ∧ asInteger (.other b ts) = none :=
  scalar_classes cls n s b ts

example (m : Fields) :
    numericFault (raw m) = none ↔
    ∃ e w b, asInteger m.vec = some e ∧ asInteger m.bits = some w ∧
      asInteger m.point = some b ∧ 0 < e ∧ 0 < w ∧ w ≤ 4096 ∧ 0 ≤ b ∧ b ≤ w :=
  scalar_validation m

example :
    sourceParameters = [("vec_len","8"), ("arith_type","Signed"),
      ("n_bits","64"), ("bin_pt","32")] ∧
    defaultCallback = [("vec_len",.number "double" 8), ("arith_type",.text "Signed"),
      ("n_bits",.number "double" 64), ("bin_pt",.number "double" 32)] ∧
    raw (readMask defaultCallback) = libraryDefaults :=
  library_callback

example (xs : List String) :
    detect xs =
      if "delay_bram" ∈ xs ∧ "addr" ∈ xs ∧ "we" ∈ xs then some .addr
      else if "delay_bram" ∈ xs ∧ "valid" ∈ xs then some .simple
      else if "Dual Port RAM" ∈ xs ∧ "valid_in" ∈ xs ∧ "sync_out" ∈ xs then some .asyncRam
      else none :=
  graph_priority xs

example :
    required .addr = ["Constant","Adder","delay_bram","pulse_ext","Counter","Delay8","Mux"] ∧
    required .simple = ["Constant","Adder","delay_bram","pulse_ext","din","Mux"] ∧
    required .asyncRam = ["Constant","Adder","Dual Port RAM","Constant1","spect_cnt2","Delay","Mux"] :=
  graph_requirements

example (e : Int) :
    graphGuard .addr e = (if e ≤ 7 then some .vectorLength else none) ∧
    graphGuard .simple e = (if e ≤ 5 then some .vectorLength else none) ∧
    graphGuard .asyncRam e = (if e ≤ 2 ∨ 1024 ≤ e then some (.validation .depthRange)
      else if 53 < e then some (.validation .terminalPrecision) else none) :=
  graph_guard_exact e

example (mask : String) (xs : List String) (r : RawConfig) :
    preflight mask xs r =
    if mask = "simple_bram_vacc" then
      match numericFault r with
      | some fault => .error (.validation fault)
      | none => match detect xs with
        | none => .error .graph
        | some v => if ∀ name ∈ required v, name ∈ xs then
                      match graphGuard v r.vecLen with
                      | some err => .error err
                      | none => .ok v
                    else .error .graph
    else .error .maskType :=
  preflight_order mask xs r

example : detect libraryNames = some .asyncRam ∧
    (required .asyncRam).all libraryNames.contains = true :=
  library_graph

example (r : RawConfig) :
    preflight "simple_bram_vacc" libraryNames r = .ok .asyncRam ↔
    3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧ 1 ≤ r.width ∧ r.width ≤ 4096 ∧
      0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width :=
  async_preflight_iff r

example (ws : Args) (r : RawConfig) :
    ((bindings ws r).vec = true ↔ asInteger (lookupArg ws "vec_len") = some r.vecLen) ∧
    ((bindings ws r).bits = true ↔ asInteger (lookupArg ws "n_bits") = some r.width) ∧
    ((bindings ws r).point = true ↔ asInteger (lookupArg ws "bin_pt") = some r.binaryPoint) :=
  workspace_exact ws r

example (v : Variant) (args ws : Args) :
    stateKey v args ws =
      [("block_version",.number "double" 3), ("vacc_expr_version",.number "double" 4),
       ("vacc_variant",.text (match v with
         | .addr => "addr_bram_vacc" | .simple => "simple_bram_vacc" | .asyncRam => "vacc_async")),
       ("vec_len",lookupArg args "vec_len"), ("n_bits",lookupArg args "n_bits"),
       ("bin_pt",lookupArg args "bin_pt"), ("arith_type",lookupArg args "arith_type"),
       ("vec_len_mask_bound",.logical (asInteger (lookupArg ws "vec_len") == some (raw (readMask args)).vecLen)),
       ("n_bits_mask_bound",.logical (asInteger (lookupArg ws "n_bits") == some (raw (readMask args)).width)),
       ("bin_pt_mask_bound",.logical (asInteger (lookupArg ws "bin_pt") == some (raw (readMask args)).binaryPoint))]
      ++ args.filter (fun p => decide (p.1 ≠ "vec_len" ∧ p.1 ≠ "n_bits" ∧
        p.1 ≠ "bin_pt" ∧ p.1 ≠ "arith_type")) :=
  ordered_typed_key v args ws

example (m : Edit) :
    evalParam m = (if m.expression.isEmpty = true ∨ m.indexedEdit = false then
      some (.text m.expression) else m.resolved) :=
  edit_resolution m

example (v : Value) (m : Edit) :
    emptyCheck v m =
      if isEmptyValue v = true ∧ m.evaluated = true ∧ m.expression.isEmpty = false then
        match evalParam m with
        | none => some .evaluation
        | some r => if isEmptyValue r then none else some .unexpectedEmpty
      else none :=
  empty_check_order v m

example (s : String) (n : Int) (b : Bool) (ts : List KeyToken) :
    isEmptyValue (.text s) = s.isEmpty ∧ isEmptyValue (.other b ts) = b ∧
    isEmptyValue (.number s n) = false ∧ isEmptyValue .nan = false ∧
    isEmptyValue (.logical b) = false :=
  empty_classes s n b ts

example (edits : String → Edit) (k : String) (v : Value) (tail : Args) :
    checkEmpty edits [] = none ∧ checkEmpty edits ((k,v) :: tail) =
      match emptyCheck v (edits k) with
      | some err => some err
      | none => checkEmpty edits tail :=
  first_empty_error edits k v tail

example (hash : HashCell) (old : Option Cache) (key : Args) :
    sameState hash old key = true ↔
      ∃ c, old = some c ∧ asInteger c.version = some 3 ∧
        c.hash = some (hash key) ∧ c.row = some key :=
  same_state_iff hash old key

example (hash : HashCell) (key : Args) (cls : String) :
    sameState hash (some ⟨.number cls 3, some (hash key), some key⟩) key = true :=
  version_cross_class hash key cls

example (hash : HashCell) (key other : Args) (ver : Value)
    (h : other ≠ key) :
    sameState hash (some ⟨ver, some (hash key), some other⟩) key = false :=
  hash_collision_misses hash key other ver h

example (n : Int) (a b : String) (ha : a ≠ b)
    (s t : List Nat) (hs : s ≠ t) (p : String) :
    Value.number a n ≠ .number b n ∧
    Value.other false [.cell s,.leaf a [1,1] p] ≠ .other false [.cell t,.leaf a [1,1] p] ∧
    Value.other false [.cell s,.leaf a [1,1] p] ≠ .other false [.cell s,.leaf b [1,1] p] ∧
    Value.nan = .nan :=
  typed_keys_distinct n a b ha s t hs p

example (hash : HashCell) (lib : Bool) (key : Args) :
    (saveState hash lib key).persistent = true ∧
    (saveState hash lib key).cache =
      (if lib then none else some ⟨.number "double" 3, some (hash key), some key⟩) ∧
    (∀ k, (saveState hash lib key).parameter k =
       (key.reverse.find? (fun p => p.1 == k)).map Prod.snd) :=
  save_exact hash lib key

example (hash : HashCell) (key : Args) :
    sameState hash (saveState hash false key).cache key = true ∧
    sameState hash (saveState hash true key).cache key = false :=
  save_reuse hash key

example (a : Value) :
    popupTypes a = if a = .text "Signed" ∨ a = .text "Signed (2's comp)" ∨
      a = .text "Signed  (2's comp)" then
      (.text "Signed (2's comp)", .text "Signed  (2's comp)") else (a,a) :=
  popup_spellings a

example :
    adderEdges .asyncRam = [("Delay",1,"Adder",1), ("Mux",1,"Adder",2),
      ("Adder",1,"Dual Port RAM",2)] ∧
    adderEdges .simple = [("din",1,"Adder",1), ("Mux",1,"Adder",2),
      ("Adder",1,"delay_bram",1)] ∧
    adderEdges .addr = [("Delay8",1,"Adder",1), ("Mux",1,"Adder",2),
      ("Adder",1,"delay_bram",1)] :=
  adder_routes

example (d : Driver) (v : Variant) :
    intact d v = true ↔ d "Adder" 1 = some (dataChild v,0) ∧
      d "Adder" 2 = some ("Mux",0) ∧
      (if v = .asyncRam then d "Dual Port RAM" 2 else d "delay_bram" 1) = some ("Adder",0) :=
  wiring_iff d v

example (r : RawConfig) (a : Value) (b : Binding) :
    formatUpdates r a b =
    let w := Setting.numeric r.width (if b.bits then "double(n_bits)" else toString r.width)
    let p := Setting.numeric r.binaryPoint (if b.point then "double(bin_pt)" else toString r.binaryPoint)
    [("Constant",[("arith_type",.popup (popupTypes a).1),("n_bits",w),("bin_pt",p)]),
     ("Adder",[("arith_type",.popup (popupTypes a).2),("n_bits",w),("bin_pt",p)])] :=
  format_expressions r a b

example (e : Int) (b : Bool) :
    lengthUpdates .asyncRam e b =
      let d : Int := 2 ^ e.toNat
      let width := Setting.numeric e (if b then "double(vec_len)" else toString e)
      [("Dual Port RAM", [("depth", .numeric d (if b then "2^double(vec_len)" else toString d))]),
       ("Constant1", [("const", .numeric (d-1)
           (if b then "2^double(vec_len) - 1" else toString (d-1))), ("n_bits",width)]),
       ("spect_cnt2", [("n_bits",width)])] :=
  async_expressions e b

example (e : Int) (b : Bool) :
    let w := Setting.numeric e (if b then "double(vec_len)" else toString e)
    let n := (e.toNat-1).log2 + 1
    lengthUpdates .simple e b =
      [("delay_bram",[("DelayLen",.numeric (e-2) (if b then "double(vec_len) - 2" else toString (e-2)))]),
       ("pulse_ext",[("pulse_len",w)])] ∧
    lengthUpdates .addr e b =
      [("delay_bram",[("DelayLen",.numeric (e-4) (if b then "double(vec_len) - 4" else toString (e-4)))]),
       ("pulse_ext",[("pulse_len",w)]),
       ("Counter",[("n_bits",.numeric n (if b then "nextpow2(double(vec_len))" else toString (n : Int)))])] :=
  ring_expressions e b

example (f : Dialog) (n : Int) (expr : String) :
    fieldMatches f (.numeric n expr) = true ↔
      (f.subsystemMaskField = false ∨
       (f.evaluated = true ∧ f.workspace = some (.number "double" n))) ∧
      f.resolved = some (.number "double" n) :=
  child_numeric_iff f n expr

example (f : Dialog) (s : Value) :
    fieldMatches f (.popup s) = true ↔ f.literal = s :=
  child_popup_iff f s

example (d : Drawing) (u : Update) :
    blockMatches d u = true ↔ d.active u.1 = true ∧
      ∀ p ∈ u.2, ∃ f, d.field u.1 p.1 = some f ∧ fieldMatches f p.2 = true :=
  block_matches_iff d u

example (v : Variant) (args ws : Args) :
    let r := raw (readMask args)
    plan v args ws = ⟨v, stateKey v args ws, formatUpdates r (lookupArg args "arith_type")
      (bindings ws r), lengthUpdates v r.vecLen (bindings ws r).vec⟩ :=
  plan_exact v args ws

example (d : Drawing) (p : Plan) :
    drawingMatches d p = true ↔ intact d.driver p.variant = true ∧
    (∀ u ∈ p.formats, blockMatches d u = true) ∧ (∀ u ∈ p.lengths, blockMatches d u = true) :=
  drawing_matches_iff d p

example (f : Dialog) (linked : Bool) (n : Int) (expr : String) :
    bindingRepair none linked n expr = .skip ∧
    bindingRepair (some f) linked n expr =
      if f.subsystemMaskField then
        if f.evaluated then
          if f.literal = .text expr ∧ f.workspace ≠ some (.number "double" n) then .refresh else .skip
        else if linked then .enableAndDetach else .enable
      else .skip :=
  binding_repair_cases f linked n expr

example (f : Dialog) (s : String) :
    refreshExpression f s = (if f.literal = .text s then "(" ++ s ++ ")" else s) :=
  parenthesized_refresh f s

example (args : Args) :
    munge true args = [] ∧
    munge false args = .detach :: (match getVar args "munge" with
      | some (.text "dumbdown") => [.dumbdown]
      | some (.text "unmask") => [.unmask]
      | _ => []) :=
  munge_cases args

example (e : Edge) (ok : Bool) (o : PortEdit) :
    connect e ok o =
      let start := if o.stub then [Action.dropInput e, .add e] else [.add e]
      if ok then ([], true)
      else if o.portsExist then
        if o.firstAdd then (start,true)
        else if o.danglingOutput then (start ++ [.dropOutput e,.add e], o.retryAdd)
        else (start,false)
      else ([],false) :=
  connect_cases e ok o

example (d : Driver) (ops : Edge → PortEdit) (e : Edge) (es : List Edge) :
    connectAll d ops [] = ([],true) ∧
    connectAll d ops (e :: es) =
      let a := connect e (connected d e) (ops e)
      if a.2 then (a.1 ++ (connectAll d ops es).1, (connectAll d ops es).2)
      else (a.1,false) :=
  connect_in_order d ops e es

example (ctx : Context) (child field : String) (n : Int) (expr : String) :
    restore ctx (child, [(field,.numeric n expr)]) =
    match ctx.before.field child field with
    | none => []
    | some f =>
      let mode := bindingRepair (some f) (ctx.linked child) n expr
      if mode = .skip then [] else [.restore child field mode (refreshExpression f expr)] :=
  restore_singleton ctx child field n expr

example (ctx : Context) (args : Args) (p : Plan) :
    adjustments ctx args p =
      munge ctx.library args ++
      ((managed p.variant).filter (fun k => !ctx.before.active k)).map Action.uncomment ++
      (if p.variant = .asyncRam then [] else (p.lengths.take 2).flatMap (restore ctx)) ++
      (p.lengths ++ p.formats).map .set :=
  adjustment_order ctx args p

example (ctx : Context) (args : Args) (p : Plan) :
    redraw ctx args p =
      if ctx.library = false ∧ getVar args "munge" = none then .failure .invalidDefaults [.detach]
      else
      let w := connectAll ctx.before.driver ctx.ports (adderEdges p.variant)
      let trace := adjustments ctx args p ++ w.1
      if w.2 = true ∧ intact ctx.after.driver p.variant = true then
        if p.variant = .asyncRam ∨ (∀ u ∈ p.lengths.take 2, blockMatches ctx.after u = true) then
          .written p.variant trace (saveState ctx.hash ctx.library p.key)
        else .failure .numericBinding trace
      else .failure .graph trace :=
  redraw_postconditions ctx args p

example (ctx : Context) (a : Args) (err : Failure)
    (h : preflight ctx.mask ctx.names (raw (readMask a)) = .error err) :
    initializationPlan ctx a = .failure err [] :=
  validation_before_cache ctx a err h

example (ctx : Context) (a : Args) (h : ctx.mask ≠ "simple_bram_vacc") :
    initializationPlan ctx a = .failure .maskType [] :=
  mask_mismatch_stops ctx a h

example (ctx : Context) (a : Args) (e : ResolutionError)
    (mask : ctx.mask = "simple_bram_vacc") (bad : numericFault (raw (readMask a)) = some e) :
    initializationPlan ctx a = .failure (.validation e) [] :=
  invalid_mask_aborts ctx a e mask bad

example (ctx : Context) (a : Args) (e : ResolutionError)
    (mask : ctx.mask = "simple_bram_vacc") (names : detect ctx.names = some .asyncRam)
    (children : (required .asyncRam).all ctx.names.contains = true)
    (ok : numericFault (raw (readMask a)) = none)
    (bad : depthFault (raw (readMask a)).vecLen = some e) :
    initializationPlan ctx a = .failure (.validation e) [] :=
  invalid_depth_aborts ctx a e mask names children ok bad

example (ctx : Context) (a : Args) (v : Variant)
    (h : preflight ctx.mask ctx.names (raw (readMask a)) = .ok v) :
    initializationPlan ctx a = runPlan ctx a (plan v a ctx.ws) :=
  accepted_plan ctx a v h

example (ctx : Context) (a : Args) (p : Plan) :
    runPlan ctx a p =
    match checkEmpty ctx.edits p.key with
    | some err => .failure err []
    | none =>
      if sameState ctx.hash ctx.cache p.key = true ∧ intact ctx.before.driver p.variant = true ∧
        (∀ u ∈ p.formats, blockMatches ctx.before u = true) ∧
        (∀ u ∈ p.lengths, blockMatches ctx.before u = true) then .reused p.variant
      else redraw ctx a p :=
  cache_decision ctx a p

example (ctx : Context) (a : Args) (p : Plan) :
    runPlan ctx a p = .reused p.variant ↔
      checkEmpty ctx.edits p.key = none ∧ sameState ctx.hash ctx.cache p.key = true ∧
      drawingMatches ctx.before p = true :=
  reuse_iff ctx a p

example (r : RawConfig) (i : Nat → Input) :
    preflight "simple_bram_vacc" libraryNames r = .ok .asyncRam ↔
      ∃ c, resolve r = .ok c ∧ 8 ≤ depth c ∧ FullContract c i :=
  async_contract r i

example (input : Nat → ControlInput) (s t : Nat) (h : s ≤ t) :
    epochCount input t + s ≤ epochCount input s + t :=
  epoch_growth_bound input s t h

example (r : RawConfig) (c : Config) (h : resolve r = .ok c)
    (input : Nat → ControlInput) (e f : Nat) (order : e < f)
    (advance : epochCount input (e+1) < epochCount input (f+1))
    (same : (controlRun c input (e+1)).counter = (controlRun c input (f+1)).counter) :
    e + depth c ≤ f ∧ e + 6 < f + 1 :=
  natural_wrap_after_commit r c h input e f order advance same

example (e w b : Int) (a : ArithmeticMode) :
    raw (readMask (callback (dbl e) (if a = .signed then .text "Signed" else .text "Unsigned")
      (dbl w) (dbl b))) = ⟨e,w,b,a⟩ :=
  callback_parameters e w b a

example (ctx : Context) (a : Args)
    (mask : ctx.mask = "simple_bram_vacc") (names : ctx.names = libraryNames)
    (valid : ∃ c, resolve (raw (readMask a)) = .ok c) :
    initializationPlan ctx a = runPlan ctx a (plan .asyncRam a ctx.ws) :=
  legal_callback_runs ctx a mask names valid

example (ctx : Context) (a : Args)
    (mask : ctx.mask = "simple_bram_vacc") (names : ctx.names = libraryNames)
    (valid : numericFault (raw (readMask a)) = none)
    (short : (raw (readMask a)).vecLen ≤ 2) :
    initializationPlan ctx a = .failure (.validation .depthRange) [] :=
  short_callback_aborts ctx a mask names valid short

example (a ws : Args) (c : Config) (h : resolve (raw (readMask a)) = .ok c) :
    let p := plan .asyncRam a ws
    let b := bindings ws (raw (readMask a))
    p.lengths =
     [("Dual Port RAM",[("depth",numberExpr b.vec (depth c) "2^double(vec_len)")]),
      ("Constant1",[("const",numberExpr b.vec ((depth c : Int)-1) "2^double(vec_len) - 1"),
        ("n_bits",numberExpr b.vec c.exponent "double(vec_len)")]),
      ("spect_cnt2",[("n_bits",numberExpr b.vec c.exponent "double(vec_len)")])] ∧
    p.formats = formatUpdates ⟨c.exponent,c.width,c.binaryPoint,c.arithmetic⟩
      (lookupArg a "arith_type") b :=
  resolved_drawing a ws c h

example (r : RawConfig) (err : ResolutionError)
    (numeric : numericFault r = none) (bad : depthFault r.vecLen = some err) :
    resolve r = .error err :=
  resolution_depth_error r err numeric bad

example :
    managed .asyncRam = ["Constant","Adder","Dual Port RAM","Constant1","spect_cnt2"] ∧
    managed .addr = ["Constant","Adder","delay_bram","pulse_ext","Counter"] ∧
    managed .simple = ["Constant","Adder","delay_bram","pulse_ext"] :=
  managed_order

example :
    initializationPlan (defaultContext none) defaultCallback =
      .written .asyncRam
        [.detach,
         .set ("Dual Port RAM",[("depth",.numeric 256 "2^double(vec_len)")]),
         .set ("Constant1",[("const",.numeric 255 "2^double(vec_len) - 1"),
           ("n_bits",.numeric 8 "double(vec_len)")]),
         .set ("spect_cnt2",[("n_bits",.numeric 8 "double(vec_len)")]),
         .set ("Constant",[("arith_type",.popup (.text "Signed (2's comp)")),
           ("n_bits",.numeric 64 "double(n_bits)"),("bin_pt",.numeric 32 "double(bin_pt)")]),
         .set ("Adder",[("arith_type",.popup (.text "Signed  (2's comp)")),
           ("n_bits",.numeric 64 "double(n_bits)"),("bin_pt",.numeric 32 "double(bin_pt)")])]
        (saveState (fun _ => 17) false defaultKey) :=
  default_first_draw

example :
    initializationPlan (defaultContext (some ⟨.number "uint8" 3, some 17, some defaultKey⟩))
      defaultCallback = .reused .asyncRam :=
  default_reuse

example :
    let args := callback (.number "uint8" 8) (.text "Signed") (dbl 64) (dbl 32)
    let ctx := defaultContext (some ⟨dbl 3, some 17, some defaultKey⟩)
    initializationPlan ctx args = redraw ctx args (plan .asyncRam args defaultCallback) :=
  class_change_rebuilds

example :
    let d := { defaultDrawing with driver := fun _ _ => none }
    let ctx := { defaultContext (some ⟨dbl 3, some 17, some defaultKey⟩) with
      before := d, ports := fun _ => ⟨true,true,false,false,false⟩ }
    initializationPlan ctx defaultCallback = .failure .graph
      (adjustments ctx defaultCallback (plan .asyncRam defaultCallback defaultCallback) ++
        [.dropInput ("Delay",1,"Adder",1),.add ("Delay",1,"Adder",1)]) :=
  async_repair_failure

example : sourceNodes.length = 27 ∧ sourceWires.length = 34 := by
  rw [complete_graph.1, complete_graph.2]
  exact ⟨rfl,rfl⟩

example :
    resolve ⟨6, 8, 0, .unsigned⟩ = .ok accumulationConfig :=
  accumulating_configuration_accepted

example :
    resolve ⟨1, 8, 0, .unsigned⟩ = .error .depthRange ∧
    lookupEvents (ledgerRun smallHazardConfig shortVectorInput 6).writes 0 = [0] ∧
      lookupEvents (ledgerRun smallHazardConfig shortVectorInput 8).writes 0 = [2] ∧
      (run smallHazardConfig shortVectorInput 8).memory 0 = BitVec.ofInt 8 5 :=
  excluded_two_lane_overwrite

example :
    sourceNodeSettings.length = 279 ∧
    sourceNodeSettings[6]? = some (1216, "arith_type", "Signed  (2's comp)") ∧
    sourceNodeSettings[38]? = some (1218, "const", "(2^vec_len)-1") ∧
    sourceNodeSettings[167]? = some (1228, "latency", "3") ∧
    sourceNodeSettings[169]? = some (1228, "write_mode_B", "Read After Write") := by
  rw [source_all_settings]
  decide +kernel

example : sourceInputs = ["din", "valid_in", "new_acc"] ∧
    sourceOutputs = ["dout", "valid_out", "sync_out"] :=
  source_interface

example : sourceNodes.length = 27 ∧ sourceWires.length = 34 ∧
    (1228, 2, 1237, 1) ∈ sourceWires ∧ (1228, 2, 1233, 2) ∈ sourceWires ∧
    (1219, 1, 1233, 3) ∈ sourceWires ∧ (1233, 1, 1216, 2) ∈ sourceWires :=
  source_topology

example : sourceLatencies = [(1216, 1),
    (1221, 4),
    (1222, 4),
    (1223, 5),
    (1224, 3),
    (1225, 1),
    (1226, 1),
    (1227, 4),
    (1228, 3),
    (1229, 0),
    (1230, 0),
    (1231, 0),
    (1232, 3),
    (1233, 0),
    (1234, 0)] :=
  source_timing

example : sourceAdderFormat = ("n_bits", "bin_pt", "Truncate", "Wrap") ∧
    sourceMemoryModes = ("Read After Write", "Read After Write", 3) ∧
    (1219, "arith_type", "Signed (2's comp)") ∈ sourceNodeSettings ∧
    (1219, "n_bits", "16") ∈ sourceNodeSettings ∧
    (1219, "bin_pt", "0") ∈ sourceNodeSettings :=
  source_arithmetic_settings

example :
    sourceParameters = [("vec_len","8"), ("arith_type","Signed"),
      ("n_bits","64"), ("bin_pt","32")] :=
  source_mask_parameters

example (a : Args) (name : String) :
    firstPair name (asPairs a) = (a.find? (fun p => p.1 == name)).map Prod.snd :=
  direct_search a name

example (a : Args) (name : String) (value : Value)
    (h : (a.find? (fun p => p.1 == name)).map Prod.snd = some value) :
    getVar a name = some value :=
  get_var_direct a name value h

example (a : Args) (name : String) :
    searchDefaults name (asPairs a) =
    match firstPair "defaults" (asPairs a) with
    | none => some .nan
    | some (.cell _ nested) =>
      match firstPair name nested with
      | some value => some value
      | none => searchDefaults name nested
    | _ => none :=
  defaults_search a name

example (a : Args) (name : String)
    (h : firstPair name (asPairs a) = none)
    (hd : firstPair "defaults" (asPairs a) = none) :
    getVar a name = some .nan :=
  get_var_missing a name h hd

example (a nested : Args) (name : String) (shape : List Nat)
    (absent : firstPair name (asPairs a) = none)
    (cell : firstPair "defaults" (asPairs a) = some (.cell shape (asPairs nested))) :
    getVar a name = getVar nested name :=
  get_var_nested a nested name shape absent cell

example (a : Args) :
    isEmptyValue (defaultsCell a) = a.isEmpty ∧ asInteger (defaultsCell a) = none :=
  defaults_cell_properties a

example (a : Args) (name : String) (h : name ≠ "defaults") :
    maskArg a name = lookupArg a name :=
  mask_argument_direct a name h

example (args : Args) :
    readMask args =
  ⟨lookupArg args "vec_len", lookupArg args "arith_type",
    lookupArg args "n_bits", lookupArg args "bin_pt"⟩ :=
  mask_lookup_order args

example :
    let a := defaultCallback ++ [("defaults", defaultsCell [("munge", .text "unmask")])]
    raw (readMask a) = libraryDefaults ∧
    preflight "simple_bram_vacc" libraryNames (raw (readMask a)) = .ok .asyncRam ∧
    munge false a = [.detach, .unmask] ∧
    (effectsOf (initializationPlan (defaultContext none) a)).take 2 = [.detach, .unmask] ∧
    (effectsOf (initializationPlan (defaultContext none)
      (a ++ [("munge", .text "dumbdown")]))).take 2 = [.detach, .dumbdown] ∧
    munge false (("munge", .nan) :: a) = [.detach] :=
  nested_munge_regression

example :
    let d := defaultsCell [("munge", .text "unmask"), ("vec_len", dbl 4)]
    let a := [("defaults", defaultsCell [("defaults", d)]), ("defaults", defaultsCell [])]
    getVar a "vec_len" = some (dbl 4) ∧ (readMask a).vec = .nan ∧
    munge false a = [.detach, .unmask] ∧
    munge false (("defaults", defaultsCell []) :: a) = [.detach] ∧
    munge false (("munge", .text "dumbdown") :: ("munge", .text "unmask") :: a) =
      [.detach, .dumbdown] :=
  recursive_defaults_regression

example :
    let a := defaultCallback ++ [("defaults", dbl 1)]
    initializationPlan (defaultContext none) a = .failure .invalidDefaults [.detach] ∧
    munge true a = [] ∧
    munge false (a ++ [("munge", .text "unmask")]) = [.detach, .unmask] :=
  invalid_defaults_regression

end Casper.VaccAsync.Client
