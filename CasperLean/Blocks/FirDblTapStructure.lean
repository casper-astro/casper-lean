/-
  Exact named topology of the pinned fir_dbl_tap initializer. The adjacency-driven
  `nodeStep` reconstructs every node from its actual source-wire predecessors;
  `nodeExpr_composition` and `source_public_execution` connect that graph to the
  expression interpreter used by the public contract.
-/
import CasperLean.Blocks.FirDblTap

namespace Casper.FirDblTap

inductive SourceNode
  | a | b | c | d | register0 | register1 | register2 | coefficient | register3
  | addSub0 | mult0 | addSub1 | mult1 | a_out | b_out | c_out | d_out | real | imag
  deriving DecidableEq, Repr

def sourceNodeName : SourceNode → String
  | .a => "a" | .b => "b" | .c => "c" | .d => "d"
  | .register0 => "Register0" | .register1 => "Register1"
  | .register2 => "Register2" | .register3 => "Register3"
  | .coefficient => "coefficient"
  | .addSub0 => "AddSub0" | .addSub1 => "AddSub1"
  | .mult0 => "Mult0" | .mult1 => "Mult1"
  | .a_out => "a_out" | .b_out => "b_out" | .c_out => "c_out" | .d_out => "d_out"
  | .real => "real" | .imag => "imag"

/-- The common graph in declaration order, contracting the coefficient subgraph, including every public input/output sink. -/
def sourceNodes : List SourceNode :=
  [.a, .b, .c, .d, .register0, .register1, .register2, .coefficient, .register3,
   .addSub0, .mult0, .addSub1, .mult1, .a_out, .b_out, .c_out, .d_out, .real, .imag]

structure SourceWire where
  source : SourceNode
  sourcePort : Nat
  target : SourceNode
  targetPort : Nat
  deriving DecidableEq, Repr

/-- The eighteen outer `add_line` calls, in the pinned initializer's order. -/
def sourceWires : List SourceWire :=
  [⟨.d, 1, .addSub1, 2⟩, ⟨.d, 1, .register3, 1⟩,
   ⟨.c, 1, .addSub0, 2⟩, ⟨.c, 1, .register2, 1⟩,
   ⟨.b, 1, .addSub1, 1⟩, ⟨.b, 1, .register1, 1⟩,
   ⟨.a, 1, .addSub0, 1⟩, ⟨.a, 1, .register0, 1⟩,
   ⟨.register0, 1, .a_out, 1⟩, ⟨.register1, 1, .b_out, 1⟩,
   ⟨.register2, 1, .c_out, 1⟩, ⟨.coefficient, 1, .mult0, 1⟩,
   ⟨.coefficient, 1, .mult1, 1⟩, ⟨.register3, 1, .d_out, 1⟩,
   ⟨.addSub0, 1, .mult0, 2⟩, ⟨.mult0, 1, .real, 1⟩,
   ⟨.addSub1, 1, .mult1, 2⟩, ⟨.mult1, 1, .imag, 1⟩]

def sourceDriver (node : SourceNode) (port : Nat) : Option SourceNode :=
  ((sourceWires.find? (fun wire => wire.target == node && wire.targetPort == port)).map
    SourceWire.source)

def addNodeExpr (cfg : Config) (p : PairLane) : Expr :=
  .pipe cfg.addLatency (.add (cfg.resolution.subtract p)
    (addPrecision cfg.resolution p) (.input (pairLeft p)) (.input (pairRight p)))

/-- Each named node's output expression, including the source output sinks. -/
def nodeExpr (cfg : Config) : SourceNode → Expr
  | .a => .input .a | .b => .input .b | .c => .input .c | .d => .input .d
  | .coefficient => .constant (coeff cfg)
  | .register0 | .a_out => .pipe 1 (.input .a)
  | .register1 | .b_out => .pipe 1 (.input .b)
  | .register2 | .c_out => .pipe 1 (.input .c)
  | .register3 | .d_out => .pipe 1 (.input .d)
  | .addSub0 => addNodeExpr cfg .real
  | .addSub1 => addNodeExpr cfg .imag
  | .mult0 | .real => pairExpr cfg .real
  | .mult1 | .imag => pairExpr cfg .imag

/-- Reconstruct a primitive solely through the declared source-wire drivers. -/
def nodeStep (cfg : Config) (node : SourceNode) (upstream : SourceNode → Expr) :
    Option Expr :=
  let input := fun port => (sourceDriver node port).map upstream
  match node with
  | .a => some (.input .a) | .b => some (.input .b)
  | .c => some (.input .c) | .d => some (.input .d)
  | .coefficient => some (.constant (coeff cfg))
  | .register0 | .register1 | .register2 | .register3 =>
      (input 1).map (.pipe 1)
  | .addSub0 => do
      let left ← input 1
      let right ← input 2
      pure (.pipe cfg.addLatency (.add (cfg.resolution.subtract .real)
        (addPrecision cfg.resolution .real) left right))
  | .addSub1 => do
      let left ← input 1
      let right ← input 2
      pure (.pipe cfg.addLatency (.add (cfg.resolution.subtract .imag)
        (addPrecision cfg.resolution .imag) left right))
  | .mult0 => do
      let left ← input 1
      let right ← input 2
      pure (.pipe cfg.multLatency (.mul (multPrecision cfg.resolution .real) left right))
  | .mult1 => do
      let left ← input 1
      let right ← input 2
      pure (.pipe cfg.multLatency (.mul (multPrecision cfg.resolution .imag) left right))
  | .a_out | .b_out | .c_out | .d_out | .real | .imag => input 1

theorem source_graph_size : sourceNodes.length = 19 ∧ sourceWires.length = 18 := by decide

theorem source_nodes_unique : sourceNodes.Nodup := by decide

theorem source_single_output_pins : sourceWires.all (fun wire => wire.sourcePort == 1) = true := by
  decide

/-- Every named node is exactly its source primitive applied to its wired children. -/
theorem nodeExpr_composition (cfg : Config) (node : SourceNode) :
    nodeStep cfg node (nodeExpr cfg) = some (nodeExpr cfg node) := by
  cases node <;> rfl

def outputNode : Port → SourceNode
  | .a_out => .a_out | .b_out => .b_out | .c_out => .c_out | .d_out => .d_out
  | .real => .real | .imag => .imag

theorem source_public_circuit (cfg : Config) (port : Port) :
    nodeExpr cfg (outputNode port) = circuit cfg port := by
  cases port <;> rfl

/-- The topology model exposes exactly the same execution as the public entry point. -/
theorem source_public_execution (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) :
    eval inputs (nodeExpr cfg (outputNode port)) t = execute cfg inputs port t := by
  rw [source_public_circuit]
  rfl

/-- Composition and the independent contract meet at each public source output. -/
theorem source_public_contract (cfg : Config) (inputs : Inputs) (port : Port) (t : Nat) :
    eval inputs (nodeExpr cfg (outputNode port)) t = specification cfg inputs port t := by
  rw [source_public_execution, complete_contract]

theorem source_user_add_format (r : Resolution) (p : PairLane) (q : Quant) (o : Overflow)
    (h : r.addMode p = .user q o) :
    addPrecision r p = .user ⟨18, true, 16⟩ q o := by
  simp [addPrecision, h]

theorem source_user_mult_format (r : Resolution) (p : PairLane) (q : Quant) (o : Overflow)
    (h : r.multMode p = .user q o) :
    multPrecision r p = .user ⟨18, r.multSigned p, 17⟩ q o := by
  simp [multPrecision, h]

theorem source_coefficient_settings (cfg : Config) :
    (coeffFormat cfg).width = cfg.coeffWidth ∧
    (coeffFormat cfg).bp = cfg.coeffBinPt ∧
    (coeffFormat cfg).signed = cfg.resolution.coefficientSigned ∧
    coeff cfg = coefficient (coeffFormat cfg) cfg.resolution.coefficientQuant
      cfg.resolution.coefficientOverflow cfg.factor := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem no_public_controls :
    ¬ "reset" ∈ inputPorts ∧ ¬ "enable" ∈ inputPorts ∧
    ¬ "sync" ∈ inputPorts ∧ ¬ "ready" ∈ inputPorts ∧ ¬ "valid" ∈ outputPorts := by
  decide

/-- The exact source text; IEEE/MATLAB parsing is deliberately not asserted here. -/
def maskDefaultFactorText : String := "0.073384000000000004781952611665474"

/-- The default empty branch holds for any result of evaluating the factor text. -/
def maskDefaultRaw (evaluatedFactor : Factor) : Raw :=
  ⟨evaluatedFactor, 1, 2, 0, 17⟩

/-- Width zero clears the graph but preserves the evaluated factor in the raw mask. -/
theorem mask_default_raw (factor : Factor) :
    maskDefaultRaw factor = ⟨factor, 1, 2, 0, 17⟩ := rfl

theorem mask_defaults (factor : Factor) :
    maskDefaultFactorText = "0.073384000000000004781952611665474" ∧
    (maskDefaultRaw factor).addLatency = 1 ∧ (maskDefaultRaw factor).multLatency = 2 ∧
    (maskDefaultRaw factor).coeffWidth = 0 ∧ (maskDefaultRaw factor).coeffBinPt = 17 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem mask_default_empty (factor : Factor) (r : Resolution) :
    resolve (maskDefaultRaw factor) r = .empty := by
  exact resolve_zero_priority _ _ rfl

/-- Width-zero clearing precedes all represented invalid child settings. -/
theorem empty_before_invalid_children (r : Resolution) :
    resolve ⟨⟨1, 0⟩, -1, -2, 0, -17⟩ r = .empty := by
  exact resolve_zero_priority _ _ rfl

/-- Productive configuration classes have positive widths, arbitrary signed binary
    points, and independently arbitrary natural addition/multiplication latencies. -/
theorem supported_configuration_witness (factor : Factor) (width : Nat) (bp : Int)
    (addLatency multLatency : Nat) (r : Resolution)
    (hw : 0 < width) (hd : factor.den ≠ 0) :
    resolve ⟨factor, addLatency, multLatency, width, bp⟩ r =
      .built ⟨factor, width, bp, addLatency, multLatency, r⟩ := by
  simpa using resolve_supported ⟨factor, addLatency, multLatency, width, bp⟩ r
    (by change (0 : Int) < width; omega)
    (by change (0 : Int) ≤ addLatency; omega)
    (by change (0 : Int) ≤ multLatency; omega) hd

theorem pair_lanes_distinct (p : PairLane) : pairLeft p ≠ pairRight p := by
  cases p <;> decide

theorem arithmetic_two_lane_identity (cfg : Config) (inputs : Inputs) (p : PairLane)
    (t : Nat) (tok : Token) (h : eval inputs (pairExpr cfg p) t = some tok) :
    tok.origins.map Event.lane = [pairLeft p, pairRight p] ∧
      pairLeft p ≠ pairRight p := by
  obtain ⟨_, horigins⟩ := arithmetic_origins cfg inputs p t tok h
  rw [horigins]
  exact ⟨rfl, pair_lanes_distinct p⟩

/-- Two delivered tokens cannot have identical event identities at different clocks. -/
theorem arithmetic_no_duplication (cfg : Config) (inputs : Inputs) (p : PairLane)
    (t₁ t₂ : Nat) (tok₁ tok₂ : Token)
    (h₁ : eval inputs (pairExpr cfg p) t₁ = some tok₁)
    (h₂ : eval inputs (pairExpr cfg p) t₂ = some tok₂)
    (sameOrigins : tok₁.origins = tok₂.origins) : t₁ = t₂ := by
  obtain ⟨hl₁, ho₁⟩ := arithmetic_origins cfg inputs p t₁ tok₁ h₁
  obtain ⟨hl₂, ho₂⟩ := arithmetic_origins cfg inputs p t₂ tok₂ h₂
  rw [ho₁, ho₂] at sameOrigins
  have hc : t₁ - totalLatency cfg = t₂ - totalLatency cfg := by
    simpa using congrArg (fun events : List Event => (events.map Event.clock).head?) sameOrigins
  omega

theorem arithmetic_source_clock (cfg : Config) (inputs : Inputs) (p : PairLane)
    (t n : Nat) (tok : Token) (h : eval inputs (pairExpr cfg p) t = some tok)
    (horigins : tok.origins = [⟨pairLeft p, n⟩, ⟨pairRight p, n⟩]) :
    t = n + totalLatency cfg := by
  obtain ⟨hl, ho⟩ := arithmetic_origins cfg inputs p t tok h
  rw [ho] at horigins
  have hc : t - totalLatency cfg = n := by
    simpa using congrArg (fun events : List Event => (events.map Event.clock).head?) horigins
  omega

theorem arithmetic_order (cfg : Config) (inputs : Inputs) (p : PairLane)
    (t₁ t₂ n₁ n₂ : Nat) (tok₁ tok₂ : Token)
    (h₁ : eval inputs (pairExpr cfg p) t₁ = some tok₁)
    (h₂ : eval inputs (pairExpr cfg p) t₂ = some tok₂)
    (ho₁ : tok₁.origins = [⟨pairLeft p, n₁⟩, ⟨pairRight p, n₁⟩])
    (ho₂ : tok₂.origins = [⟨pairLeft p, n₂⟩, ⟨pairRight p, n₂⟩]) :
    (t₁ < t₂ ↔ n₁ < n₂) := by
  have e₁ := arithmetic_source_clock cfg inputs p t₁ n₁ tok₁ h₁ ho₁
  have e₂ := arithmetic_source_clock cfg inputs p t₂ n₂ tok₂ h₂ ho₂
  omega

/-- Both adders read the named add setting. Both multipliers read the
    independent multiply setting. The two lanes have distinct operands. -/
theorem fixed_latency_stages (c : Config) :
    totalLatency c = c.addLatency + c.multLatency ∧
    nodeExpr c .addSub0 = .pipe c.addLatency (.add (c.resolution.subtract .real)
      (addPrecision c.resolution .real) (.input .a) (.input .c)) ∧
    nodeExpr c .addSub1 = .pipe c.addLatency (.add (c.resolution.subtract .imag)
      (addPrecision c.resolution .imag) (.input .b) (.input .d)) ∧
    nodeExpr c .mult0 = .pipe c.multLatency (.mul (multPrecision c.resolution .real)
      (.constant (coeff c)) (nodeExpr c .addSub0)) ∧
    nodeExpr c .mult1 = .pipe c.multLatency (.mul (multPrecision c.resolution .imag)
      (.constant (coeff c)) (nodeExpr c .addSub1)) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fixed_register_paths (c : Config) :
    circuit c .a_out = .pipe 1 (.input .a) ∧ circuit c .b_out = .pipe 1 (.input .b) ∧
    circuit c .c_out = .pipe 1 (.input .c) ∧ circuit c .d_out = .pipe 1 (.input .d) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem full_modes (r : Resolution) (p : PairLane) :
    (r.addMode p = .full → addPrecision r p = .full) ∧
    (r.multMode p = .full → multPrecision r p = .full) := by
  constructor <;> intro h
  · simp [addPrecision, h]
  · simp [multPrecision, h]

/-- SLX contains the root launcher and forwarding entry. The *generated*
    downconverter mask supplies the fields, with no saved tap subsystem. -/
structure Catalog where
  oldPath : String
  target : String
  launcher : String
  openFcn : String
  dataTypeOverride : String
  savedTap : Bool
  maskType : String
  selfModifiable : Bool
  variables : String
  values : String
  edits : List String
  enabled : List Bool
  visible : List Bool
  callbacks : List String
  display : Option String

def catalog : Catalog :=
  ⟨"casper_library/Downconverter/fir_dbl_tap", "casper_library_downconverter/fir_dbl_tap",
   "casper_library_downconverter_initialize", "casper_library_downconverter",
   "UseLocalSettings", false, "fir_dbl_tap", true,
   "factor=@1;add_latency=@2;mult_latency=@3;coeff_bit_width=@4;coeff_bin_pt=@5;",
   maskDefaultFactorText ++ "|1|2|0|17", List.replicate 5 "edit",
   List.replicate 5 true, List.replicate 5 true, List.replicate 5 "", none⟩

theorem generated_mask_contract :
    catalog = ⟨"casper_library/Downconverter/fir_dbl_tap", "casper_library_downconverter/fir_dbl_tap",
      "casper_library_downconverter_initialize", "casper_library_downconverter",
      "UseLocalSettings", false, "fir_dbl_tap", true,
      "factor=@1;add_latency=@2;mult_latency=@3;coeff_bit_width=@4;coeff_bin_pt=@5;",
      "0.073384000000000004781952611665474|1|2|0|17", ["edit","edit","edit","edit","edit"],
      [true,true,true,true,true], [true,true,true,true,true], ["","","","",""], none⟩ := rfl

/- Expand the coefficient vertex of the common expression graph at draw time.
   Rectangles are [left top right bottom]. Signed format parameters are the
   two mask expressions coeff_bit_width and coeff_bin_pt throughout. -/
inductive Primitive
  | input (port : Nat) | output (port : Nat) | reg
  | add (latency : String) (bits bp : Nat) (signed behavioral rpm : Bool)
  | mult (latency : String) (bits bp : Nat) (behavioral rpm : Bool) (placement : String)
  | signedConstant (expr : String) (explicitPeriod : Bool)
  | unsignedConstant (value : Int) (bits bp : Nat) (explicitPeriod : Bool)
  | concat (inputs : Nat) | reinterpret (signed : Bool) (bp : Int)
  | convert (signed : Bool) (quant : Quant) (overflow : Overflow) (delay : Nat)

abbrev Placed := String × Primitive × List Nat
abbrev Link := String × Nat × String × Nat

def placement : SourceNode → Primitive × List Nat
  | .a => (.input 1, [25,33,55,47])
  | .b => (.input 2, [25,123,55,137])
  | .c => (.input 3, [25,213,55,227])
  | .d => (.input 4, [25,303,55,317])
  | .register0 => (.reg, [315,16,360,64])
  | .register1 => (.reg, [315,106,360,154])
  | .register2 => (.reg, [315,196,360,244])
  | .register3 => (.reg, [315,286,360,334])
  | .coefficient => (.signedConstant "factor" true, [165,354,285,386])
  | .addSub0 => (.add "add_latency" 18 16 true true true, [180,412,230,463])
  | .addSub1 => (.add "add_latency" 18 16 true true true, [180,497,230,548])
  | .mult0 => (.mult "mult_latency" 18 17 true false "Rectangular shape", [315,402,365,453])
  | .mult1 => (.mult "mult_latency" 18 17 true false "Rectangular shape", [315,487,365,538])
  | .a_out => (.output 1, [390,33,420,47])
  | .b_out => (.output 2, [390,123,420,137])
  | .c_out => (.output 3, [390,213,420,227])
  | .d_out => (.output 4, [390,303,420,317])
  | .real => (.output 5, [390,423,420,437])
  | .imag => (.output 6, [390,508,420,522])

def generatedNodes (feed : Feed) : List Placed :=
  sourceNodes.flatMap fun n =>
    match n, feed with
    | .coefficient, .split hi lo =>
        [("coeff_high", .unsignedConstant hi 33 0 true, [20,344,75,364]),
         ("coeff_low", .unsignedConstant lo 32 0 true, [20,374,75,394]),
         ("coeff_concat", .concat 2, [90,354,120,382]),
         ("coeff_signed", .reinterpret true 0, [135,354,185,382]),
         ("coeff_format", .convert true .roundInf .saturate 0, [200,354,250,382])]
    | .coefficient, .asDouble =>
        [(sourceNodeName n, .signedConstant "double(factor)" true, (placement n).2)]
    | _, _ => [(sourceNodeName n, placement n)]

def generatedWires (feed : Feed) : List Link :=
  let inner : List Link := match feed with
    | .split .. => [("coeff_high",1,"coeff_concat",1), ("coeff_low",1,"coeff_concat",2),
        ("coeff_concat",1,"coeff_signed",1), ("coeff_signed",1,"coeff_format",1)]
    | _ => []
  inner ++ sourceWires.map fun w =>
    let driver := match w.source, feed with
      | .coefficient, .split .. => "coeff_format"
      | _, _ => sourceNodeName w.source
    (driver, w.sourcePort, sourceNodeName w.target, w.targetPort)

theorem placed_graph (feed : Feed) :
    generatedNodes feed =
      [("a", .input 1, [25,33,55,47]), ("b", .input 2, [25,123,55,137]),
       ("c", .input 3, [25,213,55,227]), ("d", .input 4, [25,303,55,317]),
       ("Register0", .reg, [315,16,360,64]), ("Register1", .reg, [315,106,360,154]),
       ("Register2", .reg, [315,196,360,244])] ++
      (match feed with
       | .direct => [("coefficient", .signedConstant "factor" true, [165,354,285,386])]
       | .asDouble => [("coefficient", .signedConstant "double(factor)" true, [165,354,285,386])]
       | .split high low =>
         [("coeff_high", .unsignedConstant high 33 0 true, [20,344,75,364]),
          ("coeff_low", .unsignedConstant low 32 0 true, [20,374,75,394]),
          ("coeff_concat", .concat 2, [90,354,120,382]),
          ("coeff_signed", .reinterpret true 0, [135,354,185,382]),
          ("coeff_format", .convert true .roundInf .saturate 0, [200,354,250,382])]) ++
      [("Register3", .reg, [315,286,360,334]),
       ("AddSub0", .add "add_latency" 18 16 true true true, [180,412,230,463]),
       ("Mult0", .mult "mult_latency" 18 17 true false "Rectangular shape", [315,402,365,453]),
       ("AddSub1", .add "add_latency" 18 16 true true true, [180,497,230,548]),
       ("Mult1", .mult "mult_latency" 18 17 true false "Rectangular shape", [315,487,365,538]),
       ("a_out", .output 1, [390,33,420,47]), ("b_out", .output 2, [390,123,420,137]),
       ("c_out", .output 3, [390,213,420,227]), ("d_out", .output 4, [390,303,420,317]),
       ("real", .output 5, [390,423,420,437]), ("imag", .output 6, [390,508,420,522])] := by
  cases feed <;> rfl

theorem wired_graph (feed : Feed) :
    let driver := match feed with | .split .. => "coeff_format" | _ => "coefficient"
    generatedWires feed =
      (match feed with
       | .split .. => [("coeff_high",1,"coeff_concat",1), ("coeff_low",1,"coeff_concat",2),
          ("coeff_concat",1,"coeff_signed",1), ("coeff_signed",1,"coeff_format",1)]
       | _ => []) ++
      [("d",1,"AddSub1",2), ("d",1,"Register3",1), ("c",1,"AddSub0",2),
       ("c",1,"Register2",1), ("b",1,"AddSub1",1), ("b",1,"Register1",1),
       ("a",1,"AddSub0",1), ("a",1,"Register0",1), ("Register0",1,"a_out",1),
       ("Register1",1,"b_out",1), ("Register2",1,"c_out",1), (driver,1,"Mult0",1),
       (driver,1,"Mult1",1), ("Register3",1,"d_out",1), ("AddSub0",1,"Mult0",2),
       ("Mult0",1,"real",1), ("AddSub1",1,"Mult1",2), ("Mult1",1,"imag",1)] := by
  cases feed <;> rfl


/-- Direct children only. The source identity predicate is supplied after
    StaticLinkStatus resolution, newline normalization and strcmpi. -/
inductive Reuse | create | reuse (id : Nat) | force (id : Nat) | replace (id : Nat) | multiple
  deriving DecidableEq

def chooseChild (compatible : Nat → Bool) (force : Bool) : List Nat → Reuse
  | [] => .create
  | [id] => if compatible id then .reuse id else if force then .force id else .replace id
  | _ => .multiple

def reuseChild (parent : String) (hits : List (String × Nat)) (compatible : Nat → Bool)
    (force : Bool) : Reuse :=
  chooseChild compatible force ((hits.filter (·.1 == parent)).map Prod.snd).eraseDups

theorem reuse_choices (compatible : Nat → Bool) (force : Bool) (id other : Nat) (rest : List Nat) :
    chooseChild compatible force [] = .create ∧
    chooseChild compatible force [id] =
      (if compatible id then .reuse id else if force then .force id else .replace id) ∧
    chooseChild compatible force (id :: other :: rest) = .multiple := ⟨rfl,rfl,rfl⟩

/-- Classify a name search by the distinct handles belonging to this parent.
    Repeated sightings of one handle count once. Ambiguity precedes forced reuse. -/
theorem reuse_child_contract (parent : String) (hits : List (String × Nat))
    (compatible : Nat → Bool) (force : Bool) :
    let result := reuseChild parent hits compatible force
    ((∀ id, (parent, id) ∉ hits) → result = .create) ∧
    (∀ id, (parent, id) ∈ hits → (∀ j, (parent, j) ∈ hits → j = id) →
      result = if compatible id then .reuse id else if force then .force id else .replace id) ∧
    (∀ i j, (parent, i) ∈ hits → (parent, j) ∈ hits → i ≠ j → result = .multiple) := by
  dsimp only
  unfold reuseChild
  generalize h : (hits.filter (·.1 == parent)).map Prod.snd = ids
  have mem (id : Nat) : id ∈ ids ↔ (parent, id) ∈ hits := by
    rw [← h]
    simp [List.mem_map, List.mem_filter, Prod.exists]
  refine ⟨?_, ?_, ?_⟩
  · intro absent
    have empty := List.eq_nil_iff_forall_not_mem.mpr fun id h => absent id ((mem id).mp h)
    rw [empty]
    rfl
  · intro id present unique
    have one : ids.eraseDups = [id] := by
      have found := (mem id).mpr present
      have only (j) (h : j ∈ ids) := unique j ((mem j).mp h)
      cases ids with
      | nil => contradiction
      | cons x xs =>
        have hx := only x (by simp)
        subst x
        rw [List.eraseDups_cons]
        have drop : xs.filter (fun j => !j == id) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro j hj
          simp [only j (List.mem_cons_of_mem _ hj)]
        rw [drop]
        rfl
    rw [one]
    rfl
  · intro i j hi hj distinct
    have mi := List.mem_eraseDups.mpr ((mem i).mpr hi)
    have mj := List.mem_eraseDups.mpr ((mem j).mpr hj)
    generalize ids.eraseDups = handles at mi mj ⊢
    cases handles with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.mem_singleton] at mi mj
        exact (distinct (mi.trans mj.symm)).elim
      | cons => rfl

theorem direct_child_filter :
    reuseChild "p" [("q",5), ("p",8), ("p",8)] (· == 8) false = .reuse 8 ∧
    reuseChild "p" [("q",8)] (fun _ => true) true = .create ∧
    reuseChild "p" [("p",8), ("p",5)] (fun _ => true) false = .multiple := by decide

/-- Application errors can occur while munging or invalidating, or after the
    invalidation write and before successful persistence. -/
inductive Fault | none | beforeExpiry | deletion | children | wiring | cleanup | save
  deriving DecidableEq

structure Context where
  maskType : String
  evaluation : Evaluation
  library : Bool
  fault : Fault

inductive Action
  | maskMismatch | invalidWidth | invalidPoint | malformed
  | evaluationFailed | emptyMismatch | unchanged
  | interrupted (fault : Fault)
  | cleared
  | drawn (nodes : List Placed) (wires : List Link) (resolved : Option Plan)

abbrev Outcome := Action × Saved

def redraw (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (library : Bool) (fault : Fault) (feed : Option Feed) : Outcome :=
  let finalState := saveTap hash library m
  let complete : Outcome := match feed with
    | none => (.cleared, finalState)
    | some f => (.drawn (generatedNodes f) (generatedWires f) (sourcePlan m f r), finalState)
  match fault with
  | .beforeExpiry => (.interrupted fault, s)
  | .none => complete
  | .children | .wiring => if feed.isNone then complete else (.interrupted fault, expire s)
  | _ => (.interrupted fault, expire s)

def afterValidation (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (ctx : Context) (feed : Option Feed) : Outcome :=
  match ctx.evaluation with
  | .failed => (.evaluationFailed, s)
  | .inconsistent => (.emptyMismatch, s)
  | _ => if cacheHit hash s m then (.unchanged, s)
         else redraw hash s m r ctx.library ctx.fault feed

def runTap (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution) (ctx : Context) : Outcome :=
  if ctx.maskType != catalog.maskType then (.maskMismatch, s) else
  match prepare (maskArgs m) with
  | .invalidWidth => (.invalidWidth, s)
  | .invalidPoint => (.invalidPoint, s)
  | .malformed => (.malformed, s)
  | .clear => afterValidation hash s m r ctx none
  | .draw f => afterValidation hash s m r ctx (some f)

theorem run_priority (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution) (ctx : Context) :
    runTap hash s m r ctx =
      if ctx.maskType = "fir_dbl_tap" then
        match prepare (maskArgs m) with
        | .invalidWidth => (.invalidWidth, s)
        | .invalidPoint => (.invalidPoint, s)
        | .malformed => (.malformed, s)
        | .clear => afterValidation hash s m r ctx none
        | .draw f => afterValidation hash s m r ctx (some f)
      else (.maskMismatch, s) := by
  unfold runTap
  change (if (ctx.maskType != "fir_dbl_tap") then _ else _) = _
  by_cases h : ctx.maskType = "fir_dbl_tap" <;> simp [h]

theorem checked_reuse (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (ctx : Context) (f : Option Feed) :
    afterValidation hash s m r ctx f =
      if ctx.evaluation = .failed then (.evaluationFailed, s)
      else if ctx.evaluation = .inconsistent then (.emptyMismatch, s)
      else if cacheHit hash s m then (.unchanged, s)
      else redraw hash s m r ctx.library ctx.fault f := by
  cases ctx with
  | mk _ e _ _ => cases e <;> rfl

theorem redraw_contract (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (lib : Bool) (fault : Fault) (feed : Option Feed) :
    redraw hash s m r lib fault feed =
      if fault = .beforeExpiry then (.interrupted .beforeExpiry, s)
      else if fault = .none ∨ (feed = none ∧ (fault = .children ∨ fault = .wiring)) then
        match feed with
        | none => (.cleared, saveTap hash lib m)
        | some f => (.drawn (generatedNodes f) (generatedWires f) (sourcePlan m f r),
            saveTap hash lib m)
      else (.interrupted fault, expire s) := by
  cases fault <;> cases feed <;> rfl

theorem clear_on_miss (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (lib : Bool) (hw : m.width.number = some 0) (miss : cacheHit hash s m = false) :
    runTap hash s m r ⟨"fir_dbl_tap", .ok, lib, .none⟩ =
      (.cleared, saveTap hash lib m) := by
  rw [run_priority, preparation_contract]
  simp [hw, afterValidation, miss, redraw]

theorem build_on_miss (hash : HashFn) (s : Saved) (m : TapMask) (r : Resolution)
    (lib : Bool) (f : Feed) (valid : prepare (maskArgs m) = .draw f)
    (miss : cacheHit hash s m = false) :
    runTap hash s m r ⟨"fir_dbl_tap", .ok, lib, .none⟩ =
      (.drawn (generatedNodes f) (generatedWires f) (sourcePlan m f r), saveTap hash lib m) := by
  rw [run_priority, valid]
  simp [afterValidation, miss, redraw]

/-- End-to-end resolution of the two latency fields for all supported scalar
    masks. Wide words are reassembled before the requested signed conversion. -/
theorem fixed_mask_latencies (m : TapMask) (r : Resolution) (a b w : Nat) (bp : Int)
    (ha : m.addLatency.number = some a) (hb : m.multLatency.number = some b)
    (hw : m.width.number = some w) (hp : m.bp.number = some bp) (pos : 0 < w)
    (den : (scalarValue m.factor).den ≠ 0)
    (bounds : ∀ hi lo, selectFeed m.factor = .split hi lo →
      -9223372036854775808 ≤ (scalarValue m.factor).num ∧
      (scalarValue m.factor).num < 18446744073709551616) :
    sourcePlan m (selectFeed m.factor) r =
      some (.built ⟨scalarValue m.factor,w,bp,a,b,
        {r with
          coefficientSigned := true
          coefficientOverflow := .saturate
          coefficientQuant := match selectFeed m.factor with
            | .split .. => .roundInf
            | _ => r.coefficientQuant}⟩) := by
  rw [source_plan_contract, ha, hb, hw, hp]
  cases h : selectFeed m.factor with
  | direct | asDouble => exact congrArg some (supported_configuration_witness _ _ _ _ _ _ pos den)
  | split hi lo =>
    obtain ⟨hl,hu⟩ := bounds hi lo h
    simp only [selected_split_exact m.factor hi lo hl hu h]
    exact congrArg some (supported_configuration_witness _ _ _ _ _ _ pos den)

theorem wide_coefficient (c : Config) (hi lo : Int) :
    coeff {c with
      factor := ⟨joinSigned hi lo, 1⟩
      resolution := {c.resolution with
        coefficientSigned := true, coefficientOverflow := .saturate, coefficientQuant := .roundInf}} =
    encode ⟨c.coeffWidth,true,c.coeffBinPt⟩ .saturate
      (if 0 ≤ c.coeffBinPt then joinSigned hi lo * pow2 c.coeffBinPt.toNat
       else roundDiv .roundInf (joinSigned hi lo) (2 ^ (-c.coeffBinPt).toNat)) := by
  simp [coeff, coeffFormat, coefficient, factorCode, roundDiv_unit_denominator]
end Casper.FirDblTap
