import CasperLean.Blocks.FirTapHistory
/-!
# Graph-following event provenance for fir_tap

The ghost interpreter below traverses the actual netlist primitives and drivers.
It uses each actual registered primitive's latency and combinational presence
gate.  It therefore distinguishes a wrong wire or wrong latency even when the
coefficient annihilates every numeric payload.  The ghost tag is not a physical
output; its connection to the tagged state interpretation is proved here.
-/

namespace Casper.FirTap
open Casper.HW Casper.Fixed

/-- Only the two public scalar input ports introduce input-event identities. -/
def provenanceLane : ℕ → Option Lane
  | 1 => some .a
  | 2 => some .b
  | _ => none

/-- The data operand whose event propagates through each source child.
The multiplier's first operand is the coefficient and introduces no input event. -/
def provenanceDataPort : Prim → Option ℕ
  | .register => some 1
  | .mult .. | .multUser .. => some 2
  | _ => none

/-- A provenance interpreter for the actual supported primitive graph.

Every recursive edge comes from `nl.driver`, every latency from the actual
primitive, and current presence from its actual input list and `evalComb`.
Startup words have no input-event origin. Unsupported primitives have no
provenance claim. No output selector, expected source lane, or desired delay
is supplied to this interpreter.
-/
def traceOrigin (nl : Netlist Node) (input : Inputs) :
    ℕ → ℕ → Node → ℕ → Option Origin
  | 0, _, _, _ => none
  | fuel+1, t, node, _ =>
    match nl.prim node with
    | some (.inport port) => do
        let _ ← input port t
        let lane ← provenanceLane port
        pure ⟨lane,t⟩
    | some (.outport _) => do
        let (src,sp) ← nl.driver node 1
        traceOrigin nl input fuel t src sp
    | some p => do
        let port ← provenanceDataPort p
        let xs ← nl.inputsAll input fuel node p.arity t
        let _ ← p.evalComb xs
        if p.latency ≤ t then do
          let (src,sp) ← nl.driver node port
          traceOrigin nl input fuel (t-p.latency) src sp
        else none
    | none => none

/-- A primitive-level unfolding rule. Its hypotheses name the actual primitive
and the recognized data operand; neither hypothesis contains an output claim. -/
theorem trace_registered (nl : Netlist Node) (input : Inputs)
    (node : Node) (p : Prim) (port fuel t sp : ℕ)
    (hp : nl.prim node = some p) (hd : provenanceDataPort p = some port) :
    traceOrigin nl input (fuel+1) t node sp =
      (nl.inputsAll input fuel node p.arity t).bind fun xs =>
        (p.evalComb xs).bind fun _ =>
          if p.latency ≤ t then
            (nl.driver node port).bind fun source =>
              traceOrigin nl input fuel (t-p.latency) source.1 source.2
          else none := by
  cases p <;> simp [provenanceDataPort] at hd
  all_goals
    subst port
    simp [traceOrigin,hp,provenanceDataPort]

theorem trace_outport (nl : Netlist Node) (input : Inputs)
    {node src : Node} {port q : ℕ}
    (hp : nl.prim node = some (.outport port))
    (hd : nl.driver node 1 = some (src,q)) (fuel t sp : ℕ) :
    traceOrigin nl input (fuel+1) t node sp =
      traceOrigin nl input fuel t src q := by
  simp [traceOrigin,hp,hd]

@[simp] theorem provenanceLane_port (lane : Lane) :
    provenanceLane lane.port = some lane := by cases lane <;> rfl

theorem trace_input (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    traceOrigin (drawing c) input (fuel+1) t lane.inputNode 1 =
      (input lane.port t).map fun _ => (⟨lane,t⟩ : Origin) := by
  cases h : input lane.port t <;>
    simp [traceOrigin,input_prim,provenanceLane_port,h]

theorem provenance_register_inputs (c : Config) (input : Inputs)
    (lane : Lane) (fuel t : ℕ) :
    (drawing c).inputsAll input (fuel+1) lane.registerNode 1 t =
      (input lane.port t).map fun x => [x] := by
  simp [Netlist.inputsAll,List.range_succ,eval_input]
  cases input lane.port t <;> rfl

theorem provenance_multiplier_inputs (c : Config) (input : Inputs)
    (lane : Lane) (fuel t : ℕ) :
    (drawing c).inputsAll input (fuel+1) lane.multNode 2 t =
      (input lane.port t).map fun x => [coefficient c,x] := by
  simpa using multiplier_inputs c input lane fuel t

theorem provenance_multiplier_port (c : Config) (lane : Lane) :
    provenanceDataPort (multiplier c lane) = some 2 := by
  unfold multiplier
  cases lane.precision c <;> rfl

/-- Independent history of origins, with no graph or state-interpreter calls. -/
def originHistory (input : Inputs) (lane : Lane) (D t : ℕ) : Option Origin :=
  (input lane.port t).bind fun _ =>
    if D ≤ t then
      (input lane.port (t-D)).map fun _ => (⟨lane,t-D⟩ : Origin)
    else none

theorem trace_register (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    traceOrigin (drawing c) input (fuel+2) t lane.registerNode 1 =
      originHistory input lane 1 t := by
  rw [trace_registered (drawing c) input lane.registerNode .register 1 (fuel+1) t 1
    (register_prim c lane) rfl]
  simp only [Prim.arity,provenance_register_inputs,Prim.latency,register_driver]
  cases h : input lane.port t <;>
    simp [h,Prim.evalComb,trace_input,originHistory]

theorem trace_multiplier (c : Config) (input : Inputs) (lane : Lane) (fuel t : ℕ) :
    traceOrigin (drawing c) input (fuel+2) t lane.multNode 1 =
      originHistory input lane c.latency t := by
  rw [trace_registered (drawing c) input lane.multNode (multiplier c lane) 2
    (fuel+1) t 1 (mult_prim c lane) (provenance_multiplier_port c lane)]
  simp only [multiplier_arity,provenance_multiplier_inputs,multiplier_latency,
    mult_driver_two]
  cases h : input lane.port t <;>
    simp [h,primitive_product,trace_input,originHistory]

/-- The actual graph determines the lane and source clock for every public
output, every optional history, every time, and all sufficient trace fuel. -/
theorem trace_output_history (c : Config) (input : Inputs) (o : Output)
    (fuel t : ℕ) :
    traceOrigin (drawing c) input (fuel+3) t o.node 1 =
      originHistory input o.lane (o.delay c) t := by
  cases o with
  | aOut =>
    show traceOrigin (drawing c) input (fuel+2+1) t .aOut 1 = _
    rw [trace_outport (drawing c) input (node := .aOut) (src := .regA)
      (port := 1) (q := 1) rfl rfl (fuel+2) t 1]
    exact trace_register c input .a fuel t
  | bOut =>
    show traceOrigin (drawing c) input (fuel+2+1) t .bOut 1 = _
    rw [trace_outport (drawing c) input (node := .bOut) (src := .regB)
      (port := 2) (q := 1) rfl rfl (fuel+2) t 1]
    exact trace_register c input .b fuel t
  | real =>
    show traceOrigin (drawing c) input (fuel+2+1) t .real 1 = _
    rw [trace_outport (drawing c) input (node := .real) (src := .multA)
      (port := 3) (q := 1) rfl rfl (fuel+2) t 1]
    exact trace_multiplier c input .a fuel t
  | imag =>
    show traceOrigin (drawing c) input (fuel+2+1) t .imag 1 = _
    rw [trace_outport (drawing c) input (node := .imag) (src := .multB)
      (port := 4) (q := 1) rfl rfl (fuel+2) t 1]
    exact trace_multiplier c input .b fuel t

/-- Structural provenance refinement, stronger than equality after erasing the
numeric payload: graph traversal and tagged pipeline state have the same origin. -/
theorem graph_origin_contract (c : Config) (input : Inputs) (o : Output)
    (fuel t : ℕ) :
    traceOrigin (drawing c) input (fuel+3) t o.node 1 =
      (taggedExecute c input o t).map Prod.fst := by
  rw [trace_output_history,tagged_origin_formula]
  rfl

theorem graph_origin_sufficient_fuel (c : Config) (input : Inputs) (o : Output)
    (fuel t : ℕ) (hf : 3 ≤ fuel) :
    traceOrigin (drawing c) input fuel t o.node 1 =
      (taggedExecute c input o t).map Prod.fst := by
  have h : fuel = (fuel-3)+3 := by omega
  rw [h]
  exact graph_origin_contract c input o (fuel-3) t

def graphOrigin (c : Config) (input : Inputs) (o : Output) (t : ℕ) : Option Origin :=
  traceOrigin (drawing c) input 3 t o.node 1

theorem graphOrigin_correct (c : Config) (input : Inputs) (o : Output) (t : ℕ) :
    graphOrigin c input o t = (taggedExecute c input o t).map Prod.fst :=
  graph_origin_contract c input o 0 t

/-- An observed graph origin lifts to the state interpretation's actual tagged
payload. This bridge does not rely on injectivity of multiplication. -/
theorem graph_origin_has_payload (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) (event : Origin) (h : graphOrigin c input o t = some event) :
    ∃ value, taggedExecute c input o t = some (event,value) := by
  rw [graphOrigin_correct] at h
  cases ht : taggedExecute c input o t with
  | none => simp [ht] at h
  | some ev =>
    rcases ev with ⟨e,v⟩
    have he : e = event := by simpa [ht] using h
    exact ⟨v,by rw [he]⟩

theorem graph_origin_time (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) (event : Origin) (h : graphOrigin c input o t = some event) :
    event.lane = o.lane ∧ event.clock+o.delay c = t := by
  obtain ⟨value,hv⟩ := graph_origin_has_payload c input o t event h
  exact tagged_origin_time c input o t event value hv

theorem graph_delivery (c : Config) (input : Inputs) (o : Output) (s : ℕ)
    (v now : TV) (hv : input o.lane.port s = some v)
    (hn : input o.lane.port (s+o.delay c) = some now) :
    graphOrigin c input o (s+o.delay c) = some ⟨o.lane,s⟩ ∧
    execute c input o (s+o.delay c) = some (o.transform c v) := by
  constructor
  · rw [graphOrigin_correct,tagged_delivery c input o s v now hv hn]
    rfl
  · exact output_delivery c input o s v now hv hn

theorem graph_no_duplicate_delivery (c : Config) (input : Inputs) (o : Output)
    (t u : ℕ) (event : Origin)
    (ht : graphOrigin c input o t = some event)
    (hu : graphOrigin c input o u = some event) : t = u := by
  have h₁ := (graph_origin_time c input o t event ht).2
  have h₂ := (graph_origin_time c input o u event hu).2
  omega

theorem graph_no_reordering (c : Config) (input : Inputs) (o : Output)
    (t u : ℕ) (e₁ e₂ : Origin)
    (ht : graphOrigin c input o t = some e₁)
    (hu : graphOrigin c input o u = some e₂)
    (h : e₁.clock < e₂.clock) : t < u := by
  have h₁ := (graph_origin_time c input o t e₁ ht).2
  have h₂ := (graph_origin_time c input o u e₂ hu).2
  omega

theorem graph_progress (c : Config) (input : Inputs) (h : TotalInputs input)
    (o : Output) (s : ℕ) :
    ∃ v, input o.lane.port s = some v ∧
      graphOrigin c input o (s+o.delay c) = some ⟨o.lane,s⟩ ∧
      execute c input o (s+o.delay c) = some (o.transform c v) := by
  obtain ⟨v,hv⟩ := h o.lane s
  obtain ⟨now,hn⟩ := h o.lane (s+o.delay c)
  exact ⟨v,hv,graph_delivery c input o s v now hv hn⟩

theorem graph_identity_independent_of_arithmetic (c d : Config) (input : Inputs)
    (o : Output) (t : ℕ) (hd : o.delay c = o.delay d) :
    graphOrigin c input o t = graphOrigin d input o t := by
  rw [graphOrigin_correct,graphOrigin_correct]
  exact identity_independent_of_arithmetic c d input o t hd

theorem graph_zero_coefficient_preserves_identity (c : Config) (input : Inputs)
    (o : Output) (t : ℕ) :
    graphOrigin c input o t = graphOrigin {c with code := 0} input o t := by
  apply graph_identity_independent_of_arithmetic
  cases o <;> rfl

/-- The actual returned generator graph, rather than only the configuration
resolver, has the same execution result as the complete resolved adapter. -/
theorem generate_execution (p : Params) (r : Inherited) (input : Inputs)
    (o : Output) (t : ℕ) :
    (generate p r).map (fun nl => nl.eval input 3 t o.node 1) =
      resolvedExecute p r input o t := by
  cases h : resolve p r with
  | error e => simp [generate,resolvedExecute,h,Except.map]
  | ok config =>
    cases config <;>
      simp [generate,resolvedExecute,h,Except.map,execute,empty_execution]

def provenanceWitnessConfig : Config := ⟨1,0,0,1,{}⟩
def provenanceWitnessInput : Inputs := fun _ _ => some ⟨⟨2,.unsigned,0,false⟩,1⟩

/-- Countermodel: only the real multiplier's data driver is changed. -/
def wrongLaneDrawing : Netlist Node :=
  let nl := drawing provenanceWitnessConfig
  {nl with wires := nl.wires.map fun w =>
    if w.dst = .multA ∧ w.dp = 2 then {w with src := .b} else w}

/-- Countermodel: only the real multiplier's actual latency is changed. -/
def wrongLatencyDrawing : Netlist Node :=
  let nl := drawing provenanceWitnessConfig
  {nl with blocks := nl.blocks.map fun entry =>
    if entry.1 = .multA then (entry.1,.mult 0 true false) else entry}

/-- Both lanes have identical payloads and the coefficient is zero. The wrong
source wire is nevertheless detected by traversing the graph's actual drivers. -/
theorem zero_coefficient_wrong_wire_detected :
    traceOrigin (drawing provenanceWitnessConfig) provenanceWitnessInput 3 2 .real 1 =
      some ⟨.a,1⟩ ∧
    traceOrigin wrongLaneDrawing provenanceWitnessInput 3 2 .real 1 = some ⟨.b,1⟩ ∧
    (drawing provenanceWitnessConfig).eval provenanceWitnessInput 3 2 .real 1 =
      wrongLaneDrawing.eval provenanceWitnessInput 3 2 .real 1 := by decide

/-- Zero products conceal the wrong actual latency numerically, but not in the
graph provenance. This is a countermodel, not a repair of the source circuit. -/
theorem zero_coefficient_wrong_latency_detected :
    traceOrigin (drawing provenanceWitnessConfig) provenanceWitnessInput 3 2 .real 1 =
      some ⟨.a,1⟩ ∧
    traceOrigin wrongLatencyDrawing provenanceWitnessInput 3 2 .real 1 = some ⟨.a,2⟩ ∧
    (drawing provenanceWitnessConfig).eval provenanceWitnessInput 3 2 .real 1 =
      wrongLatencyDrawing.eval provenanceWitnessInput 3 2 .real 1 := by decide

end Casper.FirTap
namespace Casper.FirTap
open Casper.HW Casper.Fixed

/-! Evaluated name/value pairs. Integral scalar values retain the MATLAB class.
Other numbers carry the canonical mat2str(double(v),17) text. The raw branch
retains class, shape and a canonical value token for unsupported edits. -/
inductive Edit where
  | integral (kind : String) (value : ℤ)
  | decimal (kind text : String)
  | raw (kind : String) (shape : List ℕ) (token : String)
  | chars (text : String)
  | defaults
  deriving DecidableEq

abbrev Args := List (String × Edit)

def getVar (name : String) : List Args → Edit
  | [] => .decimal "double" "NaN"
  | a :: rest => match a.lookup name with
    | some x => x
    | none => getVar name rest

theorem lookup_first (n : String) (a tail : Args) (rest : List Args) (v : Edit)
    (h : n ∉ a.map Prod.fst) :
    getVar n ((a ++ (n,v) :: tail) :: rest) = v := by
  induction a with
  | nil => simp [getVar]
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    specialize ih h.2
    rcases x with ⟨k,e⟩
    have ne : n ≠ k := h.1
    simpa [getVar,List.lookup,show (n == k) = false by simp [ne]] using ih

theorem lookup_fallback (name : String) (a : Args) (rest : List Args)
    (h : a.lookup name = none) :
    getVar name (a :: rest) = getVar name rest ∧ getVar name [] = .decimal "double" "NaN" := by
  simp [getVar,h]

structure Fields where
  factor : Edit
  width : Edit
  bp : Edit
  latency : Edit
  deriving DecidableEq

def readMask (a : Args) : Fields :=
  ⟨getVar "factor" [a], getVar "coeff_bit_width" [a], getVar "coeff_bin_pt" [a],
   getVar "csp_latency" [a]⟩

def callback (x l w b : Edit) : Args :=
  [("factor",x),("csp_latency",l),("coeff_bit_width",w),("coeff_bin_pt",b)]

def libraryMask : Args := callback (.integral "double" 1) (.integral "double" 2)
  (.integral "double" 0) (.integral "double" 24)

/-- The tester lists overrides in file order. These are evaluated edit values
at the mask boundary, before the callback supplies its argument list. -/
def regressionOverrides : Args :=
  [("csp_latency",.integral "double" 2),("factor",.decimal "double" "0.12345"),
   ("coeff_bit_width",.integral "double" 18),("coeff_bin_pt",.integral "double" 17)]

/-- Applying set_mask to a fresh tap writes the last override of each
known field. Other names leave these fields alone. -/
def maskCallback (overrides : Args) : Args :=
  let field := fun name => getVar name [overrides.reverse, libraryMask]
  callback (field "factor") (field "csp_latency") (field "coeff_bit_width") (field "coeff_bin_pt")

/-- The initializer receives the callback order, irrespective of the test file order. -/
def regressionRow : Args :=
  [("factor",.decimal "double" "0.12345"),("csp_latency",.integral "double" 2),
   ("coeff_bit_width",.integral "double" 18),("coeff_bin_pt",.integral "double" 17)]

theorem override_callback (a : Args) :
    maskCallback a =
      [("factor",(a.reverse.lookup "factor").getD (.integral "double" 1)),
       ("csp_latency",(a.reverse.lookup "csp_latency").getD (.integral "double" 2)),
       ("coeff_bit_width",(a.reverse.lookup "coeff_bit_width").getD (.integral "double" 0)),
       ("coeff_bin_pt",(a.reverse.lookup "coeff_bin_pt").getD (.integral "double" 24))] := by
  have field (name : String) (v : Edit) (h : getVar name [libraryMask] = v) :
      getVar name [a.reverse,libraryMask] = (a.reverse.lookup name).getD v := by
    rw [getVar]
    cases a.reverse.lookup name
    · exact h
    · rfl
  unfold maskCallback callback
  dsimp only
  rw [field "factor" (.integral "double" 1) rfl, field "csp_latency" (.integral "double" 2) rfl,
      field "coeff_bit_width" (.integral "double" 0) rfl, field "coeff_bin_pt" (.integral "double" 24) rfl]

theorem callback_fields (x l w b : Edit) :
    callback x l w b = [("factor",x),("csp_latency",l),("coeff_bit_width",w),("coeff_bin_pt",b)] ∧
    readMask (callback x l w b) = ⟨x,w,b,l⟩ := ⟨rfl,rfl⟩

theorem mask_disclosure :
    libraryMask = [("factor",.integral "double" 1),("csp_latency",.integral "double" 2),
      ("coeff_bit_width",.integral "double" 0),("coeff_bin_pt",.integral "double" 24)] ∧
    readMask [] = ⟨.decimal "double" "NaN",.decimal "double" "NaN",
      .decimal "double" "NaN",.decimal "double" "NaN"⟩ := ⟨rfl,rfl⟩

theorem regression_latency (x w b l obsolete : Edit) :
    readMask regressionRow = ⟨.decimal "double" "0.12345",.integral "double" 18,
      .integral "double" 17,.integral "double" 2⟩ ∧
    readMask [("latency",obsolete),("coeff_bin_pt",b),("csp_latency",l),
      ("factor",x),("coeff_bit_width",w),("csp_latency",obsolete)] = ⟨x,w,b,l⟩ ∧
    (readMask [("latency",obsolete)]).latency = .decimal "double" "NaN" := ⟨rfl,rfl,rfl⟩

def Edit.int? : Edit → Option ℤ
  | .integral _ z => some z
  | _ => none

/-- Unit in the last place of binary64 at the magnitude of z, clamped to one.
For an integer, loss is exactly nonalignment. A saturating cast at intmax
cannot mask loss here. -/
def needsWords (kind : String) (z : ℤ) : Bool :=
  (kind == "int64" || kind == "uint64") &&
    (z.natAbs % 2^(z.natAbs.log2 - 52) != 0 ||
      z == (if kind == "int64" then 9223372036854775807 else 18446744073709551615))

theorem word_selection (k : String) (z : ℤ) :
    needsWords k z = true ↔
      (k = "int64" ∨ k = "uint64") ∧
      (¬ 2^(z.natAbs.log2 - 52) ∣ z.natAbs ∨
        z = (if k = "int64" then 2^63-1 else 2^64-1)) := by
  simp [needsWords,Nat.dvd_iff_mod_eq_zero]

def coeffText (active : Bool) (x : Edit) : String :=
  if !active then "" else
  match x with
  | .integral k z =>
    if k == "int64" || k == "uint64" then
      "bitshift(" ++ k ++ "(" ++ toString (z / 4294967296) ++ "),32)+" ++
        k ++ "(" ++ toString (lowWord z) ++ ")"
    else toString z
  | .decimal _ s | .raw _ _ s | .chars s => s
  | .defaults => "[]"

theorem coefficient_serialization (x : Edit) :
    coeffText false x = "" ∧ coeffText true x =
      match x with
      | .integral k z =>
        if k = "int64" ∨ k = "uint64" then
          "bitshift(" ++ k ++ "(" ++ toString (z / 2^32) ++ "),32)+" ++
            k ++ "(" ++ toString (z % 2^32) ++ ")"
        else toString z
      | .decimal _ s | .raw _ _ s | .chars s => s
      | .defaults => "[]" := by
  constructor
  · rfl
  · cases x <;> simp [coeffText,lowWord]

def selectRoute : Edit → Route
  | .integral k z =>
    if needsWords k z then .wide z
    else .direct (k ∈ ["int8","uint8","int16","uint16","int32","uint32","int64","uint64"])
  | _ => .direct false

theorem path_selection (x : Edit) :
    selectRoute x = match x with
      | .integral k z =>
        if (k = "int64" ∨ k = "uint64") ∧
            (¬ 2^(z.natAbs.log2 - 52) ∣ z.natAbs ∨
              z = (if k = "int64" then 2^63-1 else 2^64-1)) then .wide z
        else .direct (decide (k = "int8" ∨ k = "uint8" ∨ k = "int16" ∨ k = "uint16" ∨
          k = "int32" ∨ k = "uint32" ∨ k = "int64" ∨ k = "uint64"))
      | _ => .direct false := by
  cases x <;> simp [selectRoute,word_selection]

inductive Fault where
  | mask | wordWidth | wordPoint | unresolved | emptyMismatch | munge | deleteLines
  | width | point | latency | multipleChildren | child | wiring | cleanup | save
  deriving DecidableEq

def validateWords (m : Fields) : Option Fault :=
  if m.width.int? = some 0 then none else
    match selectRoute m.factor with
    | .direct _ => none
    | .wide _ =>
      if !(m.width.int?.any fun w => 0 < w && w ≤ 4096) then some .wordWidth
      else if m.bp.int?.isNone then some .wordPoint else none

theorem word_validation (x w b l : Edit) :
    validateWords ⟨x,w,b,l⟩ =
      if w.int? = some 0 then none else
        match selectRoute x with
        | .direct _ => none
        | .wide _ =>
          match w.int? with
          | none => some .wordWidth
          | some n =>
            if n ≤ 0 ∨ 4096 < n then some .wordWidth
            else if b.int? = none then some .wordPoint else none := by
  unfold validateWords
  cases selectRoute x <;> cases w.int? <;> cases b.int? <;> simp

theorem integer_boundaries :
    selectRoute (.integral "int64" 9007199254740992) = .direct true ∧
    selectRoute (.integral "int64" (-9007199254740993)) = .wide (-9007199254740993) ∧
    selectRoute (.integral "int64" 9223372036854775807) = .wide 9223372036854775807 ∧
    selectRoute (.integral "uint64" 18446744073709551615) = .wide 18446744073709551615 ∧
    selectRoute (.integral "uint64" 9223372036854775808) = .direct true := by decide

theorem int_field (e : Edit) :
    e.int? = match e with | .integral _ z => some z | _ => none := by cases e <;> rfl

/-- The checker binds each call to slResolve with scope blk and mode expression.
Its environment-dependent result is supplied as none (unresolved) or some isEmpty. -/
def emptyCheck (emptyValue evaluated hasText edit : Bool) (resolved : Option Bool) :
    Option Fault :=
  if emptyValue && evaluated && hasText then
    if !edit then some .emptyMismatch
    else match resolved with
      | none => some .unresolved
      | some true => none
      | some false => some .emptyMismatch
  else none

theorem empty_control (e v t d : Bool) (s : Option Bool) :
    emptyCheck e v t d s =
      if e = true ∧ v = true ∧ t = true then
        if d = true ∧ s = none then some .unresolved
        else if d = true ∧ s = some true then none else some .emptyMismatch
      else none := by
  cases e <;> cases v <;> cases t <;> cases d <;> cases s with
  | none => rfl
  | some x => cases x <;> rfl

def stateArgs (a : Args) : Args :=
  let m := readMask a
  ("defaults",.defaults) :: a ++
    [("coeff_text",.chars (coeffText (m.width.int? != some 0) m.factor))]

theorem ordered_key (a : Args) :
    stateArgs a = [("defaults",.defaults)] ++ a ++
      [("coeff_text",.chars (if (getVar "coeff_bit_width" [a]).int? = some 0 then ""
        else coeffText true (getVar "factor" [a])))] := by
  by_cases h : (getVar "coeff_bit_width" [a]).int? = some 0 <;>
    simp [stateArgs,readMask,h,coeffText]

/-- Independent literals fix both sides of the tester-to-mask transition
and every element of the saved typed snapshot, including its length. -/
theorem regression_ordered_key :
    regressionOverrides =
      [("csp_latency",.integral "double" 2),("factor",.decimal "double" "0.12345"),
       ("coeff_bit_width",.integral "double" 18),("coeff_bin_pt",.integral "double" 17)] ∧
    maskCallback regressionOverrides = regressionRow ∧
    regressionRow =
      [("factor",.decimal "double" "0.12345"),("csp_latency",.integral "double" 2),
       ("coeff_bit_width",.integral "double" 18),("coeff_bin_pt",.integral "double" 17)] ∧
    stateArgs regressionRow =
      [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
       ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
       ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- A scalar UserData record. Parameters are represented as a write log,
so field access reads the last assignment. Missing fields are explicit. -/
structure Saved where
  scalarStruct : Bool
  version : Option ℕ
  hash : Option ℕ
  snapshot : Option Args
  parameters : Option Args
  persistent : Bool

abbrev Hash := Args → ℕ

def typedMatch (s : Saved) (hash : Hash) (key : Args) : Bool :=
  s.scalarStruct && decide (s.version = some 3) && decide (s.hash = some (hash key)) &&
    decide (s.snapshot = some key)

def firHit (s : Saved) (hash : Hash) (a : Args) : Bool :=
  let key := stateArgs a
  typedMatch s hash key &&
    decide ((s.parameters.bind fun p => p.reverse.lookup "coeff_text") =
      key.reverse.lookup "coeff_text")

theorem hit_iff (s : Saved) (hash : Hash) (a : Args) :
    firHit s hash a = true ↔
      s.scalarStruct = true ∧ s.version = some 3 ∧ s.hash = some (hash (stateArgs a)) ∧
      s.snapshot = some (stateArgs a) ∧
      (s.parameters.bind fun p => p.reverse.lookup "coeff_text") =
        some (.chars (coeffText ((readMask a).width.int? != some 0) (readMask a).factor)) := by
  simp only [firHit,typedMatch,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  simp [stateArgs]

def invalidate (s : Saved) : Saved :=
  if s.scalarStruct && s.parameters.isSome && s.hash.isSome then {s with hash := none} else s

theorem invalidation (s : Saved) :
    invalidate s = if s.scalarStruct = true ∧ s.parameters ≠ none ∧ s.hash ≠ none
      then ⟨s.scalarStruct,s.version,none,s.snapshot,s.parameters,s.persistent⟩ else s := by
  simp [invalidate,Option.isSome_iff_ne_none,and_assoc]

theorem failed_redraw_misses (s : Saved) (hash : Hash) (a : Args) :
    firHit (invalidate s) hash a = false := by
  rw [Bool.eq_false_iff,Ne,hit_iff]
  unfold invalidate
  cases s with
  | mk v ver h k p per =>
    cases v <;> cases h <;> cases p <;> simp

def saveRecord (library : Bool) (hash : Hash) (params : Args) (separate : Option Args) : Saved :=
  let key := separate.getD params
  ⟨true,if library then none else some 3,if library then none else some (hash key),
   if library then none else some key,some params,true⟩

/-- Extra guard in save_state for separate-key callers. These two comparison
inputs are MATLAB isequaln on the records and per-parameter class equality. -/
def skipSave (odd : Bool) (separate : Option Args) (s : Saved) (hash : Hash)
    (sameRecord sameClasses : Bool) : Bool :=
  odd || (match separate with
    | none => false
    | some key => s.persistent && sameRecord && typedMatch s hash key && sameClasses)

theorem save_fields (lib : Bool) (hash : Hash) (a : Args) (k : Option Args) :
    saveRecord lib hash a k =
      if lib then ⟨true,none,none,none,some a,true⟩
      else let key := match k with | none => a | some xs => xs
           ⟨true,some 3,some (hash key),some key,some a,true⟩ := by
  cases lib <;> cases k <;> rfl

theorem save_control (odd : Bool) (k : Option Args) (s : Saved) (hash : Hash)
    (eqn cls : Bool) :
    skipSave odd k s hash eqn cls = true ↔ odd = true ∨
      ∃ key, k = some key ∧ s.persistent = true ∧ eqn = true ∧ s.scalarStruct = true ∧
        s.version = some 3 ∧ s.hash = some (hash key) ∧ s.snapshot = some key ∧ cls = true := by
  cases k <;> simp [skipSave,typedMatch,and_assoc]

theorem cache_round_trip (lib : Bool) (hash : Hash) (a : Args) :
    firHit (saveRecord lib hash (stateArgs a) none) hash a = !lib := by
  cases lib <;> simp [firHit,typedMatch,saveRecord]

/-- Depth-one, named block results from find_system, including a possible
self match. Parent is compared with the canonical full name. -/
abbrev Found := List (String × ℕ)

def directHandles (parent : String) (found : Found) : List ℕ :=
  ((found.filter fun p => decide (p.1 = parent)).map Prod.snd).eraseDups

inductive Reuse where
  | add (path : String)
  | retain (handle : ℕ) (setParameters : Bool)
  | replace (handle : ℕ) (path : String)
  | duplicate
  deriving DecidableEq

def reuse (parent name : String) (found : Found) (sameRef : ℕ → Bool)
    (force hasArgs : Bool) : Reuse :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  match directHandles parent found with
  | [] => .add path
  | [h] =>
    if sameRef h then .retain h hasArgs
    else if force then .retain h true else .replace h path
  | _ => .duplicate

theorem reuse_control (p n : String) (xs : Found) (sameRef : ℕ → Bool) (force args : Bool) :
    reuse p n xs sameRef force args =
      match ((xs.filter fun e => decide (e.1 = p)).map Prod.snd).eraseDups with
      | [] => .add (p ++ "/" ++ n.replace "/" "//")
      | [h] =>
        if sameRef h = true ∨ force = true then .retain h (!sameRef h || args)
        else .replace h (p ++ "/" ++ n.replace "/" "//")
      | _ => .duplicate := by
  simp only [reuse,directHandles]
  cases ((xs.filter fun e => decide (e.1 = p)).map Prod.snd).eraseDups with
  | nil => rfl
  | cons h t =>
    cases t with
    | nil => cases mh : sameRef h <;> cases force <;> simp [mh]
    | cons => rfl

theorem handle_examples :
    reuse "p" "x/y" [("root",9)] (fun _ => true) true false = .add ("p/" ++ "x/y".replace "/" "//") ∧
    reuse "p" "a" [("p",2),("p",2)] (fun _ => true) false false = .retain 2 false ∧
    reuse "p" "a" [("p",2),("p",3)] (fun _ => true) true true = .duplicate := ⟨rfl,rfl,rfl⟩

/-- External effects are supplied at their call sites. A fault after delete_lines
returns expired UserData and makes no assertion about a partially drawn graph. -/
structure Environment where
  mask : String
  library : Bool
  hash : Hash
  emptyFault : Option Fault
  mungeFails : Bool
  deleteFails : Bool
  childFault : Option Fault
  wireFails : Bool
  cleanupFails : Bool
  saveFails : Bool
  directCode : ℤ
  inherited : Inherited

inductive DrawResult where
  | failure (reason : Fault) (state : Saved)
  | hit (old : Netlist Node) (state : Saved)
  | drawn (graph : Netlist Node) (state : Saved)

def finishDraw (e : Environment) (s : Saved) (a : Args) (g : Netlist Node) : DrawResult :=
  if e.cleanupFails then .failure .cleanup s
  else if e.saveFails then .failure .save s
  else .drawn g (saveRecord e.library e.hash (stateArgs a) none)

def redraw (e : Environment) (s : Saved) (a : Args) : DrawResult :=
  let m := readMask a
  let expired := invalidate s
  if e.mungeFails then .failure .munge s
  else if e.deleteFails then .failure .deleteLines expired
  else if m.width.int? = some 0 then finishDraw e expired a empty
  else match m.width.int?,m.bp.int?,m.latency.int? with
    | none,_,_ => .failure .width expired
    | some w,b,l =>
      if w < 0 then .failure .width expired
      else match b,l with
        | none,_ => .failure .point expired
        | _,none => .failure .latency expired
        | some bp,some lat =>
          if lat < 0 then .failure .latency expired
          else if let some err := e.childFault then .failure err expired
          else if e.wireFails then .failure .wiring expired
          else finishDraw e expired a (sourceDrawing
            ⟨w.toNat,bp,e.directCode,lat.toNat,e.inherited⟩ (selectRoute m.factor))

def initializeTap (e : Environment) (s : Saved) (old : Netlist Node) (a : Args) : DrawResult :=
  if e.mask != "fir_tap" then .failure .mask s
  else if let some err := validateWords (readMask a) then .failure err s
  else if let some err := e.emptyFault then .failure err s
  else if firHit s e.hash a then .hit old s
  else redraw e s a

theorem initialization_order (e : Environment) (s : Saved) (g : Netlist Node) (a : Args) :
    initializeTap e s g a =
      if e.mask = "fir_tap" then
        match validateWords (readMask a), e.emptyFault with
        | some err,_ => .failure err s
        | none,some err => .failure err s
        | none,none => if firHit s e.hash a then .hit g s else redraw e s a
      else .failure .mask s := by
  cases h : validateWords (readMask a) <;> cases k : e.emptyFault <;>
    by_cases hm : e.mask = "fir_tap" <;> simp [initializeTap,h,k,hm]

theorem finish_control (e : Environment) (s : Saved) (a : Args) (g : Netlist Node) :
    finishDraw e s a g =
      if e.cleanupFails then .failure .cleanup s
      else if e.saveFails then .failure .save s
      else if e.library then .drawn g ⟨true,none,none,none,some (stateArgs a),true⟩
      else .drawn g ⟨true,some 3,some (e.hash (stateArgs a)),some (stateArgs a),
        some (stateArgs a),true⟩ := by
  simp only [finishDraw,save_fields]
  split_ifs <;> rfl

theorem redraw_control (e : Environment) (s : Saved) (a : Args) :
    let exp := invalidate s
    let m := readMask a
    redraw e s a =
      if e.mungeFails then .failure .munge s
      else if e.deleteFails then .failure .deleteLines exp
      else if m.width.int? = some 0 then finishDraw e exp a empty
      else if m.width.int? = none ∨ m.width.int?.getD 0 < 0 then .failure .width exp
      else if m.bp.int? = none then .failure .point exp
      else if m.latency.int? = none ∨ m.latency.int?.getD 0 < 0 then .failure .latency exp
      else match e.childFault with
      | some err => .failure err exp
      | none =>
        if e.wireFails then .failure .wiring exp
        else finishDraw e exp a (sourceDrawing
          ⟨(m.width.int?.getD 0).toNat,m.bp.int?.getD 0,e.directCode,
           (m.latency.int?.getD 0).toNat,e.inherited⟩ (selectRoute m.factor)) := by
  dsimp only [redraw]
  cases (readMask a).width.int? <;> cases (readMask a).bp.int? <;>
    cases (readMask a).latency.int? <;> simp
  cases e.childFault <;> rfl

theorem route_range (r : Route) :
    InRange r ↔ match r with
    | .direct _ => True
    | .wide x => -(2^63) ≤ x ∧ x ≤ 2^64-1 := by
  cases r <;> norm_num [InRange]
  omega

theorem parsed_fields (a : Args) :
    readMask a = ⟨getVar "factor" [a],getVar "coeff_bit_width" [a],
      getVar "coeff_bin_pt" [a],getVar "csp_latency" [a]⟩ := rfl

/-- Even a constant hash cannot make a differently ordered save a hit. -/
theorem fixture_cache_hit (hash : Hash) (snapshot : Args) :
    firHit (saveRecord false hash snapshot none) hash regressionRow = true ↔
      snapshot = [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
        ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
        ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")] := by
  rw [← regression_ordered_key.2.2.2]
  constructor
  · intro h
    exact Option.some.inj ((hit_iff _ _ _).mp h).2.2.2.1
  · rintro rfl
    exact cache_round_trip false hash regressionRow

theorem fixture_cached (e : Environment) (g : Netlist Node)
    (hm : e.mask = "fir_tap") (hv : e.emptyFault = none) :
    let s := saveRecord false e.hash
      [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
       ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
       ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")] none
    initializeTap e s g (maskCallback regressionOverrides) = .hit g s := by
  dsimp only
  rw [regression_ordered_key.2.1, initialization_order]
  have valid : validateWords (readMask regressionRow) = none := rfl
  simp only [hm, ite_true, valid, hv, (fixture_cache_hit e.hash _).mpr rfl]

theorem fixture_drawing (e : Environment) (s : Saved) (g : Netlist Node)
    (hm : e.mask = "fir_tap") (hv : e.emptyFault = none) (miss : firHit s e.hash regressionRow = false)
    (hmn : e.mungeFails = false) (hd : e.deleteFails = false) (hc : e.childFault = none)
    (hw : e.wireFails = false) (hcl : e.cleanupFails = false) (hs : e.saveFails = false) :
    initializeTap e s g regressionRow =
      .drawn (sourceDrawing ⟨18,17,e.directCode,2,e.inherited⟩ (.direct false))
        (saveRecord e.library e.hash
          [("defaults",.defaults),("factor",.decimal "double" "0.12345"),
           ("csp_latency",.integral "double" 2),("coeff_bit_width",.integral "double" 18),
           ("coeff_bin_pt",.integral "double" 17),("coeff_text",.chars "0.12345")] none) := by
  rw [← regression_ordered_key.2.2.2]
  have read : readMask regressionRow = ⟨.decimal "double" "0.12345",.integral "double" 18,
      .integral "double" 17,.integral "double" 2⟩ := rfl
  simp [initializeTap,hm,hv,miss,read,validateWords,selectRoute,redraw,hmn,hd,hc,hw,
    finishDraw,hcl,hs,Edit.int?]

theorem fixture_timing (r : Inherited) (code : ℤ) (i : Inputs) (t : ℕ) :
    let c : Config := ⟨18,17,code,2,r⟩
    let k : TV := ⟨⟨18,.signed,17,false⟩,toBits 18 (fit .saturate true 18 code)⟩
    sourceExecute c (.direct false) i .real t =
      delaySpec 2 (product r.realPrecision k) (i 1) t ∧
    sourceExecute c (.direct false) i .imag t =
      delaySpec 2 (product r.imagPrecision k) (i 2) t ∧
    sourceExecute c (.direct false) i .aOut t = delaySpec 1 id (i 1) t ∧
    sourceExecute c (.direct false) i .bOut t = delaySpec 1 id (i 2) t := by
  dsimp only
  simp only [fun o => source_execution ⟨18,17,code,2,r⟩ (.direct false) i o t trivial,
    execute_correct]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem fresh_execution (e : Environment) (s : Saved) (g : Netlist Node) (a : Args)
    (w l : ℕ) (bp : ℤ) (i : Inputs) (o : Output) (t : ℕ)
    (hm : e.mask = "fir_tap") (hv : e.emptyFault = none) (miss : firHit s e.hash a = false)
    (hmn : e.mungeFails = false) (hd : e.deleteFails = false) (hc : e.childFault = none)
    (hw : e.wireFails = false) (hcl : e.cleanupFails = false) (hs : e.saveFails = false)
    (valid : validateWords (readMask a) = none)
    (width : (readMask a).width.int? = some ((w : ℤ)+1))
    (point : (readMask a).bp.int? = some bp)
    (latency : (readMask a).latency.int? = some (l : ℤ))
    (hr : InRange (selectRoute (readMask a).factor)) :
    let r := selectRoute (readMask a).factor
    let c : Config := ⟨w+1,bp,e.directCode,l,e.inherited⟩
    ∃ graph, initializeTap e s g a =
      .drawn graph (saveRecord e.library e.hash (stateArgs a) none) ∧
      graph.eval i 6 t o.node 1 = spec (folded c r) i o t := by
  refine ⟨sourceDrawing ⟨w+1,bp,e.directCode,l,e.inherited⟩ (selectRoute (readMask a).factor),
    ?_,source_eval _ _ _ _ 0 _ hr⟩
  simp [initializeTap,hm,hv,miss,valid,redraw,width,point,latency,hmn,hd,hc,hw,
    finishDraw,hcl,hs,show ¬(l : ℤ) < 0 by omega,show (w : ℤ)+1 ≠ 0 by omega,show ¬(w : ℤ)+1 < 0 by omega]

/-- Saved umbrella loader and generated mask are distinct. The umbrella holds
an empty launcher, with no tap instance or per-instance override. -/
structure Loader where
  name : String
  sid : ℕ
  ports : List ℕ
  openFcn : String
  postLoadSteps : List String
  defaultsEvaluate : Bool
  defaultsEnabled : Bool
  defaultsCallback : Option String
  dataTypeOverride : String
  activeConfig : String
  savedTap : Bool
  generatedMaskType : String
  maskVariables : String
  styles : String
  callbacks : String
  enable : String
  visible : String
  display : Option String
  selfModifiable : Bool
  deriving DecidableEq

def libraryLoader : Loader :=
  ⟨"Downconverter",6,[],"casper_library_downconverter",
    ["casper_library_downconverter_initialize;","load_system('casper_library_downconverter');"],
    true,true,none,"UseLocalSettings","/simulink/configSet0.xml",false,"fir_tap",
    "factor=@1;csp_latency=@2;coeff_bit_width=@3;coeff_bin_pt=@4;",
    "edit,edit,edit,edit","|||","on,on,on,on","on,on,on,on",none,true⟩

theorem loader_disclosure :
    libraryLoader = ⟨"Downconverter",6,[],"casper_library_downconverter",
      ["casper_library_downconverter_initialize;","load_system('casper_library_downconverter');"],
      true,true,none,"UseLocalSettings","/simulink/configSet0.xml",false,"fir_tap",
      "factor=@1;csp_latency=@2;coeff_bit_width=@3;coeff_bin_pt=@4;",
      "edit,edit,edit,edit","|||","on,on,on,on","on,on,on,on",none,true⟩ := rfl

theorem signal_geometry (c : Config) :
    [(Output.aOut.port,Output.aOut.lane.port,Output.aOut.delay c),
     (Output.bOut.port,Output.bOut.lane.port,Output.bOut.delay c),
     (Output.real.port,Output.real.lane.port,Output.real.delay c),
     (Output.imag.port,Output.imag.lane.port,Output.imag.delay c)] =
    [(1,1,1),(2,2,1),(3,1,c.latency),(4,2,c.latency)] := rfl


/-- The source interpreter follows the expanded graph with sufficient fuel
for the Convert chain even when the coefficient is zero. -/
theorem source_trace_input (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ) :
    traceOrigin (sourceDrawing c r) i (f+1) t l.inputNode 1 =
      (i l.port t).map fun _ => (⟨l,t⟩ : Origin) := by
  have hp : (sourceDrawing c r).prim l.inputNode = some (.inport l.port) := by
    cases l <;> rfl
  cases h : i l.port t <;> simp [traceOrigin,hp,provenanceLane_port,h]

theorem source_trace_mult (c : Config) (r : Route) (i : Inputs) (l : Lane)
    (f t : ℕ) (h : InRange r) :
    traceOrigin (sourceDrawing c r) i (f+5) t l.multNode 1 =
      originHistory i l c.latency t := by
  have hp : (sourceDrawing c r).prim l.multNode = some (multiplier c l) := by
    cases l <;> cases r <;> rfl
  have d : (sourceDrawing c r).driver l.multNode 2 = some (l.inputNode,1) := by
    cases l <;> cases r <;> rfl
  rw [trace_registered _ i _ _ 2 (f+4) t 1 hp (provenance_multiplier_port c l)]
  simp only [multiplier_arity,source_operands c r i l f t h,multiplier_latency,d]
  cases hv : i l.port t <;> simp [hv,primitive_product,source_trace_input,originHistory]

theorem source_trace_register (c : Config) (r : Route) (i : Inputs) (l : Lane) (f t : ℕ) :
    traceOrigin (sourceDrawing c r) i (f+5) t l.registerNode 1 =
      originHistory i l 1 t := by
  have hp : (sourceDrawing c r).prim l.registerNode = some .register := by
    cases l <;> cases r <;> rfl
  have d : (sourceDrawing c r).driver l.registerNode 1 = some (l.inputNode,1) := by
    cases l <;> cases r <;> rfl
  have ins : (sourceDrawing c r).inputsAll i (f+4) l.registerNode 1 t =
      (i l.port t).map fun x => [x] := by
    simp [Netlist.inputsAll,List.range_succ,d,source_input]
    cases i l.port t <;> rfl
  rw [trace_registered _ i _ _ 1 (f+4) t 1 hp rfl]
  simp only [Prim.arity,ins,Prim.latency,d]
  cases hv : i l.port t <;> simp [hv,Prim.evalComb,source_trace_input,originHistory]

theorem source_origin (c : Config) (r : Route) (i : Inputs) (o : Output) (f t : ℕ)
    (h : InRange r) :
    traceOrigin (sourceDrawing c r) i (f+6) t o.node 1 =
      originHistory i o.lane (o.delay c) t := by
  cases o with
  | aOut =>
    show traceOrigin (sourceDrawing c r) i (f+5+1) t .aOut 1 = _
    rw [trace_outport (sourceDrawing c r) i (node := .aOut) (src := .regA)
      (port := 1) (q := 1) (by cases r <;> rfl) (by cases r <;> rfl) (f+5) t 1]
    exact source_trace_register c r i .a f t
  | bOut =>
    show traceOrigin (sourceDrawing c r) i (f+5+1) t .bOut 1 = _
    rw [trace_outport (sourceDrawing c r) i (node := .bOut) (src := .regB)
      (port := 2) (q := 1) (by cases r <;> rfl) (by cases r <;> rfl) (f+5) t 1]
    exact source_trace_register c r i .b f t
  | real =>
    show traceOrigin (sourceDrawing c r) i (f+5+1) t .real 1 = _
    rw [trace_outport (sourceDrawing c r) i (node := .real) (src := .multA)
      (port := 3) (q := 1) (by cases r <;> rfl) (by cases r <;> rfl) (f+5) t 1]
    exact source_trace_mult c r i .a f t h
  | imag =>
    show traceOrigin (sourceDrawing c r) i (f+5+1) t .imag 1 = _
    rw [trace_outport (sourceDrawing c r) i (node := .imag) (src := .multB)
      (port := 4) (q := 1) (by cases r <;> rfl) (by cases r <;> rfl) (f+5) t 1]
    exact source_trace_mult c r i .b f t h

theorem source_progress (c : Config) (r : Route) (i : Inputs) (o : Output) (s : ℕ)
    (h : InRange r) (total : TotalInputs i) :
    ∃ x, i o.lane.port s = some x ∧
      sourceExecute c r i o (s+o.delay c) = some (o.transform (folded c r) x) ∧
      traceOrigin (sourceDrawing c r) i 6 (s+o.delay c) o.node 1 = some ⟨o.lane,s⟩ := by
  obtain ⟨x,hx⟩ := total o.lane s
  obtain ⟨y,hy⟩ := total o.lane (s+o.delay c)
  have d : o.delay (folded c r) = o.delay c := by cases o <;> rfl
  refine ⟨x,hx,?_,?_⟩
  · rw [source_execution _ _ _ _ _ h,execute_correct,spec,d]
    exact delay_delivery _ _ _ _ _ _ hx hy
  · rw [source_origin c r i o 0 _ h]
    simp [originHistory,hx,hy]

theorem class_collision_miss (hash : Hash) (x l w : Edit) (kind other : String)
    (v : ℤ) (ne : kind ≠ other) :
    firHit (saveRecord false hash (stateArgs (callback x l w (.integral kind v))) none)
      hash (callback x l w (.integral other v)) = false := by
  simp [firHit,typedMatch,saveRecord,stateArgs,callback,ne]


/-- Inputs to eval_param for an empty value. Only an evaluated, nonempty
edit calls the expression resolver. -/
inductive Resolution where
  | literal (text : String)
  | expression (scope text mode : String) (result : Option Bool)
  deriving DecidableEq

def resolveEdit (block text : String) (evaluated edit : Bool)
    (slResolve : String → String → String → Option Bool) : Resolution :=
  if text.isEmpty || !evaluated || !edit then .literal text
  else .expression block text "expression" (slResolve text block "expression")

theorem resolution_scope (block text : String) (v d : Bool)
    (resolver : String → String → String → Option Bool) :
    resolveEdit block text v d resolver =
      if text ≠ "" ∧ v = true ∧ d = true
      then .expression block text "expression" (resolver text block "expression")
      else .literal text := by
  cases v <;> cases d <;> simp [resolveEdit]

/-- Project a single empty-value check from block-scoped resolution. -/
def checkResolved (emptyValue evaluated : Bool) : Resolution → Option Fault
  | .literal text => emptyCheck emptyValue evaluated (!text.isEmpty) false none
  | .expression _ text _ resolved => emptyCheck emptyValue evaluated (!text.isEmpty) true resolved

theorem edit_diagnostic (block text : String) (emptyValue v d : Bool)
    (resolver : String → String → String → Option Bool) :
    checkResolved emptyValue v (resolveEdit block text v d resolver) =
      if emptyValue = true ∧ v = true ∧ text ≠ "" then
        if d = true then match resolver text block "expression" with
          | none => some .unresolved
          | some true => none
          | some false => some .emptyMismatch
        else some .emptyMismatch
      else none := by
  rw [resolution_scope]
  by_cases ht : text = "" <;> cases emptyValue <;> cases v <;> cases d <;>
    simp [ht,checkResolved,emptyCheck]

/-- The workspace supplies canonical parent paths, named depth-one block
searches, and the matched-reference comparison on each selected handle. -/
structure Workspace where
  parent : String
  found : String → Found
  sameReference : String → ℕ → Bool
  force : Bool

def planChildren (w : Workspace) (g : Netlist Node) : List Reuse :=
  g.blocks.map fun p =>
    let name := g.name p.1
    reuse w.parent name (w.found name) (w.sameReference p.2.kind) w.force
      (p.1 ∈ [Node.coefficient,.high,.low,.concat,.signedWord,.format])

theorem plan_children (w : Workspace) (c : Config) (r : Route) :
    planChildren w (sourceDrawing c r) =
      (sourceDrawing c r).blocks.map (fun p =>
        reuse w.parent (nodeName p.1) (w.found (nodeName p.1))
          (w.sameReference p.2.kind) w.force
          (match p.1 with
           | .coefficient | .high | .low | .concat | .signedWord | .format => true
           | _ => false)) := by cases r <;> rfl

/-- Flags returned at the child setup boundary. A duplicate is fatal even
with forced reuse. -/
def childSetup (w : Workspace) (g : Netlist Node) (setterFault : Bool) : Option Fault :=
  if (planChildren w g).contains .duplicate then some .multipleChildren
  else if setterFault then some .child else none

theorem child_setup_control (w : Workspace) (g : Netlist Node) (fail : Bool) :
    childSetup w g fail =
      if Reuse.duplicate ∈ planChildren w g then some .multipleChildren
      else if fail = true then some .child else none := by simp [childSetup]

/-- Library masks skip munging. Every other caller disables its link first. -/
inductive MungeAction | skip | disableLink | dumbdown | unmask deriving DecidableEq

def munge (library : Bool) (a : Args) : MungeAction :=
  if library then .skip else
    match getVar "munge" [a] with
    | .chars "dumbdown" => .dumbdown
    | .chars "unmask" => .unmask
    | _ => .disableLink

theorem munge_control (lib : Bool) (a : Args) :
    munge lib a =
      if lib then .skip
      else if getVar "munge" [a] = .chars "dumbdown" then .dumbdown
      else if getVar "munge" [a] = .chars "unmask" then .unmask else .disableLink := by
  unfold munge
  cases getVar "munge" [a] with
  | chars text =>
    by_cases hd : text = "dumbdown" <;> by_cases hu : text = "unmask" <;> simp [hd,hu]
  | _ => simp

/-- The only optional leading key in save_state is a cell. The tap supplies
the ordinary name "defaults" first, so the separate-key shortcut cannot fire. -/
theorem tap_save_writes (s : Saved) (hash : Hash) (eqn cls : Bool) :
    skipSave false none s hash eqn cls = false := rfl

theorem empty_redraw (e : Environment) (s : Saved) (a : Args)
    (hw : (readMask a).width.int? = some 0) (hmn : e.mungeFails = false)
    (hd : e.deleteFails = false) (hcl : e.cleanupFails = false) (hs : e.saveFails = false) :
    redraw e s a =
      .drawn ⟨[],[],nodeName⟩ (saveRecord e.library e.hash (stateArgs a) none) := by
  simp [redraw,hw,hmn,hd,finishDraw,hcl,hs,empty]


/-- Observations at the Simulink boundary for each name and evaluated value.
The checks traverse the *augmented* arguments, stopping at the first error. -/
structure Inspection where
  empty : Edit → Bool
  evaluated : String → Bool
  styleEdit : String → Bool
  rawText : String → String
  resolver : String → String → String → Option Bool

def inspectKey (v : Inspection) (block : String) (key : Args) : Option Fault :=
  key.findSome? fun p =>
    checkResolved (v.empty p.2) (v.evaluated p.1)
      (resolveEdit block (v.rawText p.1) (v.evaluated p.1) (v.styleEdit p.1) v.resolver)

theorem inspect_order (v : Inspection) (block n : String) (x : Edit) (rest : Args) :
    inspectKey v block [] = none ∧
    inspectKey v block ((n,x)::rest) =
      (checkResolved (v.empty x) (v.evaluated n)
        (resolveEdit block (v.rawText n) (v.evaluated n) (v.styleEdit n) v.resolver)).or
          (inspectKey v block rest) := by
  constructor
  · rfl
  · simp [inspectKey,List.findSome?]
    cases checkResolved (v.empty x) (v.evaluated n)
      (resolveEdit block (v.rawText n) (v.evaluated n) (v.styleEdit n) v.resolver) <;> rfl

/-- A pure plan. The initializer observes its child result only on active
redraw after validation, cache miss, munge and deletion. -/
def requestedGraph (e : Environment) (a : Args) : Netlist Node :=
  let m := readMask a
  sourceDrawing ⟨(m.width.int?.getD 0).toNat,m.bp.int?.getD 0,e.directCode,
     (m.latency.int?.getD 0).toNat,e.inherited⟩ (selectRoute m.factor)

def initializeWorkspace (e : Environment) (s : Saved) (old : Netlist Node) (a : Args)
    (v : Inspection) (w : Workspace) (setterFault : Bool) : DrawResult :=
  initializeTap {e with emptyFault := inspectKey v w.parent (stateArgs a),
                         childFault := childSetup w (requestedGraph e a) setterFault}
    s old a

theorem workspace_inputs (e : Environment) (s : Saved) (old : Netlist Node) (a : Args)
    (v : Inspection) (w : Workspace) (fail : Bool) :
    let m := readMask a
    initializeWorkspace e s old a v w fail =
      initializeTap {e with
        emptyFault := inspectKey v w.parent (("defaults",.defaults) :: a ++
          [("coeff_text",.chars (coeffText (m.width.int? != some 0) m.factor))]),
        childFault := childSetup w (sourceDrawing
          ⟨(m.width.int?.getD 0).toNat,m.bp.int?.getD 0,e.directCode,
           (m.latency.int?.getD 0).toNat,e.inherited⟩ (selectRoute m.factor)) fail}
        s old a := rfl

theorem graph_empty_shape : empty.blocks = [] ∧ empty.wires = [] := ⟨rfl,rfl⟩

theorem default_fields :
    ({} : Params).factorText = "1" ∧ ({} : Params).coeffWidth = 0 ∧
    ({} : Params).coeffBP = 24 ∧ ({} : Params).latency = 2 ∧
    ({} : Inherited).realPrecision = .full ∧ ({} : Inherited).imagPrecision = .full ∧
    ({} : Inherited).realEmbedded = false ∧ ({} : Inherited).imagEmbedded = false ∧
    ({} : Inherited).coeffArith = .signed ∧ ({} : Inherited).coeffBool = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Casper.FirTap
