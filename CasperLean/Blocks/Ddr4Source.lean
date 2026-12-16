import Std

/-!
Source-shaped metadata and resolved mask semantics for `xps_library/Memory/ddr4`.
The external correspondence boundary includes MATLAB discovery/regular expressions,
name-collision exceptions, and System Generator interpretation of raw expressions.
The two resolved gateway lists are arbitrary: neither counts nor uniqueness are
silently imposed by this model. Earlier renames survive a later callback error.
-/
namespace Casper.Blocks.Ddr4

def catalogEntry : String := "xps_library/Memory/ddr4"
def sourcePin : String := "399af2dbf3766648359443b6389f79f72bb1368b"

inductive InputPort where
  | din | vld | cmd | addr | dinMask | userRdReady
  deriving DecidableEq

inductive OutputPort where
  | dout | outVld | userCmdReady | ddrFifoReady
  deriving DecidableEq

def inputPorts : List InputPort := [.din, .vld, .cmd, .addr, .dinMask, .userRdReady]
def outputPorts : List OutputPort := [.dout, .outVld, .userCmdReady, .ddrFifoReady]

def inputName : InputPort → String
  | .din => "din"
  | .vld => "vld"
  | .cmd => "cmd"
  | .addr => "addr"
  | .dinMask => "din_mask"
  | .userRdReady => "user_rd_ready"

def outputName : OutputPort → String
  | .dout => "dout"
  | .outVld => "out_vld"
  | .userCmdReady => "user_cmd_ready"
  | .ddrFifoReady => "ddr_fifo_ready"

def inputSuffix (p : InputPort) : String := "ddr4_" ++ inputName p
def outputSuffix (p : OutputPort) : String := "ddr4_" ++ outputName p

/-- The mask stores strings; the callback neither reads nor validates either field. -/
structure MaskConfig where
  fullpath : String
  width : String
  samplePeriod : String
  deriving DecidableEq

def maskDefaults : MaskConfig := ⟨"xps_library/Memory/ddr4", "512", "1"⟩

theorem public_interface :
    inputPorts.map inputName = ["din", "vld", "cmd", "addr", "din_mask", "user_rd_ready"] ∧
    outputPorts.map outputName = ["dout", "out_vld", "user_cmd_ready", "ddr_fifo_ready"] := by
  decide

theorem all_input_ports (p : InputPort) : p ∈ inputPorts := by cases p <;> decide
theorem all_output_ports (p : OutputPort) : p ∈ outputPorts := by cases p <;> decide

theorem mask_defaults : maskDefaults.width = "512" ∧ maskDefaults.samplePeriod = "1" := by
  decide

/-- Six node classes encode all 27 stored blocks without a large enumeration. -/
inductive SourceNode where
  | zero
  | input (p : InputPort)
  | gatewayOut (p : InputPort)
  | terminator (p : InputPort)
  | gatewayIn (p : OutputPort)
  | output (p : OutputPort)
  deriving DecidableEq

def sourceNodes : List SourceNode :=
  [.zero] ++ inputPorts.map .input ++ inputPorts.map .gatewayOut ++
  inputPorts.map .terminator ++ outputPorts.map .gatewayIn ++ outputPorts.map .output

def sourceEdges : List (SourceNode × SourceNode) :=
  inputPorts.flatMap (fun p => [(.input p, .gatewayOut p), (.gatewayOut p, .terminator p)]) ++
  outputPorts.flatMap (fun p => [(.zero, .gatewayIn p), (.gatewayIn p, .output p)])

def inputSid : InputPort → Nat
  | .din => 2 | .vld => 3 | .cmd => 4 | .addr => 5 | .dinMask => 6 | .userRdReady => 485
def gatewayOutSid : InputPort → Nat
  | .din => 217 | .vld => 227 | .cmd => 226 | .addr => 218 | .dinMask => 219 | .userRdReady => 487
def terminatorSid : InputPort → Nat
  | .din => 16 | .vld => 17 | .cmd => 18 | .addr => 19 | .dinMask => 20 | .userRdReady => 486
def gatewayInSid : OutputPort → Nat
  | .dout => 216 | .outVld => 222 | .userCmdReady => 471 | .ddrFifoReady => 488
def outputSid : OutputPort → Nat
  | .dout => 229 | .outVld => 230 | .userCmdReady => 476 | .ddrFifoReady => 489

/-- All suffixes below are relative to the stored SID prefix `261:262:`. -/
def sourceSid : SourceNode → Nat
  | .zero => 9
  | .input p => inputSid p
  | .gatewayOut p => gatewayOutSid p
  | .terminator p => terminatorSid p
  | .gatewayIn p => gatewayInSid p
  | .output p => outputSid p

structure GatewayInMetadata where
  arithType : String
  rawBits : String
  binaryPoint : Nat
  quantization : String
  overflow : String
  periodExpression : String
  defaultValue : Int
  deriving DecidableEq

def gatewayInMetadata (p : OutputPort) : GatewayInMetadata :=
  { arithType := match p with | .dout => "Unsigned" | _ => "Boolean"
    rawBits := match p with | .dout => "8*64" | .outVld => "144" | _ => "8*32"
    binaryPoint := 0
    quantization := "Truncate"
    overflow := "Wrap"
    periodExpression := "sample_period"
    defaultValue := 0 }

theorem source_structure :
    sourceNodes.length = 27 ∧ sourceEdges.length = 20 ∧
    sourceNodes.Nodup ∧ (sourceNodes.map sourceSid).Nodup := by decide

theorem source_nodes_exhaustive (n : SourceNode) : n ∈ sourceNodes := by
  cases n with
  | zero => decide
  | input p => cases p <;> decide
  | gatewayOut p => cases p <;> decide
  | terminator p => cases p <;> decide
  | gatewayIn p => cases p <;> decide
  | output p => cases p <;> decide

theorem source_input_wiring (p : InputPort) :
    (.input p, .gatewayOut p) ∈ sourceEdges ∧
    (.gatewayOut p, .terminator p) ∈ sourceEdges := by cases p <;> decide

theorem source_output_wiring (p : OutputPort) :
    (.zero, .gatewayIn p) ∈ sourceEdges ∧
    (.gatewayIn p, .output p) ∈ sourceEdges := by cases p <;> decide

theorem source_gateway_metadata (p : OutputPort) :
    (gatewayInMetadata p).binaryPoint = 0 ∧
    (gatewayInMetadata p).quantization = "Truncate" ∧
    (gatewayInMetadata p).overflow = "Wrap" ∧
    (gatewayInMetadata p).periodExpression = "sample_period" ∧
    (gatewayInMetadata p).defaultValue = 0 := by cases p <;> decide

namespace Mask

/-- The exact ASCII acceptance ranges in `clear_name.m`. -/
def nameChar (c : Char) : Char :=
  if c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
      (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat then
    '_'
  else c

/-- Single-pass form of repeatedly replacing `__` by `_`. -/
def collapseUnderscores : Bool → List Char → List Char
  | _, [] => []
  | previous, c :: cs =>
      if c = '_' then
        if previous then collapseUnderscores true cs
        else '_' :: collapseUnderscores true cs
      else c :: collapseUnderscores false cs

/-- Safe total translation; recognized appended suffixes keep callback inputs nonempty. -/
def clearName (s : String) : String :=
  let chars := collapseUnderscores false (s.toList.map nameChar)
  let trailing := (chars.reverse.dropWhile (fun c => c == '_')).reverse
  String.ofList (trailing.dropWhile (fun c => c == '_'))

def AsciiNameChar (c : Char) : Prop :=
  (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
  c.toNat = 95 ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)

theorem nameChar_ascii (c : Char) : AsciiNameChar (nameChar c) := by
  unfold nameChar
  split
  · unfold AsciiNameChar
    decide
  · unfold AsciiNameChar
    omega

theorem nameChar_preserves (c : Char) (h : AsciiNameChar c) : nameChar c = c := by
  unfold nameChar
  split
  · unfold AsciiNameChar at h
    omega
  · rfl

theorem nameChar_replaces (c : Char) (h : ¬ AsciiNameChar c) : nameChar c = '_' := by
  unfold nameChar
  split
  · rfl
  · exfalso
    apply h
    unfold AsciiNameChar
    omega

def NoDoubleUnderscore : List Char → Prop
  | [] => True
  | c :: cs => (c = '_' → cs.head? ≠ some '_') ∧ NoDoubleUnderscore cs

/-- Quantified helper correctness: no adjacent underscores and correct continuation state. -/
theorem collapse_normalized (chars : List Char) (previous : Bool) :
    NoDoubleUnderscore (collapseUnderscores previous chars) ∧
    (previous = true → (collapseUnderscores previous chars).head? ≠ some '_') := by
  induction chars generalizing previous with
  | nil => simp [collapseUnderscores, NoDoubleUnderscore]
  | cons c cs ih =>
      have hfalse := ih false
      have htrue := ih true
      cases previous <;> by_cases hc : c = '_' <;>
        simp_all [collapseUnderscores, NoDoubleUnderscore]

theorem clear_name_witness :
    clearName "xps_library/Memory/ddr4_ddr4_din" = "xps_library_Memory_ddr4_ddr4_din" ∧
    clearName "__a//b___ddr4_dout" = "a_b_ddr4_dout" ∧
    clearName "!?_ddr4_cmd" = "ddr4_cmd" := by decide

theorem clear_name_ascii_boundaries :
    nameChar '/' = '_' ∧ nameChar '0' = '0' ∧ nameChar '9' = '9' ∧
    nameChar 'A' = 'A' ∧ nameChar 'Z' = 'Z' ∧ nameChar '_' = '_' ∧
    nameChar '`' = '_' ∧ nameChar 'a' = 'a' ∧ nameChar 'z' = 'z' ∧ nameChar '{' = '_' := by
  decide

/-- `suffix = none` is the resolved unknown-name branch; `path` identifies the exact gateway. -/
structure ResolvedGateway (Port : Type) where
  path : String
  suffix : Option Port

structure Rename where
  path : String
  newName : String
  deriving DecidableEq

structure LoopResult where
  renames : List Rename
  failedPath : Option String
  deriving DecidableEq

def renamed (root : String) (suffix : Port → String) (g : ResolvedGateway Port) (p : Port) : Rename :=
  ⟨g.path, clearName (root ++ "_" ++ suffix p)⟩

def runLoop (root : String) (suffix : Port → String) : List (ResolvedGateway Port) → LoopResult
  | [] => ⟨[], none⟩
  | g :: gs =>
      match g.suffix with
      | none => ⟨[], some g.path⟩
      | some p =>
          let rest := runLoop root suffix gs
          ⟨renamed root suffix g p :: rest.renames, rest.failedPath⟩

/-- Relational contract independent of `runLoop`: retain known renames up to the first unknown. -/
inductive LoopRelation (root : String) (suffix : Port → String) :
    List (ResolvedGateway Port) → List Rename → Option String → Prop where
  | done : LoopRelation root suffix [] [] none
  | reject {g : ResolvedGateway Port} {gs} (unknown : g.suffix = none) :
      LoopRelation root suffix (g :: gs) [] (some g.path)
  | accept {g : ResolvedGateway Port} {gs} {p : Port} {renames} {failure}
      (known : g.suffix = some p) (tail : LoopRelation root suffix gs renames failure) :
      LoopRelation root suffix (g :: gs)
        (⟨g.path, clearName (root ++ "_" ++ suffix p)⟩ :: renames) failure

theorem runLoop_sound (root : String) (suffix : Port → String) (gs : List (ResolvedGateway Port)) :
    LoopRelation root suffix gs (runLoop root suffix gs).renames (runLoop root suffix gs).failedPath := by
  induction gs with
  | nil => exact LoopRelation.done
  | cons g gs ih =>
      cases h : g.suffix with
      | none => simpa [runLoop, h] using (LoopRelation.reject (root := root) (suffix := suffix) (gs := gs) h)
      | some p => simpa [runLoop, h, renamed] using (LoopRelation.accept h ih)

theorem runLoop_complete {root : String} {suffix : Port → String} {gs : List (ResolvedGateway Port)}
    {renames : List Rename} {failure : Option String}
    (h : LoopRelation root suffix gs renames failure) :
    runLoop root suffix gs = ⟨renames, failure⟩ := by
  induction h with
  | done => rfl
  | reject unknown => simp [runLoop, unknown]
  | accept known tail ih => simp [runLoop, known, ih, renamed]

theorem runLoop_contract (root : String) (suffix : Port → String) (gs : List (ResolvedGateway Port))
    (renames : List Rename) (failure : Option String) :
    runLoop root suffix gs = ⟨renames, failure⟩ ↔ LoopRelation root suffix gs renames failure := by
  constructor
  · intro h
    have sound := runLoop_sound root suffix gs
    simpa [h] using sound
  · exact runLoop_complete

inductive Stage where | gatewayOut | gatewayIn
  deriving DecidableEq

structure MaskError where
  stage : Stage
  path : String
  deriving DecidableEq

def errorText (e : MaskError) : String :=
  (match e.stage with | .gatewayOut => "Unknown gateway name: " | .gatewayIn => "Unkown gateway name: ") ++ e.path

structure MaskResult where
  renames : List Rename
  error : Option MaskError
  deriving DecidableEq

def runMask (cfg : MaskConfig) (outs : List (ResolvedGateway InputPort))
    (ins : List (ResolvedGateway OutputPort)) : MaskResult :=
  let first := runLoop cfg.fullpath inputSuffix outs
  match first.failedPath with
  | some path => ⟨first.renames, some ⟨.gatewayOut, path⟩⟩
  | none =>
      let second := runLoop cfg.fullpath outputSuffix ins
      ⟨first.renames ++ second.renames, second.failedPath.map (fun path => ⟨.gatewayIn, path⟩)⟩

inductive MaskRelation (cfg : MaskConfig) (outs : List (ResolvedGateway InputPort))
    (ins : List (ResolvedGateway OutputPort)) : MaskResult → Prop where
  | outError {rs path}
      (first : LoopRelation cfg.fullpath inputSuffix outs rs (some path)) :
      MaskRelation cfg outs ins ⟨rs, some ⟨.gatewayOut, path⟩⟩
  | inError {rs ts path}
      (first : LoopRelation cfg.fullpath inputSuffix outs rs none)
      (second : LoopRelation cfg.fullpath outputSuffix ins ts (some path)) :
      MaskRelation cfg outs ins ⟨rs ++ ts, some ⟨.gatewayIn, path⟩⟩
  | success {rs ts}
      (first : LoopRelation cfg.fullpath inputSuffix outs rs none)
      (second : LoopRelation cfg.fullpath outputSuffix ins ts none) :
      MaskRelation cfg outs ins ⟨rs ++ ts, none⟩

theorem runMask_sound (cfg : MaskConfig) (outs : List (ResolvedGateway InputPort))
    (ins : List (ResolvedGateway OutputPort)) : MaskRelation cfg outs ins (runMask cfg outs ins) := by
  have ho := runLoop_sound cfg.fullpath inputSuffix outs
  have hi := runLoop_sound cfg.fullpath outputSuffix ins
  generalize hout : runLoop cfg.fullpath inputSuffix outs = first at ho ⊢
  rcases first with ⟨rs, failure⟩
  cases failure with
  | some path =>
      simpa [runMask, hout] using (MaskRelation.outError (ins := ins) ho)
  | none =>
      generalize hin : runLoop cfg.fullpath outputSuffix ins = second at hi ⊢
      rcases second with ⟨ts, failure⟩
      cases failure with
      | some path => simpa [runMask, hout, hin] using (MaskRelation.inError ho hi)
      | none => simpa [runMask, hout, hin] using (MaskRelation.success ho hi)

theorem runMask_complete {cfg : MaskConfig} {outs : List (ResolvedGateway InputPort)}
    {ins : List (ResolvedGateway OutputPort)} {result : MaskResult}
    (h : MaskRelation cfg outs ins result) : runMask cfg outs ins = result := by
  cases h with
  | outError first => simp [runMask, runLoop_complete first]
  | inError first second => simp [runMask, runLoop_complete first, runLoop_complete second]
  | success first second => simp [runMask, runLoop_complete first, runLoop_complete second]

theorem runMask_contract (cfg : MaskConfig) (outs : List (ResolvedGateway InputPort))
    (ins : List (ResolvedGateway OutputPort)) (result : MaskResult) :
    runMask cfg outs ins = result ↔ MaskRelation cfg outs ins result := by
  constructor
  · intro h
    rw [← h]
    exact runMask_sound cfg outs ins
  · exact runMask_complete

def knownGateway (suffix : Port → String) (p : Port) : ResolvedGateway Port := ⟨suffix p, some p⟩

theorem known_gateways_succeed (root : String) (suffix : Port → String) (ps : List Port) :
    runLoop root suffix (ps.map (knownGateway suffix)) =
      ⟨ps.map (fun p => ⟨suffix p, clearName (root ++ "_" ++ suffix p)⟩), none⟩ := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [knownGateway, runLoop, renamed, ih]

theorem empty_configuration_succeeds (cfg : MaskConfig) : runMask cfg [] [] = ⟨[], none⟩ := rfl

theorem parameterized_success (cfg : MaskConfig) (outs : List InputPort) (ins : List OutputPort) :
    (runMask cfg (outs.map (knownGateway inputSuffix)) (ins.map (knownGateway outputSuffix))).error = none ∧
    (runMask cfg (outs.map (knownGateway inputSuffix)) (ins.map (knownGateway outputSuffix))).renames.length =
      outs.length + ins.length := by
  simp [runMask, known_gateways_succeed]

theorem unknown_out_has_priority (cfg : MaskConfig) (path : String)
    (outs : List (ResolvedGateway InputPort)) (ins : List (ResolvedGateway OutputPort)) :
    runMask cfg (⟨path, none⟩ :: outs) ins = ⟨[], some ⟨.gatewayOut, path⟩⟩ := rfl

theorem unknown_in_after_renames (cfg : MaskConfig) (outs : List InputPort) (path : String)
    (ins : List (ResolvedGateway OutputPort)) :
    runMask cfg (outs.map (knownGateway inputSuffix)) (⟨path, none⟩ :: ins) =
      ⟨outs.map (fun p => ⟨inputSuffix p, clearName (cfg.fullpath ++ "_" ++ inputSuffix p)⟩),
        some ⟨.gatewayIn, path⟩⟩ := by
  simp [runMask, known_gateways_succeed, runLoop]

theorem parameters_not_validated (cfg : MaskConfig) (width period : String)
    (outs : List (ResolvedGateway InputPort)) (ins : List (ResolvedGateway OutputPort)) :
    runMask { cfg with width := width, samplePeriod := period } outs ins = runMask cfg outs ins := rfl

theorem error_spelling (path : String) :
    errorText ⟨.gatewayOut, path⟩ = "Unknown gateway name: " ++ path ∧
    errorText ⟨.gatewayIn, path⟩ = "Unkown gateway name: " ++ path := ⟨rfl, rfl⟩

end Mask

namespace Gateway

/-- The Python regular expression preserves only ASCII letters and digits.
Underscores become the same run separator used by the mask helper. -/
def alphanumeric (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def nameChar (c : Char) : Char := if alphanumeric c then c else '_'

def cleanName (s : String) : String :=
  let chars := Mask.collapseUnderscores false (s.toList.map nameChar)
  let trailing := (chars.reverse.dropWhile (fun c => c == '_')).reverse
  String.ofList (trailing.dropWhile (fun c => c == '_'))

inductive Port where
  | input (p : InputPort)
  | output (p : OutputPort)
  deriving DecidableEq

def suffix : Port → String
  | .input p => inputSuffix p
  | .output p => outputSuffix p

/-- All ten DDR4 calls use clean_stem=False, so the suffix precedes cleanup. -/
def candidate (sourcePath : String) (port : Port) : String :=
  cleanName (sourcePath ++ "_" ++ suffix port)

def maskName (sourcePath : String) (port : Port) : String :=
  Mask.clearName (sourcePath ++ "_" ++ suffix port)

/-- Successful role-specific register_gateway results. Global claim allocation,
collision avoidance, callback errors and later token binding are external. -/
abbrev Bindings := Port → Option String

def noBindings : Bindings := fun _ => none

def registeredBindings (references : Port → String) : Bindings :=
  fun port => some (references port)

def signal (sourcePath : String) (bindings : Bindings) (port : Port) : String :=
  (bindings port).getD (candidate sourcePath port)

/-- Independent mask spelling is the fallback in the public reference contract. -/
def referenceSpec (sourcePath : String) (bindings : Bindings) (port : Port) : String :=
  match bindings port with
  | some reference => reference
  | none => maskName sourcePath port

theorem name_character_agreement (c : Char) : nameChar c = Mask.nameChar c := by
  by_cases ha : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
      (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)
  · have hbad : ¬ (c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
        (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat) := by omega
    simp [nameChar, Mask.nameChar, alphanumeric, ha, hbad]
  · by_cases hu : c = '_'
    · simp [nameChar, Mask.nameChar, alphanumeric, hu]
    · have hn : c.toNat ≠ 95 := by
        intro he
        exact hu (Char.toNat_inj.mp he)
      have hbad : c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
        (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat := by omega
      simp [nameChar, Mask.nameChar, alphanumeric, ha, hbad]

theorem normalization_agreement (path : String) : cleanName path = Mask.clearName path := by
  have hm : path.toList.map nameChar = path.toList.map Mask.nameChar :=
    List.map_congr_left (fun c _ => name_character_agreement c)
  unfold cleanName Mask.clearName
  rw [hm]

theorem naming_contract (sourcePath : String) (port : Port) :
    candidate sourcePath port = maskName sourcePath port :=
  normalization_agreement _

theorem reference_contract (sourcePath : String) (bindings : Bindings) (port : Port) :
    signal sourcePath bindings port = referenceSpec sourcePath bindings port := by
  unfold signal referenceSpec
  cases bindings port with
  | none => exact naming_contract sourcePath port
  | some reference => rfl

theorem registered_reference (sourcePath : String) (references : Port → String) (port : Port) :
    signal sourcePath (registeredBindings references) port = references port := rfl

theorem unregistered_reference (sourcePath : String) (port : Port) :
    signal sourcePath noBindings port = maskName sourcePath port :=
  naming_contract sourcePath port

theorem input_rename_agreement (sourcePath : String) (gateway : Mask.ResolvedGateway InputPort)
    (port : InputPort) :
    (Mask.renamed sourcePath inputSuffix gateway port).newName =
      candidate sourcePath (.input port) :=
  (naming_contract sourcePath (.input port)).symm

theorem output_rename_agreement (sourcePath : String) (gateway : Mask.ResolvedGateway OutputPort)
    (port : OutputPort) :
    (Mask.renamed sourcePath outputSuffix gateway port).newName =
      candidate sourcePath (.output port) :=
  (naming_contract sourcePath (.output port)).symm

theorem punctuation_names_agree :
    candidate "///top--ddr4__" (.input .din) = "top_ddr4_ddr4_din" ∧
    candidate "///top--ddr4__" (.output .userCmdReady) = "top_ddr4_ddr4_user_cmd_ready" ∧
    candidate "///---___" (.output .dout) = "ddr4_dout" := by decide

end Gateway
end Casper.Blocks.Ddr4
