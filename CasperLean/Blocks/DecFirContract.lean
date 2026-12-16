import CasperLean.Blocks.DecFirModel
import CasperLean.Core.Ports

/-! Public two-port observation, finite executions, and operational register
state. The specification uses direct input-event indices and the independently
defined delay rule. No output premise is used to establish correctness. -/
namespace Casper.DecFir

structure Output where
  sync : Bool
  data : Sample
  deriving DecidableEq, Repr

def execute (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (t : Nat) : Output :=
  ⟨syncExecute c sync t, dataExecute c r x t⟩

def specification (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (t : Nat) : Output :=
  ⟨syncSpec c sync t, dataSpecification c r x t⟩

def runPrefix (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (clocks : Nat) : List Output :=
  (List.range clocks).map (execute c r x sync)

def specificationPrefix (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (clocks : Nat) : List Output :=
  (List.range clocks).map (specification c r x sync)

/-- All public ports, all parameter values and arbitrary histories, at every
clock. Validity is separately proved for every successful source resolution. -/
theorem execute_correct (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (t : Nat) :
    execute c r x sync t = specification c r x sync t := by
  simp only [execute, specification, data_execute_correct, sync_execute_correct]

theorem run_prefix_correct (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (clocks : Nat) :
    runPrefix c r x sync clocks = specificationPrefix c r x sync clocks := by
  unfold runPrefix specificationPrefix
  apply List.map_congr_left
  intro t _
  exact execute_correct c r x sync t

theorem run_prefix_length (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (sync : Nat → Bool) (clocks : Nat) :
    (runPrefix c r x sync clocks).length = clocks := by
  simp [runPrefix]

theorem input_age_causal (x y : Inputs) (frame age lane : Nat) (side : Side)
    (h : ∀ lane side s, s ≤ frame → x lane side s = y lane side s) :
    inputAtAge x age lane side frame = inputAtAge y age lane side frame := by
  unfold inputAtAge
  by_cases early : frame < age
  · simp [early]
  · simp [early, h lane side (frame - age) (by omega)]

theorem tap_frame_causal (c : Config) (r : ArithmeticResolution) (x y : Inputs)
    (col lane frame : Nat) (side : Side)
    (h : ∀ lane side s, s ≤ frame → x lane side s = y lane side s) :
    tapFrame c r x col lane side frame = tapFrame c r y col lane side frame := by
  simp only [tapFrame, input_age_causal x y frame _ _ _ h]

theorem column_frame_causal (c : Config) (r : ArithmeticResolution) (x y : Inputs)
    (col frame : Nat) (side : Side)
    (h : ∀ lane side s, s ≤ frame → x lane side s = y lane side s) :
    columnFrame c r x col side frame = columnFrame c r y col side frame := by
  simp only [columnFrame, tap_frame_causal c r x y _ _ frame _ h]

theorem sum_frame_causal (c : Config) (r : ArithmeticResolution) (x y : Inputs)
    (frame : Nat) (side : Side)
    (h : ∀ lane side s, s ≤ frame → x lane side s = y lane side s) :
    sumFrame c r x side frame = sumFrame c r y side frame := by
  simp only [sumFrame, column_frame_causal c r x y _ frame _ h]

theorem frame_result_causal (c : Config) (r : ArithmeticResolution) (x y : Inputs)
    (frame : Nat)
    (h : ∀ lane side s, s ≤ frame → x lane side s = y lane side s) :
    frameResult c r x frame = frameResult c r y frame := by
  simp only [frameResult, componentFrame, sum_frame_causal c r x y frame _ h]

theorem data_execute_causal (c : Config) (r : ArithmeticResolution) (x y : Inputs)
    (t : Nat) (h : ∀ lane side s, s ≤ t → x lane side s = y lane side s) :
    dataExecute c r x t = dataExecute c r y t := by
  rw [data_execute_correct, data_execute_correct]
  unfold dataSpecification
  by_cases early : t < c.pipelineDepth
  · simp [early]
  · simp only [ite_eq_right early]
    apply frame_result_causal
    intro lane side s hs
    exact h lane side s (by omega)

/-- No continuation beyond a finite input prefix changes that prefix's
observable execution. This covers zero pipeline latencies as well. -/
theorem run_prefix_consistent (c : Config) (r : ArithmeticResolution)
    (x y : Inputs) (sx sy : Nat → Bool) (clocks : Nat)
    (dataAgree : ∀ lane side s, s < clocks → x lane side s = y lane side s)
    (syncAgree : ∀ s, s < clocks → sx s = sy s) :
    runPrefix c r x sx clocks = runPrefix c r y sy clocks := by
  unfold runPrefix
  apply List.map_congr_left
  intro t ht
  have timeBound := List.mem_range.mp ht
  have hd : dataExecute c r x t = dataExecute c r y t := by
    apply data_execute_causal
    intro lane side s hs
    exact dataAgree lane side s (by omega)
  have hs : syncExecute c sx t = syncExecute c sy t := by
    apply sync_execute_causal
    intro s hst
    exact syncAgree s (by omega)
  simp only [execute, hd, hs]

/-- Sync is a separately processed sideband; it never clears FIR history. -/
theorem sync_does_not_reset_data (c : Config) (r : ArithmeticResolution)
    (x : Inputs) (sx sy : Nat → Bool) (t : Nat) :
    (execute c r x sx t).data = (execute c r x sy t).data := rfl

theorem pack_sample_shape (c : Config) (a b : Sample) (token : Token)
    (h : combineSamples (packValue c) a b = some token) :
    token.value.format = ⟨2 * c.outWidth, false, 0⟩ ∧
      token.value.bits < 2 ^ (2 * c.outWidth) := by
  cases a with
  | none => simp [combineSamples] at h
  | some av =>
    cases b with
    | none => simp [combineSamples] at h
    | some bv =>
      change some ⟨packValue c av.value bv.value, av.origins ++ bv.origins⟩ = some token at h
      have heq := Option.some.inj h
      cases heq
      exact ⟨rfl, pack_canonical c av.value bv.value⟩

/-- Every present output has exactly the source's unsigned real-high complex
packing, irrespective of intermediate widths, signs or conversion choices. -/
theorem data_output_shape (c : Config) (r : ArithmeticResolution) (x : Inputs)
    (t : Nat) (token : Token) (h : dataExecute c r x t = some token) :
    token.value.format = ⟨2 * c.outWidth, false, 0⟩ ∧
      token.value.bits < 2 ^ (2 * c.outWidth) := by
  exact pack_sample_shape c _ _ token h

/-- Every delay site in the represented circuit uses this operational
register bank, with simultaneous next-state updates. -/
def registerState (depth : Nat) (x : Signal) (t : Nat) : Fin depth → Sample :=
  Casper.FirDblTap.stageState none depth x t

theorem register_state_initial (depth : Nat) (x : Signal) :
    registerState depth x 0 = fun _ => none :=
  Casper.FirDblTap.stageState_initial none depth x

theorem register_state_transition (depth : Nat) (x : Signal) (t : Nat) :
    registerState depth x (t + 1) =
      Casper.FirDblTap.nextStageState (x t) (registerState depth x t) :=
  Casper.FirDblTap.stageState_step none depth x t

theorem register_state_closed (depth : Nat) (x : Signal) (t : Nat) (i : Fin depth) :
    registerState depth x t i =
      if t < i.val + 1 then none else x (t - (i.val + 1)) :=
  Casper.FirDblTap.pipeline_eq_delayed none (i.val + 1) x t

theorem register_state_output (depth : Nat) (x : Signal) (t : Nat)
    (positive : 0 < depth) :
    pipe depth x t = registerState depth x t ⟨depth - 1, by omega⟩ :=
  Casper.FirDblTap.pipeline_lastStage none depth x t positive

/-- The formal coefficient selector is the source's reversed lane slice. -/
theorem coefficient_source_correspondence (c : Config) (col lane : Nat) :
    coefficientIndex c col lane = sourceCoefficientIndex c col lane := rfl

theorem forward_source_register (x : Inputs) (col lane : Nat) (side : Side) :
    frontExecute x (col + 1) lane side = pipe 1 (frontExecute x col lane side) := rfl

theorem backward_source_register (c : Config) (x : Inputs)
    (col lane : Nat) (side : Side) (within : col + 1 < c.columns) :
    backExecute c x col lane side = pipe 1 (backExecute c x (col + 1) lane side) := by
  unfold backExecute
  have hd : c.columns - 1 - col = (c.columns - 1 - (col + 1)) + 1 := by omega
  rw [hd, forwardChain]

theorem backward_source_return (c : Config) (x : Inputs) (lane : Nat) (side : Side) :
    backExecute c x (c.columns - 1) lane side =
      frontExecute x c.columns (c.lanes - 1 - lane) side := by
  simp [backExecute, frontExecute, forwardChain]

/-- There is exactly one output clock for each source frame, and those clocks
strictly preserve order. Shared FIR history across frames remains intentional. -/
theorem delivery_clock_unique (c : Config) (first second : Nat) :
    first + c.pipelineDepth = second + c.pipelineDepth ↔ first = second := by omega

theorem delivery_clock_order (c : Config) (first second : Nat) :
    first + c.pipelineDepth < second + c.pipelineDepth ↔ first < second := by omega

theorem backward_age_source_correspondence (c : Config) (col : Nat)
    (within : col < c.columns) :
    c.columns + (c.columns - 1 - col) = backwardFrameAge c col := by
  unfold backwardFrameAge
  omega

/-- Both summation-tree sync outputs have the same input and register depth;
the parent chooses the real tree's sideband for public port 1. -/
theorem source_sync_alignment (c : Config) (sx : Nat → Bool) (t : Nat) :
    syncExecute c sx t =
      Casper.FirDblTap.pipeline false c.outerLatency (syncPreExecute c sx) t := rfl

theorem source_output_metadata_correspondence (c : Config) :
    (sourceOutputMetadata c).packedWidth = 2 * c.outWidth ∧
    (sourceOutputMetadata c).packedSigned = false ∧
    (sourceOutputMetadata c).packedBP = 0 ∧
    (sourceOutputMetadata c).channelWidth = (outputFormat c).width ∧
    (sourceOutputMetadata c).channelBP = (outputFormat c).bp ∧
    (sourceOutputMetadata c).realIsHigh = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! Evaluated callback and get_var. Scalar class is retained for same_values
even where the local arithmetic reads the value as a double. -/
inductive Argument
  | number (kind : String) (n : Int)
  | vector (kind : String) (shape : Option (Nat × Nat)) (values : List DecimalCoeff)
  | text (s : String)
  | invalid (identity : String)
  deriving DecidableEq, Repr

abbrev Arguments := List (String × Argument)

structure Fields where
  lanes : Argument
  coefficients : Argument
  bits : Argument
  point : Argument
  quant : Argument
  add : Argument
  mult : Argument
  conv : Argument
  width : Argument
  bp : Argument
  absorb : Argument
  impl : Argument
  shift : Argument
  deriving DecidableEq, Repr

def callback (f : Fields) : Arguments :=
  [("n_inputs",f.lanes),("coeff",f.coefficients),("n_bits",f.bits),("n_bits_bp",f.point),
   ("quantization",f.quant),("add_latency",f.add),("mult_latency",f.mult),("conv_latency",f.conv),
   ("coeff_bit_width",f.width),("coeff_bin_pt",f.bp),("absorb_adders",f.absorb),
   ("adder_imp",f.impl),("lshift",f.shift)]

def fallbackArgs : Arguments :=
  [("n_inputs",.number "double" 1),("n_bits",.number "double" 8),("n_bits_bp",.number "double" 7),
   ("coeff",.vector "double" none [⟨3602879701896397,36028797018963968⟩]),("lshift",.number "double" 1),
   ("quantization",.text "Round  (unbiased: +/- Inf)"),("add_latency",.number "double" 1),
   ("mult_latency",.number "double" 2),("conv_latency",.number "double" 2),
   ("coeff_bit_width",.number "double" 25),("coeff_bin_pt",.number "double" 24),
   ("absorb_adders",.text "on"),("adder_imp",.text "DSP48")]

def getVar (args : Arguments) (key : String) : Argument :=
  (args.lookup key).getD ((fallbackArgs.lookup key).getD (.invalid "NaN"))

def readFields (a : Arguments) : Fields :=
  ⟨getVar a "n_inputs",getVar a "coeff",getVar a "n_bits",getVar a "n_bits_bp",
   getVar a "quantization",getVar a "add_latency",getVar a "mult_latency",getVar a "conv_latency",
   getVar a "coeff_bit_width",getVar a "coeff_bin_pt",getVar a "absorb_adders",
   getVar a "adder_imp",getVar a "lshift"⟩

def numberOf : Argument → Option Int
  | .number _ n => some n
  | _ => none

def parseQuant : Argument → Option Quantization
  | .text "Truncate" => some .truncate
  | .text "Round  (unbiased: +/- Inf)" => some .tiesAway
  | .text "Round  (unbiased: Even Values)" => some .tiesEven
  | _ => none

def parseImpl : Argument → Option AdderImpl
  | .text "Behavioral" => some .behavioral
  | .text "Fabric" => some .fabric
  | .text "DSP48" => some .dsp48
  | _ => none

def parseSwitch : Argument → Option Bool
  | .text "on" => some true
  | .text "off" => some false
  | _ => none

def parseFields (f : Fields) (hasShift hasPoint : Bool) : Option RawConfig := do
  let n ← numberOf f.lanes
  if n = 0 then return maskDefaults
  let w ← numberOf f.width
  let .vector kind shape xs := f.coefficients | none
  let bits ← numberOf f.bits
  let point ← if hasPoint then (numberOf f.point).map some else some none
  let shift ← if hasShift then (numberOf f.shift).map some else some none
  let q ← parseQuant f.quant
  let a ← numberOf f.add
  let m ← numberOf f.mult
  let v ← numberOf f.conv
  let b ← parseSwitch f.absorb
  let k ← parseImpl f.impl
  let bp := numberOf f.bp
  return { nInputs := n, coeffs := xs, coeffKind := kind, coeffShape := shape,
           pointValid := bp.isSome, outWidth := bits, outBP := point, coeffWidth := w,
           coeffBP := bp.getD 0, addLatency := a, multLatency := m, convLatency := v,
           lshift := shift, quantization := q, absorbAdders := b, adderImpl := k }

theorem callback_arguments (f : Fields) (extra : Arguments) :
    callback f = [("n_inputs",f.lanes),("coeff",f.coefficients),("n_bits",f.bits),
      ("n_bits_bp",f.point),("quantization",f.quant),("add_latency",f.add),
      ("mult_latency",f.mult),("conv_latency",f.conv),("coeff_bit_width",f.width),
      ("coeff_bin_pt",f.bp),("absorb_adders",f.absorb),("adder_imp",f.impl),("lshift",f.shift)] ∧
    readFields (callback f ++ extra) = f := ⟨rfl,rfl⟩

theorem fallback_arguments :
    fallbackArgs = [("n_inputs",.number "double" 1),("n_bits",.number "double" 8),
      ("n_bits_bp",.number "double" 7),("coeff",.vector "double" none
        [⟨3602879701896397,36028797018963968⟩]),("lshift",.number "double" 1),
      ("quantization",.text "Round  (unbiased: +/- Inf)"),("add_latency",.number "double" 1),
      ("mult_latency",.number "double" 2),("conv_latency",.number "double" 2),
      ("coeff_bit_width",.number "double" 25),("coeff_bin_pt",.number "double" 24),
      ("absorb_adders",.text "on"),("adder_imp",.text "DSP48")] ∧
    parseFields (readFields []) true true = some fallbackDefaults ∧
    getVar [] "unlisted" = .invalid "NaN" := by decide

theorem first_key (a : Arguments) (k k' : String) (v : Argument) (h : k' ≠ k) :
    getVar ((k,v)::a) k = v ∧ getVar ((k',v)::a) k = getVar a k := by
  simp [getVar, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem popup_choices :
    parseQuant (.text "Truncate") = some .truncate ∧
    parseQuant (.text "Round  (unbiased: +/- Inf)") = some .tiesAway ∧
    parseQuant (.text "Round  (unbiased: Even Values)") = some .tiesEven ∧
    parseImpl (.text "Behavioral") = some .behavioral ∧ parseImpl (.text "Fabric") = some .fabric ∧
    parseImpl (.text "DSP48") = some .dsp48 ∧ parseSwitch (.text "off") = some false ∧
    parseSwitch (.text "on") = some true ∧ parseSwitch (.text "") = none ∧
    parseImpl (.text "") = none ∧ parseQuant (.text "") = none := by decide

theorem parsed_parameters (n bits bp a m v w cb shift : Int) (kind cls : String)
    (xs : List DecimalCoeff) (shape : Option (Nat × Nat)) (hs hp : Bool) (hn : n ≠ 0)
    (q b k : Argument) (mode : Quantization) (enable : Bool) (imp : AdderImpl)
    (hq : parseQuant q = some mode) (hb : parseSwitch b = some enable)
    (hk : parseImpl k = some imp) :
    parseFields ⟨.number cls n, .vector kind shape xs, .number cls bits, .number cls bp,
      q, .number cls a, .number cls m, .number cls v, .number cls w, .number cls cb,
      b,k,.number cls shift⟩ hs hp = some {
        nInputs := n
        coeffs := xs
        coeffKind := kind
        coeffShape := shape
        outWidth := bits
        outBP := if hp then some bp else none
        coeffWidth := w
        coeffBP := cb
        addLatency := a
        multLatency := m
        convLatency := v
        lshift := if hs then some shift else none
        quantization := mode
        absorbAdders := enable
        adderImpl := imp } := by
  cases hs <;> cases hp <;> simp [parseFields,numberOf,hn,hq,hb,hk]

theorem parse_errors (f : Fields) (s p : Bool) (id : String) :
    parseFields { f with lanes := .invalid id } s p = none ∧
    parseFields { f with lanes := .number "logical" 0 } s p = some maskDefaults := ⟨rfl,rfl⟩

inductive KeyCell
  | defaults (values : Arguments)
  | arg (v : Argument)
  | expression (text : List Literal)
  deriving DecidableEq, Repr

abbrev Key := List (String × KeyCell)
abbrev HashFn := Key → Nat

def coefficientText (r : RawConfig) : List Literal :=
  if r.nInputs = 0 then [] else r.sourceCoeffs.map (serialize r.coeffKind)

def stateArgs (a : Arguments) (r : RawConfig) : Key :=
  [("defaults",.defaults fallbackArgs), ("fir_draw_version",.arg (.number "double" 4))] ++
    a.map (fun x => (x.1,.arg x.2)) ++ [("coeff_text",.expression (coefficientText r))]

theorem ordered_key (a : Arguments) (r : RawConfig) :
    stateArgs a r = [("defaults",.defaults fallbackArgs),
      ("fir_draw_version",.arg (.number "double" 4))] ++
      a.map (fun (name,x) => (name,.arg x)) ++
      [("coeff_text",.expression (if r.nInputs = 0 then []
        else r.coeffs.map (serialize r.coeffKind)))] := rfl

structure Saved where
  version : Option Nat
  state : Option Nat
  snapshot : Option Key
  parameters : Option Key
  persistent : Bool
  deriving DecidableEq, Repr

/-- Parameters are stored as a write log. MATLAB setfield is last-write wins. -/
def cacheHit (hash : HashFn) (s : Saved) (a : Arguments) (r : RawConfig) : Bool :=
  let key := stateArgs a r
  s.version == some 3 && s.state == some (hash key) && s.snapshot == some key &&
    s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") ==
      some (.expression (coefficientText r))

def saveState (hash : HashFn) (library : Bool) (key : Key) : Saved :=
  if library then ⟨none,none,none,some key,true⟩
  else ⟨some 3,some (hash key),some key,some key,true⟩

def invalidate (s : Saved) : Saved :=
  if s.state.isSome && s.parameters.isSome then {s with state := none} else s

theorem typed_cache_iff (hash : HashFn) (s : Saved) (a : Arguments) (r : RawConfig) :
    cacheHit hash s a r = true ↔ s.version = some 3 ∧
      s.state = some (hash (stateArgs a r)) ∧ s.snapshot = some (stateArgs a r) ∧
      s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") =
        some (.expression (coefficientText r)) := by
  simp [cacheHit, and_assoc]

theorem saved_snapshot (hash : HashFn) (a : Arguments) (r : RawConfig) :
    let key := stateArgs a r
    saveState hash true key = ⟨none,none,none,some key,true⟩ ∧
    saveState hash false key = ⟨some 3,some (hash key),some key,some key,true⟩ ∧
    cacheHit hash (saveState hash true key) a r = false ∧
    cacheHit hash (saveState hash false key) a r = true := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp [typed_cache_iff, saveState, stateArgs]

theorem collision_rejected (hash : HashFn) (a b : Arguments) (r t : RawConfig)
    (h : a ≠ b) : cacheHit hash (saveState hash false (stateArgs a r)) b t = false := by
  have hinj : Function.Injective (fun x : String × Argument => (x.1,KeyCell.arg x.2)) := by
    intro x y he
    cases x
    cases y
    simp_all
  have hne : stateArgs a r ≠ stateArgs b t := by
    intro he
    simp only [stateArgs, List.cons_append, List.nil_append, List.cons.injEq, true_and] at he
    have hh := congrArg List.dropLast he
    simp only [List.dropLast_concat] at hh
    exact h ((List.map_inj_right (f := fun x : String × Argument => (x.1,KeyCell.arg x.2)) (fun _ _ eq => hinj eq)).mp hh)
  simp [saveState, cacheHit, hne]

theorem invalidation_contract (s : Saved) (hash : HashFn) (a : Arguments) (r : RawConfig) :
    cacheHit hash (invalidate s) a r = false ∧
    invalidate s = if s.parameters.isSome then { s with state := none } else s := by
  cases s with
  | mk v st k ps p =>
    cases st <;> cases ps <;> simp [invalidate,cacheHit]

/-- The empty evaluated edit check in same_state uses slResolve. Its result
is represented by the optional emptiness of the resolved expression. -/
def evaluationOK (empty evaluated edit nonempty : Bool) (resolvedEmpty : Option Bool) : Bool :=
  if empty && evaluated && nonempty then edit && resolvedEmpty == some true else true

theorem evaluated_edits (e a d t : Bool) (r : Option Bool) :
    evaluationOK e a d t r = true ↔ (e = true ∧ a = true ∧ t = true → d = true ∧ r = some true) := by
  cases e <;> cases a <;> cases d <;> cases t <;> simp [evaluationOK]

def runCallback (mask ok hasShift hasPoint library failed : Bool)
    (a : Arguments) (hash : HashFn) (s : Saved) : InitResult × Saved :=
  if !mask then (.maskMismatch,s) else
  match parseFields (readFields a) hasShift hasPoint with
  | none => (.evaluationFailure,s)
  | some r =>
    let result := initializeModel true ok (cacheHit hash s a r) r
    match result with
    | .draw (.adapterError _) => (result,invalidate s)
    | .draw _ => if failed then (.rewireFailure,invalidate s)
                 else (result,saveState hash library (stateArgs a r))
    | _ => (result,s)

theorem callback_lifecycle (ok hs hp lib failed : Bool) (a : Arguments) (hash : HashFn)
    (s : Saved) (r : RawConfig) (h : parseFields (readFields a) hs hp = some r) :
    runCallback true ok hs hp lib failed a hash s =
      match validate r with
      | some e => (.rejected e,s)
      | none =>
        if !ok then (.evaluationFailure,s)
        else if cacheHit hash s a r then (.keepExisting,s)
        else match resolve r with
          | .adapterError e => (.draw (.adapterError e),invalidate s)
          | out => if failed then (.rewireFailure,invalidate s)
                   else (.draw out,saveState hash lib (stateArgs a r)) := by
  cases hv : validate r <;> cases ok <;> cases hc : cacheHit hash s a r <;>
    simp [runCallback, h, initializeModel, hv, hc]
  cases resolve r <;> rfl

theorem callback_errors (ok hs hp lib failed : Bool) (a : Arguments) (hash : HashFn)
    (s : Saved) (h : parseFields (readFields a) hs hp = none) :
    runCallback false ok hs hp lib failed a hash s = (.maskMismatch,s) ∧
    runCallback true ok hs hp lib failed a hash s = (.evaluationFailure,s) := by
  simp [runCallback,h]

end Casper.DecFir

namespace Casper.DecFir
namespace Simulink
open Casper.Simulink

abbrev Formats (c : Config) := Fin c.lanes → Side → Format

def inputs (c : Config) (f : Formats c) : Ports :=
  ⟨Fin c.lanes × Side, fun i => FirDblTap.Simulink.pin (f i.1 i.2), true⟩

def outputs (c : Config) : Ports := single (packed (2 * c.outWidth))

def encode {c : Config} {f : Formats c} (x : Stream (inputs c f)) : Inputs :=
  fun i side t => if h : i < c.lanes then
    some ⟨f ⟨i, h⟩ side, ((x t).data (⟨i, h⟩, side)).toNat⟩
  else none

def frame (c : Config) (y : Output) : PortFrame (outputs c) :=
  ⟨fun _ => BitVec.ofNat _ ((y.data.map fun e => e.value.bits).getD 0), y.sync⟩

def block (c : Config) (r : ArithmeticResolution) (f : Formats c) :
    SimulinkBlock (inputs c f) (outputs c) :=
  ⟨fun x t => frame c (execute c r (encode x) (pulses x) t)⟩

theorem spec (c : Config) (r : ArithmeticResolution) (f : Formats c) :
    Spec (block c r f) (fun x t => frame c (specification c r (encode x) (pulses x) t)) := by
  intro x
  funext t
  exact congrArg (frame c) (execute_correct c r (encode x) (pulses x) t)

theorem sync (c : Config) (r : ArithmeticResolution) (f : Formats c) :
    SyncContract (block c r f) c.pipelineDepth := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c r f x]
  funext t
  change syncSpec c (pulses x) t = _
  unfold syncSpec shift
  repeat (first | split | rfl | omega)

end Simulink
end Casper.DecFir
