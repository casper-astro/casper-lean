import CasperLean.Blocks.XpsRedPitayaSpec
import CasperLean.Blocks.XpsRedPitayaDigital
import CasperLean.Core.Ports

/-! Public contract and distinguishing witnesses. Kernel claims concern the
represented call interpreter, resolved clock arithmetic and digital recurrences;
they do not assert that the vendor project builds despite the deferred missing
board assets, or model analog primitive behavior. -/
namespace CasperLean.XpsRedPitaya

theorem public_interface_empty : publicInputPorts = [] ∧ publicOutputPorts = [] := by
  decide

theorem configurations_exhaustive (c : Config) : ConfigurationCases c := configuration_cases c

theorem plan_contract (c : Config) (f : Clock.Factors) : PlanSpec c f (buildPlan c f) := by
  have h_src : ∀ xs rest, interpret (xs.map Command.source ++ rest) =
      { interpret rest with sources := xs ++ (interpret rest).sources } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_prov : ∀ xs rest, interpret (xs.map Command.provide ++ rest) =
      { interpret rest with provides := xs ++ (interpret rest).provides } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_req : ∀ xs rest, interpret (xs.map Command.requireClock ++ rest) =
      { interpret rest with requires := xs ++ (interpret rest).requires } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_inst : ∀ xs rest, interpret (xs.map Command.instanceCall ++ rest) =
      { interpret rest with instances := xs ++ (interpret rest).instances } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_param : ∀ xs rest, interpret (xs.map Command.parameter ++ rest) =
      { interpret rest with parameters := xs ++ (interpret rest).parameters } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_port : ∀ xs rest, interpret (xs.map Command.port ++ rest) =
      { interpret rest with ports := xs ++ (interpret rest).ports } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_assign : ∀ xs rest, interpret (xs.map Command.assign ++ rest) =
      { interpret rest with assignments := xs ++ (interpret rest).assignments } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_keep : ∀ xs rest, interpret (xs.map Command.keep ++ rest) =
      { interpret rest with kept := xs ++ (interpret rest).kept } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_child : ∀ xs rest, interpret (xs.map Command.child ++ rest) =
      { interpret rest with children := xs ++ (interpret rest).children } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_constr : ∀ xs rest, interpret (xs.map Command.constraint ++ rest) =
      { interpret rest with constraints := xs ++ (interpret rest).constraints } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have h_tcl : ∀ xs rest, interpret (xs.map Command.tcl ++ rest) =
      { interpret rest with tcl := xs ++ (interpret rest).tcl } := by
    intro xs rest; induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.cons_append, interpret, prependCommand, ih]
  have hplan : buildPlan c f = {
      sources := blockSources
      provides := platformProvides ++ userClocks ++ blockProvides
      requires := clockRequirements c.clockSource
      instances := instances
      parameters := parameters f
      ports := platformPortCalls ++ childPortCalls
      assignments := userAssignments c.clockSource ++ userResetAssignments c.clockSource
      kept := keptSignals
      children := children c
      constraints := pinConstraints ++ clockConstraints
      tcl := tclCommands c
      interfaces := [systemInterface]
    } := by
    simp only [buildPlan, sourceProgram, List.append_assoc, h_src, h_prov, h_req, h_inst,
      h_param, h_port, h_assign, h_keep, h_child, h_constr, h_tcl, interpret, prependCommand,
      List.append_nil]
  rw [hplan]
  rcases c with ⟨hw, clk, rate, vrate, raw, period, synth, path, root⟩
  cases clk <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem run_contract (c : Config) : PlanSpec c (resolvedFactors c.clockRate) (runPlan c) :=
  plan_contract c (resolvedFactors c.clockRate)

theorem callback_contract (selector : String) (s : CallbackState) :
    CallbackSpec selector s (clockCallback selector s) := by
  by_cases h : selector = "adc_clk" <;> simp [CallbackSpec, clockCallback, h]

theorem initialize_contract (library : Bool) (hubs : List String) (hw : Hardware) :
    InitSpec library hubs hw (initializeMask library hubs hw) := by
  cases library
  · cases hubs with
    | nil => simp [InitSpec, initializeMask]
    | cons hub rest => cases rest with
      | nil => simp [InitSpec, initializeMask]
      | cons next tail => simp [InitSpec, initializeMask]
  · simp [InitSpec, initializeMask]

theorem valid_timing_value_iff (value : Scalar) :
    validTimingValue value = true ↔ ValidTimingValue value := by
  cases value <;> simp [validTimingValue, ValidTimingValue]

theorem period_contract (rate : Scalar) (reciprocalFinite : Bool) :
    PeriodSpec rate reciprocalFinite (vmcPeriod rate reciprocalFinite) := by
  cases rate with
  | finite q =>
    by_cases h : 0 < q <;> cases reciprocalFinite <;> simp [PeriodSpec, vmcPeriod, h]
  | negativeZero => rfl
  | positiveInfinity => rfl
  | negativeInfinity => rfl
  | nan => rfl

theorem positive_clock_period (rate : Rat) (h : 0 < rate) :
    vmcPeriod (.finite rate) true = .ok (.finite (1000 / rate)) := by
  simp [vmcPeriod, h]

theorem invalid_clock_rate_rejected (rate : Scalar) (finite : Bool)
    (h : ¬ ValidTimingValue rate) : vmcPeriod rate finite = .error .invalidRate := by
  cases rate <;> simp_all [ValidTimingValue, vmcPeriod]

theorem overflowing_clock_period_rejected (rate : Rat) (h : 0 < rate) :
    vmcPeriod (.finite rate) false = .error .nonfinitePeriod := by
  simp [vmcPeriod, h]

theorem mask_timing_first_match (name : String) (value fallback : Scalar)
    (rest : List (String × Scalar)) :
    maskTimingValue ((name, value) :: rest) name fallback = value := by
  simp [maskTimingValue, lookupTiming]

theorem mask_timing_missing_fallback (name : String) (fallback : Scalar)
    (entries : List (String × Scalar))
    (h : ∀ entry ∈ entries, entry.1 ≠ name) :
    maskTimingValue entries name fallback = fallback := by
  have hn : lookupTiming name entries = none := by
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      simp only [lookupTiming, if_neg (h entry (by simp))]
      exact ih (fun e he => h e (by simp [he]))
  simp [maskTimingValue, hn]

theorem clock_expression_uses_evaluated_value (rate : Rat) (h : 0 < rate)
    (raw : Scalar) (rest : List (String × Scalar)) :
    vmcPeriod (maskTimingValue (("clk_rate", .finite rate) :: rest) "clk_rate" raw) true =
      .ok (.finite (1000 / rate)) := by
  rw [mask_timing_first_match]
  exact positive_clock_period rate h

theorem compiler_actions_contract (ctx : CompilerContext) (hub : String) (c : Config)
    (period : Scalar) (hp : vmcPeriod c.clockRate ctx.reciprocalFinite = .ok period)
    (hs : validTimingValue c.samplePeriod = true) :
    CompilerActionsSpec ctx hub c
      (compilerPrefix ctx ++ compilerSettings ctx hub c period ++ compilerFinish ctx hub) := by
  refine ⟨period, ?_, (valid_timing_value_iff c.samplePeriod).mp hs, ?_⟩
  · simpa only [hp] using period_contract c.clockRate ctx.reciprocalFinite
  · simp [compilerPrefix, compilerSettings, compilerFinish, compilerWarnings,
      expectedPrefix, List.append_assoc]

theorem compiler_contract (ctx : CompilerContext) (c : Config) :
    CompilerSpec ctx c (compilePlan ctx c) := by
  cases hh : ctx.hubs with
  | nil => simp [compilePlan, hh, CompilerSpec, compilerPrefix, compilerWarnings, expectedPrefix]
  | cons hub rest => cases rest with
    | cons next tail =>
      simp [compilePlan, hh, CompilerSpec, compilerPrefix, compilerWarnings, expectedPrefix]
    | nil => cases hp : ctx.platforms with
      | nil =>
        simp [compilePlan, hh, hp, CompilerSpec, compilerPrefix, compilerWarnings, expectedPrefix]
      | cons platform tail => cases tail with
        | cons next rest =>
          simp [compilePlan, hh, hp, CompilerSpec, compilerPrefix, compilerWarnings, expectedPrefix]
        | nil =>
          cases ht : vmcPeriod c.clockRate ctx.reciprocalFinite with
          | error error =>
            refine Or.inr (Or.inr (Or.inl ⟨hub, platform, error, hh, hp, Or.inl ?_, ?_⟩))
            · simpa only [ht] using period_contract c.clockRate ctx.reciprocalFinite
            · simp [compilePlan, hh, hp, ht, compilerPrefix, compilerWarnings, expectedPrefix]
          | ok period =>
            by_cases hs : validTimingValue c.samplePeriod = true
            · refine Or.inr (Or.inr (Or.inr ⟨hub, platform,
                compilerPrefix ctx ++ compilerSettings ctx hub c period ++ compilerFinish ctx hub,
                hh, hp, ?_, compiler_actions_contract ctx hub c period ht hs⟩))
              simp [compilePlan, hh, hp, ht, hs]
            · refine Or.inr (Or.inr (Or.inl ⟨hub, platform, .invalidSamplePeriod,
                hh, hp, Or.inr ⟨rfl, ?_, period, ?_⟩, ?_⟩))
              · exact fun hv => hs ((valid_timing_value_iff c.samplePeriod).mpr hv)
              · simpa only [ht] using period_contract c.clockRate ctx.reciprocalFinite
              · simp [compilePlan, hh, hp, ht, hs, compilerPrefix, compilerWarnings, expectedPrefix]

theorem successful_compilation_preserves_timing (ctx : CompilerContext) (c : Config)
    (hub platform : String) (actions : List CompileAction)
    (h : compilePlan ctx c = .exported hub platform actions) :
    CompilerActionsSpec ctx hub c actions := by
  have hc := compiler_contract ctx c
  rw [h] at hc
  rcases hc with hbad | ⟨_, _, _, hbad⟩ | ⟨_, _, _, _, _, _, hbad⟩ |
    ⟨h, p, a, _, _, heq, hspec⟩
  · cases hbad.2
  · cases hbad
  · cases hbad
  · cases heq
    exact hspec

theorem sample_period_preserved (ctx : CompilerContext) (hub : String) (c : Config)
    (period : Scalar) :
    .samplePeriod hub ctx.system c.samplePeriod ∈ compilerSettings ctx hub c period := by
  simp [compilerSettings]

theorem successful_sample_period_preserved (ctx : CompilerContext) (c : Config)
    (hub platform : String) (actions : List CompileAction)
    (h : compilePlan ctx c = .exported hub platform actions) :
    ValidTimingValue c.samplePeriod ∧
      .samplePeriod hub ctx.system c.samplePeriod ∈ actions := by
  rcases successful_compilation_preserves_timing ctx c hub platform actions h with
    ⟨period, _, hs, ha⟩
  refine ⟨hs, ?_⟩
  rw [ha]
  simp

theorem valid_configuration_compiles (ctx : CompilerContext) (c : Config)
    (hub platform : String) (rate sample : Rat)
    (hh : ctx.hubs = [hub]) (hp : ctx.platforms = [platform])
    (hr : c.clockRate = .finite rate) (hs : c.samplePeriod = .finite sample)
    (hRate : 0 < rate) (hSample : 0 < sample) (hFinite : ctx.reciprocalFinite = true) :
    compilePlan ctx c = .exported hub platform
      (compilerPrefix ctx ++ compilerSettings ctx hub c (.finite (1000 / rate)) ++
        compilerFinish ctx hub) := by
  simp [compilePlan, hh, hp, hr, hs, vmcPeriod, validTimingValue, hRate, hSample, hFinite]

theorem compiler_uses_evaluated_clock (ctx : CompilerContext) (c : Config) (raw : String) :
    compilePlan ctx {c with rawRate := raw} = compilePlan ctx c := rfl

theorem compiler_ignores_legacy_raw_parse (ctx : CompilerContext) (c : Config) (raw : Scalar) :
    compilePlan ctx {c with vmcRate := raw} = compilePlan ctx c := rfl

theorem exported_timing_agrees (c : Config) :
    (exportedTiming c).1 = c.clockRate ∧ (exportedTiming c).2 = c.samplePeriod := by
  exact ⟨rfl, rfl⟩

theorem export_result_partition (code : Int) :
    (finishExport code = .ok () ↔ code = 0) ∧
    (code ≠ 0 → finishExport code = .error code) := by
  by_cases h : code = 0 <;> simp [finishExport, h]

theorem first_missing_contract (available required : List String) :
    FirstMissingSpec available required (firstMissing available required) := by
  induction required with
  | nil => simp [FirstMissingSpec, firstMissing]
  | cons value rest ih =>
    by_cases hv : value ∈ available
    · rcases ih with ⟨hn, hall⟩ | ⟨before, missing, after, heq, hout, hmiss, hbefore⟩
      · apply Or.inl
        constructor
        · simpa [firstMissing, hv] using hn
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact hall x hx
      · apply Or.inr
        refine ⟨value :: before, missing, after, ?_, ?_, hmiss, ?_⟩
        · simp [heq]
        · simpa [firstMissing, hv] using hout
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hv
          · exact hbefore x hx
    · exact Or.inr ⟨[], value, rest, rfl, by simp [firstMissing, hv], hv, by simp⟩

theorem resources_satisfied (s : ClockSource) :
    firstMissing familyAvailable (clockRequirements s) = none := by
  cases s <;> decide

theorem block_provides_all_clock_phases (s : ClockSource) (name : String)
    (h : name ∈ clockRequirements s) : name ∈ blockProvides := by
  cases s <;> simp_all [clockRequirements, phases, clockName, blockProvides] <;> tauto

theorem block_provides_axil_clock : "axil_clk" ∈ blockProvides := by decide

theorem corrected_system_clock_resource :
    "sys_clk270" ∈ blockProvides ∧ "sysclk_270" ∉ blockProvides := by decide

theorem pin_at_contract (group : PinGroup) (index : Int) :
    PinAtSpec group index (pinAt group index) := by
  unfold PinAtSpec pinAt
  dsimp only
  have hk : (if index < 0 then (group.locations.length : Int) + index else index) =
      pythonIndex group.locations.length index := rfl
  rw [hk]
  by_cases h : 0 ≤ pythonIndex group.locations.length index ∧
      pythonIndex group.locations.length index < (group.locations.length : Int)
  · rw [if_pos h]
    cases hget : group.locations[(pythonIndex group.locations.length index).toNat]? with
    | some value => exact Or.inl ⟨value, h.1, h.2, rfl, rfl⟩
    | none => exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rw [if_neg h]
    exact Or.inr ⟨rfl, Or.inl h⟩

theorem pin_collection_contract (group : PinGroup) (indices : List Int) :
    PinCollectionSpec group indices (collectPins group indices) := by
  induction indices with
  | nil =>
    change List.Forall₂
      (fun index value => PinAtSpec group index (.ok value)) [] []
    exact .nil
  | cons index rest ih =>
    have headSpec := pin_at_contract group index
    cases hp : pinAt group index with
    | error err =>
      have headError : PinAtSpec group index (.error err) := by
        simpa only [hp] using headSpec
      simp only [collectPins, hp, PinCollectionSpec]
      exact ⟨[], index, rest, rfl, ⟨[], .nil⟩, headError⟩
    | ok value =>
      have headValue : PinAtSpec group index (.ok value) := by
        simpa only [hp] using headSpec
      cases hr : collectPins group rest with
      | error err =>
        have tailError :
            ∃ before bad after,
              rest = before ++ bad :: after ∧
              (∃ values,
                List.Forall₂
                  (fun i v => PinAtSpec group i (.ok v)) before values) ∧
              PinAtSpec group bad (.error err) := by
          simpa only [hr, PinCollectionSpec] using ih
        rcases tailError with ⟨before, bad, after, heq, hbefore, hbad⟩
        simp only [collectPins, hp, hr, PinCollectionSpec]
        refine ⟨index :: before, bad, after, ?_, ?_, hbad⟩
        · simp [heq]
        · rcases hbefore with ⟨values, hvalues⟩
          exact ⟨value :: values, .cons headValue hvalues⟩
      | ok values =>
        have tailValues :
            List.Forall₂
              (fun i v => PinAtSpec group i (.ok v)) rest values := by
          simpa only [hr, PinCollectionSpec] using ih
        simp only [collectPins, hp, hr, PinCollectionSpec]
        exact .cons headValue tailValues

/-- Lookup selects the first matching name, even if later groups repeat it. -/
theorem find_pin_group_contract (name : String) (groups : List PinGroup) :
    (findPinGroup name groups = none ∧
      ∀ group, group ∈ groups → group.name ≠ name) ∨
    (∃ before group after,
      groups = before ++ group :: after ∧
      group.name = name ∧
      (∀ earlier, earlier ∈ before → earlier.name ≠ name) ∧
      findPinGroup name groups = some group) := by
  induction groups with
  | nil =>
    apply Or.inl
    refine ⟨rfl, ?_⟩
    intro group hgroup
    cases hgroup
  | cons current rest ih =>
    by_cases hcurrent : current.name = name
    · apply Or.inr
      refine ⟨[], current, rest, rfl, hcurrent, ?_, ?_⟩
      · intro earlier hearlier
        cases hearlier
      · simp [findPinGroup, hcurrent]
    · rcases ih with ⟨hnone, habsent⟩ |
        ⟨before, group, after, heq, hname, hfirst, hfound⟩
      · apply Or.inl
        constructor
        · simpa [findPinGroup, hcurrent] using hnone
        · intro group hgroup
          rcases List.mem_cons.mp hgroup with rfl | hgroup
          · exact hcurrent
          · exact habsent group hgroup
      · apply Or.inr
        refine ⟨current :: before, group, after, ?_, hname, ?_, ?_⟩
        · simp [heq]
        · intro earlier hearlier
          rcases List.mem_cons.mp hearlier with rfl | hearlier
          · exact hcurrent
          · exact hfirst earlier hearlier
        · simpa [findPinGroup, hcurrent] using hfound

theorem resolve_pins_contract (hw : Hardware) (name : String)
    (indices : Option (List Int)) :
    ResolvePinsSpec hw name indices (resolvePins hw name indices) := by
  unfold ResolvePinsSpec
  rcases find_pin_group_contract name (pins hw) with
      ⟨hnone, habsent⟩ |
      ⟨before, group, after, heq, hname, hfirst, hfound⟩
  · apply Or.inl
    exact ⟨habsent, by simp [resolvePins, hnone]⟩
  · apply Or.inr
    refine ⟨before, group, after, heq, hname, hfirst, ?_⟩
    simpa only [resolvePins, hfound] using
      pin_collection_contract group (indices.getD [0])

theorem pin_collection_length (group : PinGroup) (indices : List Int) (values : List String)
    (h : collectPins group indices = .ok values) : values.length = indices.length := by
  induction indices generalizing values with
  | nil => simp [collectPins] at h; subst values; rfl
  | cons i rest ih =>
    simp only [collectPins] at h
    cases hp : pinAt group i with
    | error e => simp [hp] at h
    | ok value =>
      cases hr : collectPins group rest with
      | error e => simp [hp, hr] at h
      | ok tail =>
        simp [hp, hr] at h
        subst values
        simp [ih tail hr]

theorem pin_collection_identity (group : PinGroup) (indices : List Int) (values : List String)
    (h : collectPins group indices = .ok values) :
    List.Forall₂ (fun index value => pinAt group index = .ok value) indices values := by
  induction indices generalizing values with
  | nil => simp [collectPins] at h; subst values; exact .nil
  | cons i rest ih =>
    simp only [collectPins] at h
    cases hp : pinAt group i with
    | error e => simp [hp] at h
    | ok value =>
      cases hr : collectPins group rest with
      | error e => simp [hp, hr] at h
      | ok tail =>
        simp [hp, hr] at h
        subst values
        exact .cons hp (ih tail hr)

theorem pin_variant_widths :
    (findPinGroup "ADC_DATA_IN1" pins10).map (fun g => g.locations.length) = some 10 ∧
    (findPinGroup "ADC_DATA_IN1" pins14).map (fun g => g.locations.length) = some 14 ∧
    (findPinGroup "DAC_DATA_OUT" pins10).map (fun g => g.locations.length) = some 10 ∧
    (findPinGroup "DAC_DATA_OUT" pins14).map (fun g => g.locations.length) = some 14 ∧
    (findPinGroup "led" pins10).map (fun g => g.locations.length) = some 8 ∧
    (findPinGroup "led" pins14).map (fun g => g.locations.length) = some 10 := by decide

theorem negative_pin_index_preserved :
    resolvePins .bits10 "ADC_DATA_IN1" (some [-1]) = .ok ["V16"] ∧
    resolvePins .bits14 "ADC_DATA_IN1" (some [-14]) = .ok ["Y17"] ∧
    resolvePins .bits10 "ADC_DATA_IN1" (some [-11]) =
      .error (.outOfRange "ADC_DATA_IN1" (-11)) := by decide

theorem pin_order_duplicates_empty :
    resolvePins .bits14 "ADC_DATA_IN1" (some [1, 0, 1]) = .ok ["W16", "Y17", "W16"] ∧
    resolvePins .bits10 "ADC_DATA_IN1" (some []) = .ok [] ∧
    resolvePins .bits10 "missing" (some []) = .error (.missingName "missing") := by decide

theorem empty_simulation_contract (cycles : Nat) : EmptyTraceSpec cycles (simulateEmpty cycles) := by
  induction cycles with
  | zero => simp [EmptyTraceSpec, simulateEmpty]
  | succ cycles ih =>
    rcases ih with ⟨hlen, hempty⟩
    constructor
    · simp [simulateEmpty, hlen]
    · intro cycle h
      rcases List.mem_cons.mp h with h | h
      · exact h
      · exact hempty cycle h

theorem empty_simulation_consistent (m n : Nat) :
    simulateEmpty (m + n) = simulateEmpty m ++ simulateEmpty n := by
  induction m with
  | zero => simp [simulateEmpty]
  | succ m ih => simp [Nat.succ_add, simulateEmpty, ih]

theorem children_preserve_configuration (c : Config) :
    ((children c)[0]?).bind (fun child => child.copiedConfig) = some c ∧
    ((children c)[1]?).map (fun child => child.tag) = some "xps:sys_block" := by
  simp [children]

theorem system_revision_numeric_contract (major minor : Nat)
    (hmajor : major < 65536) (hminor : minor < 65536) :
    revisionResetValue major minor = major * 65536 + minor ∧
    revisionResetValue major minor < 4294967296 ∧
    revisionResetValue major minor / 65536 = major ∧
    revisionResetValue major minor % 65536 = minor := by
  unfold revisionResetValue revisionWord
  omega

theorem system_revision_register_correct :
    (systemRegisters[1]?).map (fun r => r.rawDefault) = some "10000" ∧
    (systemRegisters[1]?).map (fun r => r.resetValue) = some 65536 := by decide

theorem exact_interface_shape : platformPortCalls.length = 56 ∧ childPortCalls.length = 10 ∧
    pinConstraints.length = 21 ∧ clockConstraints.length = 3 ∧
    (platformPortCalls.filter (fun p => p.parentPort)).length = 21 := by decide

theorem dac_reset_signal_canonical :
    (platformPortCalls[55]?).map (fun p => p.signal) = some "dac_rst" := by decide

theorem tcl_design_contract (ctx : TclContext) : TclDesignSpec ctx (chooseTclDesign ctx) := by
  by_cases hf : 1 < ctx.matchingFiles
  · simp [chooseTclDesign, TclDesignSpec, hf]
  · by_cases hc : tclResolvedFileCount ctx = 1
    · cases he : ctx.targetDesignEmpty <;> simp [chooseTclDesign, TclDesignSpec, hf, hc, he]
    · simp [chooseTclDesign, TclDesignSpec, hf, hc]

theorem selected_tcl_design_matches_target (ctx : TclContext) (name : String) (created : Bool)
    (h : chooseTclDesign ctx = .ok (name, created)) :
    name = tclDesignName ctx ∧ created = tclCreatesDesign ctx ∧
    tclResolvedFileCount ctx = 1 ∧ ctx.targetDesignEmpty = true := by
  have hs := tcl_design_contract ctx
  rw [h] at hs
  rcases hs with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, hc, hempty, he⟩
  · cases he
  · cases he
  · cases he
  · have hp := Except.ok.inj he
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, hc, hempty⟩

theorem default_tcl_design_name (ctx : TclContext) (h : ctx.jbdName = none) :
    tclDesignName ctx = "red_pitaya_bd" := by simp [tclDesignName, h]

theorem override_tcl_design_name (ctx : TclContext) (name : String)
    (h : ctx.jbdName = some name) (hn : name ≠ "") :
    tclDesignName ctx = name := by simp [tclDesignName, h, hn]

theorem fresh_tcl_name_matches_wrapper :
    runTcl freshTcl = .generated "red_pitaya_bd" false true := by decide

theorem unrelated_current_design_not_adopted (ctx : TclContext) (name : String) (created : Bool)
    (hd : ctx.currentDesign ≠ tclDesignName ctx)
    (h : chooseTclDesign ctx = .ok (name, created)) : name ≠ ctx.currentDesign := by
  rw [(selected_tcl_design_matches_target ctx name created h).1]
  exact Ne.symm hd

theorem existing_target_design_reused (ctx : TclContext)
    (hcurrent : ctx.currentDesign = tclDesignName ctx)
    (hfile : ctx.matchingFiles = 1) (hempty : ctx.targetDesignEmpty = true) :
    chooseTclDesign ctx = .ok (tclDesignName ctx, false) := by
  simp [chooseTclDesign, tclResolvedFileCount, tclCreatesDesign, hcurrent, hfile, hempty]

theorem initialization_name_contract :
    maskInitializationName = initializationFunctionName ∧
    initializationFunctionName = initializationFileStem ∧
    initializationFileStem = "xps_vmc_conf_mask" := by decide

theorem tcl_validation_priority (ctx : TclContext) :
    runTcl {ctx with versionMatches := false} = .wrongVersion := by
  simp [runTcl]

theorem missing_source_diagnostic : sourceClosureDiagnostic =
    some "jasper_library/hdl_sources/red_pitaya" := by decide


theorem synthesis_label_not_backend (c : Config) (tool : SynthTool) :
    (platformSettings {c with synthesisTool := tool}).backend = "vivado" := rfl

theorem platform_settings_contract (c : Config) :
    PlatformSettingsSpec c (platformSettings c) := by
  constructor <;> simp [platformSettings]

theorem tcl_contract (ctx : TclContext) : TclSpec ctx (runTcl ctx) := by
  have hdesign := tcl_design_contract ctx
  cases hv : ctx.versionMatches
  · exact Or.inl ⟨hv, by simp [runTcl, hv]⟩
  · apply Or.inr
    refine ⟨hv, ?_⟩
    cases hd : chooseTclDesign ctx with
    | error error =>
      exact Or.inl ⟨error, by simpa only [hd] using hdesign, by simp [runTcl, hv, hd]⟩
    | ok value =>
      rcases value with ⟨name, created⟩
      apply Or.inr
      refine ⟨name, created, by simpa only [hd] using hdesign, ?_⟩
      cases hi : ctx.allRequiredIPsPresent
      · exact Or.inl ⟨rfl, by simp [runTcl, hv, hd, hi]⟩
      · cases hp : ctx.parentExists
        · exact Or.inr (Or.inl ⟨rfl, rfl, by simp [runTcl, hv, hd, hi, hp]⟩)
        · cases hh : ctx.parentHierarchical
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp [runTcl, hv, hd, hi, hp, hh]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by simp [runTcl, hv, hd, hi, hp, hh]⟩))

theorem nonfinite_clock_fallback :
    resolvedFactors .nan = ⟨1, 1, 1⟩ ∧
    resolvedFactors .positiveInfinity = ⟨1, 1, 1⟩ ∧
    resolvedFactors .negativeInfinity = ⟨1, 1, 1⟩ := by decide

theorem library_bypass_witness (hubs : List String) (hw : Hardware) :
    initializeMask true hubs hw = .library := by simp [initializeMask]

theorem productive_configurations (c : Config) :
    ∃ p, PlanSpec c (resolvedFactors c.clockRate) p ∧
      p.sources.length = 4 ∧ p.ports.length = 66 ∧ p.interfaces.length = 1 := by
  refine ⟨runPlan c, run_contract c, ?_, ?_, ?_⟩
  · exact (congrArg List.length (run_contract c).sources).trans rfl
  · exact (congrArg List.length (run_contract c).ports).trans (by decide)
  · exact (congrArg List.length (run_contract c).interfaces).trans rfl

theorem complete_contract (c : Config) (library : Bool) (hubs : List String)
    (ctx : CompilerContext) (selector : String) (callback : CallbackState) (cycles : Nat) :
    ConfigurationCases c ∧
    PlanSpec c (resolvedFactors c.clockRate) (runPlan c) ∧
    InitSpec library hubs c.hardware (initializeMask library hubs c.hardware) ∧
    CompilerSpec ctx c (compilePlan ctx c) ∧
    CallbackSpec selector callback (clockCallback selector callback) ∧
    EmptyTraceSpec cycles (simulateEmpty cycles) ∧
    firstMissing familyAvailable (clockRequirements c.clockSource) = none :=
  ⟨configuration_cases c, run_contract c, initialize_contract library hubs c.hardware,
   compiler_contract ctx c, callback_contract selector callback,
   empty_simulation_contract cycles, resources_satisfied c.clockSource⟩

-- BEGIN XPS_RED_PITAYA STRUCTURAL CONTRACT
namespace Structural

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem generated_topology_is_source_complete (c : Config) (f : Clock.Factors) :
    generatedNodes c f = declaredNodesSpec ∧
    generatedWires c f = requiredWiresSpec c.clockSource := by
  have hn : primitiveNodes (Infrastructure.dspMmcm f) =
      primitiveNodes (Infrastructure.dspMmcm Clock.defaultFactors) := by rfl
  have hw : primitiveWires (Infrastructure.dspMmcm f) =
      primitiveWires (Infrastructure.dspMmcm Clock.defaultFactors) := by rfl
  have hns : (Infrastructure.primitives f).flatMap primitiveNodes =
      (Infrastructure.primitives Clock.defaultFactors).flatMap primitiveNodes := by
    simp only [Infrastructure.primitives, List.flatMap_cons, List.flatMap_nil, hn]
  have hws : (Infrastructure.primitives f).flatMap primitiveWires =
      (Infrastructure.primitives Clock.defaultFactors).flatMap primitiveWires := by
    simp only [Infrastructure.primitives, List.flatMap_cons, List.flatMap_nil, hw]
  have hin : infrastructureNodes f = infrastructureNodes Clock.defaultFactors := by
    unfold infrastructureNodes
    rw [hns]
  have hins : instanceNodes f = instanceNodes Clock.defaultFactors := by
    funext inst
    unfold instanceNodes
    rw [hin]
  constructor
  · unfold generatedNodes
    rw [(plan_contract c f).instances, hins]
    decide +kernel
  · unfold generatedWires
    rw [(plan_contract c f).ports, (plan_contract c f).assignments, hws]
    cases hsource : c.clockSource <;> simp only [clockName] <;> decide +kernel

/-- Explicit bounded vertex indices avoid a search through every string when
checking each wire. They are proof witnesses only; equality to the independently
specified source wires is kernel checked before these witnesses are used. -/
private abbrev NodeIndex := Fin 246

set_option maxRecDepth 4096 in
private theorem declared_nodes_length : declaredNodesSpec.length = 246 := by decide +kernel

private def fixedEndpointIndices : List (NodeIndex × NodeIndex) := [
  (⟨67, by decide⟩, ⟨3, by decide⟩),
  (⟨68, by decide⟩, ⟨4, by decide⟩),
  (⟨69, by decide⟩, ⟨5, by decide⟩),
  (⟨70, by decide⟩, ⟨6, by decide⟩),
  (⟨6, by decide⟩, ⟨70, by decide⟩),
  (⟨71, by decide⟩, ⟨7, by decide⟩),
  (⟨7, by decide⟩, ⟨71, by decide⟩),
  (⟨72, by decide⟩, ⟨8, by decide⟩),
  (⟨8, by decide⟩, ⟨72, by decide⟩),
  (⟨73, by decide⟩, ⟨9, by decide⟩),
  (⟨9, by decide⟩, ⟨73, by decide⟩),
  (⟨74, by decide⟩, ⟨10, by decide⟩),
  (⟨10, by decide⟩, ⟨74, by decide⟩),
  (⟨75, by decide⟩, ⟨11, by decide⟩),
  (⟨11, by decide⟩, ⟨75, by decide⟩),
  (⟨76, by decide⟩, ⟨12, by decide⟩),
  (⟨12, by decide⟩, ⟨76, by decide⟩),
  (⟨77, by decide⟩, ⟨13, by decide⟩),
  (⟨13, by decide⟩, ⟨77, by decide⟩),
  (⟨78, by decide⟩, ⟨14, by decide⟩),
  (⟨14, by decide⟩, ⟨78, by decide⟩),
  (⟨79, by decide⟩, ⟨15, by decide⟩),
  (⟨15, by decide⟩, ⟨79, by decide⟩),
  (⟨80, by decide⟩, ⟨16, by decide⟩),
  (⟨16, by decide⟩, ⟨80, by decide⟩),
  (⟨81, by decide⟩, ⟨17, by decide⟩),
  (⟨17, by decide⟩, ⟨81, by decide⟩),
  (⟨82, by decide⟩, ⟨18, by decide⟩),
  (⟨18, by decide⟩, ⟨82, by decide⟩),
  (⟨83, by decide⟩, ⟨19, by decide⟩),
  (⟨19, by decide⟩, ⟨83, by decide⟩),
  (⟨84, by decide⟩, ⟨20, by decide⟩),
  (⟨20, by decide⟩, ⟨84, by decide⟩),
  (⟨85, by decide⟩, ⟨21, by decide⟩),
  (⟨21, by decide⟩, ⟨85, by decide⟩),
  (⟨86, by decide⟩, ⟨22, by decide⟩),
  (⟨22, by decide⟩, ⟨86, by decide⟩),
  (⟨87, by decide⟩, ⟨23, by decide⟩),
  (⟨23, by decide⟩, ⟨87, by decide⟩),
  (⟨88, by decide⟩, ⟨24, by decide⟩),
  (⟨24, by decide⟩, ⟨88, by decide⟩),
  (⟨89, by decide⟩, ⟨25, by decide⟩),
  (⟨25, by decide⟩, ⟨89, by decide⟩),
  (⟨90, by decide⟩, ⟨26, by decide⟩),
  (⟨91, by decide⟩, ⟨27, by decide⟩),
  (⟨28, by decide⟩, ⟨92, by decide⟩),
  (⟨93, by decide⟩, ⟨29, by decide⟩),
  (⟨94, by decide⟩, ⟨30, by decide⟩),
  (⟨95, by decide⟩, ⟨31, by decide⟩),
  (⟨32, by decide⟩, ⟨96, by decide⟩),
  (⟨97, by decide⟩, ⟨33, by decide⟩),
  (⟨98, by decide⟩, ⟨34, by decide⟩),
  (⟨35, by decide⟩, ⟨99, by decide⟩),
  (⟨36, by decide⟩, ⟨100, by decide⟩),
  (⟨37, by decide⟩, ⟨101, by decide⟩),
  (⟨102, by decide⟩, ⟨38, by decide⟩),
  (⟨39, by decide⟩, ⟨103, by decide⟩),
  (⟨40, by decide⟩, ⟨104, by decide⟩),
  (⟨105, by decide⟩, ⟨41, by decide⟩),
  (⟨42, by decide⟩, ⟨106, by decide⟩),
  (⟨107, by decide⟩, ⟨43, by decide⟩),
  (⟨108, by decide⟩, ⟨44, by decide⟩),
  (⟨45, by decide⟩, ⟨127, by decide⟩),
  (⟨128, by decide⟩, ⟨46, by decide⟩),
  (⟨129, by decide⟩, ⟨47, by decide⟩),
  (⟨130, by decide⟩, ⟨48, by decide⟩),
  (⟨131, by decide⟩, ⟨49, by decide⟩),
  (⟨132, by decide⟩, ⟨50, by decide⟩),
  (⟨133, by decide⟩, ⟨51, by decide⟩),
  (⟨134, by decide⟩, ⟨52, by decide⟩),
  (⟨135, by decide⟩, ⟨53, by decide⟩),
  (⟨136, by decide⟩, ⟨54, by decide⟩),
  (⟨137, by decide⟩, ⟨55, by decide⟩),
  (⟨138, by decide⟩, ⟨56, by decide⟩),
  (⟨139, by decide⟩, ⟨57, by decide⟩),
  (⟨140, by decide⟩, ⟨58, by decide⟩),
  (⟨59, by decide⟩, ⟨231, by decide⟩),
  (⟨60, by decide⟩, ⟨233, by decide⟩),
  (⟨0, by decide⟩, ⟨232, by decide⟩),
  (⟨235, by decide⟩, ⟨61, by decide⟩),
  (⟨234, by decide⟩, ⟨62, by decide⟩),
  (⟨3, by decide⟩, ⟨236, by decide⟩),
  (⟨4, by decide⟩, ⟨237, by decide⟩),
  (⟨2, by decide⟩, ⟨239, by decide⟩),
  (⟨62, by decide⟩, ⟨240, by decide⟩),
  (⟨242, by decide⟩, ⟨63, by decide⟩)]

private def infrastructureEndpointIndices : List (NodeIndex × NodeIndex) := [
  (⟨127, by decide⟩, ⟨163, by decide⟩),
  (⟨164, by decide⟩, ⟨141, by decide⟩),
  (⟨141, by decide⟩, ⟨165, by decide⟩),
  (⟨143, by decide⟩, ⟨166, by decide⟩),
  (⟨167, by decide⟩, ⟨143, by decide⟩),
  (⟨169, by decide⟩, ⟨148, by decide⟩),
  (⟨171, by decide⟩, ⟨149, by decide⟩),
  (⟨173, by decide⟩, ⟨150, by decide⟩),
  (⟨175, by decide⟩, ⟨151, by decide⟩),
  (⟨180, by decide⟩, ⟨154, by decide⟩),
  (⟨1, by decide⟩, ⟨181, by decide⟩),
  (⟨1, by decide⟩, ⟨182, by decide⟩),
  (⟨141, by decide⟩, ⟨183, by decide⟩),
  (⟨142, by decide⟩, ⟨184, by decide⟩),
  (⟨185, by decide⟩, ⟨142, by decide⟩),
  (⟨189, by decide⟩, ⟨157, by decide⟩),
  (⟨191, by decide⟩, ⟨158, by decide⟩),
  (⟨193, by decide⟩, ⟨159, by decide⟩),
  (⟨195, by decide⟩, ⟨145, by decide⟩),
  (⟨196, by decide⟩, ⟨146, by decide⟩),
  (⟨197, by decide⟩, ⟨147, by decide⟩),
  (⟨198, by decide⟩, ⟨155, by decide⟩),
  (⟨1, by decide⟩, ⟨199, by decide⟩),
  (⟨1, by decide⟩, ⟨200, by decide⟩),
  (⟨148, by decide⟩, ⟨201, by decide⟩),
  (⟨149, by decide⟩, ⟨202, by decide⟩),
  (⟨150, by decide⟩, ⟨203, by decide⟩),
  (⟨151, by decide⟩, ⟨204, by decide⟩),
  (⟨157, by decide⟩, ⟨205, by decide⟩),
  (⟨158, by decide⟩, ⟨206, by decide⟩),
  (⟨159, by decide⟩, ⟨207, by decide⟩),
  (⟨145, by decide⟩, ⟨208, by decide⟩),
  (⟨146, by decide⟩, ⟨209, by decide⟩),
  (⟨147, by decide⟩, ⟨210, by decide⟩),
  (⟨211, by decide⟩, ⟨128, by decide⟩),
  (⟨212, by decide⟩, ⟨129, by decide⟩),
  (⟨213, by decide⟩, ⟨130, by decide⟩),
  (⟨214, by decide⟩, ⟨131, by decide⟩),
  (⟨215, by decide⟩, ⟨133, by decide⟩),
  (⟨216, by decide⟩, ⟨138, by decide⟩),
  (⟨217, by decide⟩, ⟨139, by decide⟩),
  (⟨218, by decide⟩, ⟨134, by decide⟩),
  (⟨219, by decide⟩, ⟨135, by decide⟩),
  (⟨220, by decide⟩, ⟨136, by decide⟩),
  (⟨128, by decide⟩, ⟨221, by decide⟩),
  (⟨156, by decide⟩, ⟨222, by decide⟩),
  (⟨223, by decide⟩, ⟨132, by decide⟩),
  (⟨133, by decide⟩, ⟨226, by decide⟩),
  (⟨156, by decide⟩, ⟨227, by decide⟩),
  (⟨228, by decide⟩, ⟨137, by decide⟩),
  (⟨163, by decide⟩, ⟨164, by decide⟩),
  (⟨201, by decide⟩, ⟨211, by decide⟩),
  (⟨202, by decide⟩, ⟨212, by decide⟩),
  (⟨203, by decide⟩, ⟨213, by decide⟩),
  (⟨204, by decide⟩, ⟨214, by decide⟩),
  (⟨205, by decide⟩, ⟨215, by decide⟩),
  (⟨206, by decide⟩, ⟨216, by decide⟩),
  (⟨207, by decide⟩, ⟨217, by decide⟩),
  (⟨208, by decide⟩, ⟨218, by decide⟩),
  (⟨209, by decide⟩, ⟨219, by decide⟩),
  (⟨210, by decide⟩, ⟨220, by decide⟩),
  (⟨225, by decide⟩, ⟨223, by decide⟩),
  (⟨230, by decide⟩, ⟨228, by decide⟩),
  (⟨221, by decide⟩, ⟨224, by decide⟩),
  (⟨222, by decide⟩, ⟨224, by decide⟩),
  (⟨2, by decide⟩, ⟨224, by decide⟩),
  (⟨221, by decide⟩, ⟨225, by decide⟩),
  (⟨222, by decide⟩, ⟨225, by decide⟩),
  (⟨2, by decide⟩, ⟨225, by decide⟩),
  (⟨1, by decide⟩, ⟨224, by decide⟩),
  (⟨224, by decide⟩, ⟨225, by decide⟩),
  (⟨226, by decide⟩, ⟨229, by decide⟩),
  (⟨227, by decide⟩, ⟨229, by decide⟩),
  (⟨2, by decide⟩, ⟨229, by decide⟩),
  (⟨226, by decide⟩, ⟨230, by decide⟩),
  (⟨227, by decide⟩, ⟨230, by decide⟩),
  (⟨2, by decide⟩, ⟨230, by decide⟩),
  (⟨1, by decide⟩, ⟨229, by decide⟩),
  (⟨229, by decide⟩, ⟨230, by decide⟩),
  (⟨160, by decide⟩, ⟨162, by decide⟩),
  (⟨161, by decide⟩, ⟨162, by decide⟩),
  (⟨155, by decide⟩, ⟨160, by decide⟩),
  (⟨154, by decide⟩, ⟨161, by decide⟩),
  (⟨162, by decide⟩, ⟨156, by decide⟩),
  (⟨137, by decide⟩, ⟨140, by decide⟩)]

private def bdAndChildEndpointIndices : List (NodeIndex × NodeIndex) := [
  (⟨111, by decide⟩, ⟨124, by decide⟩),
  (⟨124, by decide⟩, ⟨111, by decide⟩),
  (⟨109, by decide⟩, ⟨112, by decide⟩),
  (⟨112, by decide⟩, ⟨109, by decide⟩),
  (⟨110, by decide⟩, ⟨113, by decide⟩),
  (⟨113, by decide⟩, ⟨110, by decide⟩),
  (⟨123, by decide⟩, ⟨114, by decide⟩),
  (⟨114, by decide⟩, ⟨123, by decide⟩),
  (⟨115, by decide⟩, ⟨67, by decide⟩),
  (⟨115, by decide⟩, ⟨117, by decide⟩),
  (⟨115, by decide⟩, ⟨125, by decide⟩),
  (⟨115, by decide⟩, ⟨118, by decide⟩),
  (⟨116, by decide⟩, ⟨119, by decide⟩),
  (⟨120, by decide⟩, ⟨126, by decide⟩),
  (⟨121, by decide⟩, ⟨69, by decide⟩),
  (⟨122, by decide⟩, ⟨68, by decide⟩),
  (⟨110, by decide⟩, ⟨70, by decide⟩),
  (⟨70, by decide⟩, ⟨110, by decide⟩),
  (⟨110, by decide⟩, ⟨71, by decide⟩),
  (⟨71, by decide⟩, ⟨110, by decide⟩),
  (⟨109, by decide⟩, ⟨72, by decide⟩),
  (⟨72, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨73, by decide⟩),
  (⟨73, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨74, by decide⟩),
  (⟨74, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨75, by decide⟩),
  (⟨75, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨76, by decide⟩),
  (⟨76, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨77, by decide⟩),
  (⟨77, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨78, by decide⟩),
  (⟨78, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨79, by decide⟩),
  (⟨79, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨80, by decide⟩),
  (⟨80, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨81, by decide⟩),
  (⟨81, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨82, by decide⟩),
  (⟨82, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨83, by decide⟩),
  (⟨83, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨84, by decide⟩),
  (⟨84, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨85, by decide⟩),
  (⟨85, by decide⟩, ⟨109, by decide⟩),
  (⟨109, by decide⟩, ⟨86, by decide⟩),
  (⟨86, by decide⟩, ⟨109, by decide⟩),
  (⟨110, by decide⟩, ⟨87, by decide⟩),
  (⟨87, by decide⟩, ⟨110, by decide⟩),
  (⟨110, by decide⟩, ⟨88, by decide⟩),
  (⟨88, by decide⟩, ⟨110, by decide⟩),
  (⟨110, by decide⟩, ⟨89, by decide⟩),
  (⟨89, by decide⟩, ⟨110, by decide⟩),
  (⟨111, by decide⟩, ⟨90, by decide⟩),
  (⟨111, by decide⟩, ⟨91, by decide⟩),
  (⟨92, by decide⟩, ⟨111, by decide⟩),
  (⟨111, by decide⟩, ⟨93, by decide⟩),
  (⟨111, by decide⟩, ⟨94, by decide⟩),
  (⟨111, by decide⟩, ⟨95, by decide⟩),
  (⟨96, by decide⟩, ⟨111, by decide⟩),
  (⟨111, by decide⟩, ⟨97, by decide⟩),
  (⟨111, by decide⟩, ⟨98, by decide⟩),
  (⟨99, by decide⟩, ⟨111, by decide⟩),
  (⟨100, by decide⟩, ⟨111, by decide⟩),
  (⟨101, by decide⟩, ⟨111, by decide⟩),
  (⟨111, by decide⟩, ⟨102, by decide⟩),
  (⟨103, by decide⟩, ⟨111, by decide⟩),
  (⟨104, by decide⟩, ⟨111, by decide⟩),
  (⟨111, by decide⟩, ⟨105, by decide⟩),
  (⟨106, by decide⟩, ⟨111, by decide⟩),
  (⟨111, by decide⟩, ⟨107, by decide⟩),
  (⟨111, by decide⟩, ⟨108, by decide⟩),
  (⟨2, by decide⟩, ⟨235, by decide⟩),
  (⟨243, by decide⟩, ⟨242, by decide⟩),
  (⟨245, by decide⟩, ⟨241, by decide⟩)]

private def userEndpointIndices : ClockSource → List (NodeIndex × NodeIndex)
  | .system => [
  (⟨46, by decide⟩, ⟨59, by decide⟩),
  (⟨47, by decide⟩, ⟨64, by decide⟩),
  (⟨48, by decide⟩, ⟨65, by decide⟩),
  (⟨49, by decide⟩, ⟨66, by decide⟩),
  (⟨50, by decide⟩, ⟨60, by decide⟩)]
  | .adc => [
  (⟨51, by decide⟩, ⟨59, by decide⟩),
  (⟨52, by decide⟩, ⟨64, by decide⟩),
  (⟨53, by decide⟩, ⟨65, by decide⟩),
  (⟨54, by decide⟩, ⟨66, by decide⟩),
  (⟨55, by decide⟩, ⟨60, by decide⟩)]

private def endpointIndices (source : ClockSource) : List (NodeIndex × NodeIndex) :=
  fixedEndpointIndices ++ userEndpointIndices source ++ infrastructureEndpointIndices ++ bdAndChildEndpointIndices

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem declared_wire_endpoints_exist (source : ClockSource) :
    AllEndpointsPresent declaredNodesSpec (requiredWiresSpec source) := by
  have representation : requiredWiresSpec source =
      (endpointIndices source).map (fun pair =>
        (declaredNodesSpec.get (pair.1.cast declared_nodes_length.symm),
         declaredNodesSpec.get (pair.2.cast declared_nodes_length.symm))) := by
    cases source <;> rfl
  unfold AllEndpointsPresent
  rw [representation]
  intro wire h
  rcases List.mem_map.mp h with ⟨pair, _, rfl⟩
  exact ⟨List.get_mem _ _, List.get_mem _ _⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem declared_outputs_have_concrete_drivers (c : Config) :
    AllOutputsDriven c declaredNodesSpec (requiredWiresSpec c.clockSource) := by
  cases c with
  | mk hw source rate legacy raw sample synth full root =>
    cases source
    · unfold AllOutputsDriven
      exact (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 46) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0", "red_pitaya_infr_inst/dsp_clk_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[9]", "red_pitaya_infr_inst/bufg_sysclk/O[9]", "red_pitaya_infr_inst/dsp_clk", "top/sys_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 0) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 0) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 169) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 96) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 115) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 142) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 125) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 63) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 47) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/dsp_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[8]", "red_pitaya_infr_inst/bufg_sysclk/O[8]", "red_pitaya_infr_inst/dsp_clk_p90", "top/sys_clk90"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 1) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 1) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 171) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 97) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 116) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 143) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 126) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 64) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 48) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dsp_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[7]", "red_pitaya_infr_inst/bufg_sysclk/O[7]", "red_pitaya_infr_inst/dsp_clk_p180", "top/sys_clk180"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 2) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 2) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 173) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 98) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 117) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 144) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 127) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 65) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 49) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dsp_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[6]", "red_pitaya_infr_inst/bufg_sysclk/O[6]", "red_pitaya_infr_inst/dsp_clk_p270", "top/sys_clk270"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 3) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 3) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 175) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 99) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 118) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 145) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 128) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 66) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 51) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/adc_clk_125_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[5]", "red_pitaya_infr_inst/bufg_sysclk/O[5]", "red_pitaya_infr_inst/adc_clk_125", "top/adc_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 4) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 4) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 189) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 106) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 119) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 146) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 129) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 68) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 56) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dac_clk_250_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[4]", "red_pitaya_infr_inst/bufg_sysclk/O[4]", "red_pitaya_infr_inst/dac_clk_250", "top/dac_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 5) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 5) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 191) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 107) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 120) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 147) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 130) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 73) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 57) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dac_clk_250_mmcm_p315", "red_pitaya_infr_inst/bufg_sysclk/I[3]", "red_pitaya_infr_inst/bufg_sysclk/O[3]", "red_pitaya_infr_inst/dac_clk_250_p315", "top/dac_clk_p"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 6) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 6) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 193) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 108) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 121) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 148) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 131) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 74) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 52) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4", "red_pitaya_infr_inst/adc_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[2]", "red_pitaya_infr_inst/bufg_sysclk/O[2]", "red_pitaya_infr_inst/adc_clk_p90", "top/adc_clk90"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 7) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 7) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 195) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 109) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 122) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 149) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 132) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 69) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 53) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5", "red_pitaya_infr_inst/adc_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[1]", "red_pitaya_infr_inst/bufg_sysclk/O[1]", "red_pitaya_infr_inst/adc_clk_p180", "top/adc_clk180"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 8) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 8) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 196) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 110) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 123) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 150) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 133) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 70) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 54) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6", "red_pitaya_infr_inst/adc_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[0]", "red_pitaya_infr_inst/bufg_sysclk/O[0]", "red_pitaya_infr_inst/adc_clk_p270", "top/adc_clk270"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 9) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 9) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 197) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 111) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 124) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 151) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 134) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 71) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 50) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_reset_sync/sync[1]", "red_pitaya_infr_inst/dsp_reset_sync/rst", "red_pitaya_infr_inst/dsp_rst", "top/sys_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 10) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 10) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 225) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 152) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 137) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 67) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 55) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "top/adc_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 11) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 11) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 230) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 153) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 140) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 72) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 58) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "red_pitaya_infr_inst/dac_rst", "top/dac_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 12) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 11) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 230) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 153) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 140) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 175) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 75) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 3) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/axil_clk", "top/axil_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 13) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 12) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 115) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 184) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 0) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 4) (h := by decide) rfl),
    ["red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_reset", "red_pitaya_bd_inst/axil_rst", "top/axil_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 14) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 13) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 122) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 191) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 1) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 5) (h := by decide) rfl),
    ["red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_aresetn", "red_pitaya_bd_inst/axil_rst_n", "top/axil_rst_n"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 15) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 14) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 121) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 190) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 2) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 26) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_araddr", "top/M_AXI_araddr"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 16) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 232) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 43) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 27) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arprot", "top/M_AXI_arprot"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 17) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 233) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 44) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 29) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arvalid", "top/M_AXI_arvalid"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 18) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 235) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 46) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 30) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awaddr", "top/M_AXI_awaddr"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 19) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 236) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 47) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 31) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awprot", "top/M_AXI_awprot"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 20) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 237) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 48) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 33) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awvalid", "top/M_AXI_awvalid"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 21) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 239) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 50) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 34) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_bready", "top/M_AXI_bready"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 22) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 240) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 51) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 38) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_rready", "top/M_AXI_rready"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 23) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 244) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 55) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 41) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wdata", "top/M_AXI_wdata"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 24) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 247) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 58) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 43) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wstrb", "top/M_AXI_wstrb"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 25) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 249) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 60) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 44) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wvalid", "top/M_AXI_wvalid"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 26) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 250) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 61) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 61) (h := by decide) rfl),
    ["const/1'b1", "sys_block_counter_inst/we", "top/sys_clkcounter_we"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 27) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 16) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 2) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 251) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 79) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 62) (h := by decide) rfl),
    ["sys_block_counter_inst/count_out", "top/sys_clkcounter_cdc"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 28) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 17) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 234) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 80) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 63) (h := by decide) rfl),
    ["sys_block_counter_cdc_inst/sBus", "sys_block_counter_cdc_inst/OP_BUS", "top/sys_clkcounter_in"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 29) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 18) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 243) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 252) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 85) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 59) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0", "red_pitaya_infr_inst/dsp_clk_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[9]", "red_pitaya_infr_inst/bufg_sysclk/O[9]", "red_pitaya_infr_inst/dsp_clk", "top/sys_clk", "top/user_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 30) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 0) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 169) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 96) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 115) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 142) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 125) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 63) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 86) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 64) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/dsp_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[8]", "red_pitaya_infr_inst/bufg_sysclk/O[8]", "red_pitaya_infr_inst/dsp_clk_p90", "top/sys_clk90", "top/user_clk90"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 31) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 1) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 171) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 97) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 116) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 143) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 126) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 64) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 87) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 65) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dsp_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[7]", "red_pitaya_infr_inst/bufg_sysclk/O[7]", "red_pitaya_infr_inst/dsp_clk_p180", "top/sys_clk180", "top/user_clk180"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 32) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 2) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 173) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 98) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 117) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 144) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 127) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 65) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 88) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 66) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dsp_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[6]", "red_pitaya_infr_inst/bufg_sysclk/O[6]", "red_pitaya_infr_inst/dsp_clk_p270", "top/sys_clk270", "top/user_clk270"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 33) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 3) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 175) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 99) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 118) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 145) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 128) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 66) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 89) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 60) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_reset_sync/sync[1]", "red_pitaya_infr_inst/dsp_reset_sync/rst", "red_pitaya_infr_inst/dsp_rst", "top/sys_rst", "top/user_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .system)) (i := 34) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 10) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 225) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 152) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 137) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 67) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 90) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩⟩,
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
    · unfold AllOutputsDriven
      exact (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 46) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0", "red_pitaya_infr_inst/dsp_clk_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[9]", "red_pitaya_infr_inst/bufg_sysclk/O[9]", "red_pitaya_infr_inst/dsp_clk", "top/sys_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 0) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 0) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 169) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 96) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 115) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 142) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 125) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 63) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 47) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/dsp_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[8]", "red_pitaya_infr_inst/bufg_sysclk/O[8]", "red_pitaya_infr_inst/dsp_clk_p90", "top/sys_clk90"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 1) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 1) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 171) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 97) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 116) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 143) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 126) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 64) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 48) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dsp_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[7]", "red_pitaya_infr_inst/bufg_sysclk/O[7]", "red_pitaya_infr_inst/dsp_clk_p180", "top/sys_clk180"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 2) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 2) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 173) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 98) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 117) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 144) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 127) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 65) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 49) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dsp_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[6]", "red_pitaya_infr_inst/bufg_sysclk/O[6]", "red_pitaya_infr_inst/dsp_clk_p270", "top/sys_clk270"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 3) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 3) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 175) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 99) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 118) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 145) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 128) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 66) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 51) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/adc_clk_125_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[5]", "red_pitaya_infr_inst/bufg_sysclk/O[5]", "red_pitaya_infr_inst/adc_clk_125", "top/adc_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 4) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 4) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 189) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 106) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 119) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 146) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 129) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 68) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 56) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dac_clk_250_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[4]", "red_pitaya_infr_inst/bufg_sysclk/O[4]", "red_pitaya_infr_inst/dac_clk_250", "top/dac_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 5) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 5) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 191) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 107) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 120) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 147) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 130) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 73) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 57) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dac_clk_250_mmcm_p315", "red_pitaya_infr_inst/bufg_sysclk/I[3]", "red_pitaya_infr_inst/bufg_sysclk/O[3]", "red_pitaya_infr_inst/dac_clk_250_p315", "top/dac_clk_p"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 6) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 6) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 193) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 108) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 121) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 148) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 131) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 74) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 52) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4", "red_pitaya_infr_inst/adc_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[2]", "red_pitaya_infr_inst/bufg_sysclk/O[2]", "red_pitaya_infr_inst/adc_clk_p90", "top/adc_clk90"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 7) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 7) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 195) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 109) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 122) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 149) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 132) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 69) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 53) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5", "red_pitaya_infr_inst/adc_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[1]", "red_pitaya_infr_inst/bufg_sysclk/O[1]", "red_pitaya_infr_inst/adc_clk_p180", "top/adc_clk180"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 8) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 8) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 196) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 110) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 123) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 150) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 133) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 70) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 54) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6", "red_pitaya_infr_inst/adc_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[0]", "red_pitaya_infr_inst/bufg_sysclk/O[0]", "red_pitaya_infr_inst/adc_clk_p270", "top/adc_clk270"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 9) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 9) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 197) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 111) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 124) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 151) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 134) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 71) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 50) (h := by decide) rfl),
    ["red_pitaya_infr_inst/dsp_reset_sync/sync[1]", "red_pitaya_infr_inst/dsp_reset_sync/rst", "red_pitaya_infr_inst/dsp_rst", "top/sys_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 10) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 10) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 225) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 152) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 137) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 67) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 55) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "top/adc_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 11) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 11) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 230) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 153) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 140) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 72) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 58) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "red_pitaya_infr_inst/dac_rst", "top/dac_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 12) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 11) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 230) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 153) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 140) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 175) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 75) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 3) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/axil_clk", "top/axil_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 13) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 12) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 115) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 184) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 0) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 4) (h := by decide) rfl),
    ["red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_reset", "red_pitaya_bd_inst/axil_rst", "top/axil_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 14) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 13) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 122) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 191) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 1) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 5) (h := by decide) rfl),
    ["red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_aresetn", "red_pitaya_bd_inst/axil_rst_n", "top/axil_rst_n"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 15) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 14) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 121) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 190) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 2) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 26) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_araddr", "top/M_AXI_araddr"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 16) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 232) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 43) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 27) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arprot", "top/M_AXI_arprot"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 17) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 233) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 44) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 29) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arvalid", "top/M_AXI_arvalid"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 18) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 235) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 46) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 30) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awaddr", "top/M_AXI_awaddr"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 19) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 236) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 47) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 31) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awprot", "top/M_AXI_awprot"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 20) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 237) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 48) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 33) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awvalid", "top/M_AXI_awvalid"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 21) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 239) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 50) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 34) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_bready", "top/M_AXI_bready"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 22) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 240) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 51) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 38) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_rready", "top/M_AXI_rready"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 23) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 244) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 55) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 41) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wdata", "top/M_AXI_wdata"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 24) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 247) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 58) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 43) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wstrb", "top/M_AXI_wstrb"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 25) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 249) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 60) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 44) (h := by decide) rfl),
    ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wvalid", "top/M_AXI_wvalid"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 26) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 15) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 124) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 177) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 250) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 61) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 61) (h := by decide) rfl),
    ["const/1'b1", "sys_block_counter_inst/we", "top/sys_clkcounter_we"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 27) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 16) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 2) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 251) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 79) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 62) (h := by decide) rfl),
    ["sys_block_counter_inst/count_out", "top/sys_clkcounter_cdc"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 28) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 17) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 234) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 80) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 63) (h := by decide) rfl),
    ["sys_block_counter_cdc_inst/sBus", "sys_block_counter_cdc_inst/OP_BUS", "top/sys_clkcounter_in"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 29) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 18) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 243) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 252) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 85) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 59) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/adc_clk_125_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[5]", "red_pitaya_infr_inst/bufg_sysclk/O[5]", "red_pitaya_infr_inst/adc_clk_125", "top/adc_clk", "top/user_clk"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 30) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 4) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 189) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 106) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 119) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 146) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 129) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 68) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 86) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 64) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4", "red_pitaya_infr_inst/adc_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[2]", "red_pitaya_infr_inst/bufg_sysclk/O[2]", "red_pitaya_infr_inst/adc_clk_p90", "top/adc_clk90", "top/user_clk90"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 31) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 7) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 195) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 109) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 122) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 149) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 132) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 69) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 87) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 65) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5", "red_pitaya_infr_inst/adc_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[1]", "red_pitaya_infr_inst/bufg_sysclk/O[1]", "red_pitaya_infr_inst/adc_clk_p180", "top/adc_clk180", "top/user_clk180"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 32) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 8) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 196) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 110) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 123) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 150) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 133) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 70) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 88) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 66) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6", "red_pitaya_infr_inst/adc_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[0]", "red_pitaya_infr_inst/bufg_sysclk/O[0]", "red_pitaya_infr_inst/adc_clk_p270", "top/adc_clk270", "top/user_clk270"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 33) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 9) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 197) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 111) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 124) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 151) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 134) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 71) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 89) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 60) (h := by decide) rfl),
    ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "top/adc_rst", "top/user_rst"],
    (List.mem_of_getElem (l := (outputDriverRoutes .adc)) (i := 34) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 11) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 230) (h := by decide) rfl), rfl, by decide,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 153) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 140) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 72) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 90) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩⟩,
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem declared_inouts_are_connected (source : ClockSource) :
    ∀ output ∈ requiredInoutNodes,
      InoutConnected declaredNodesSpec (requiredWiresSpec source) output := by
  cases source
  · exact (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 6) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrp", "top/FIXED_IO_ddr_vrp"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 0) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 192) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 3) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 4) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 193) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 7) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrn", "top/FIXED_IO_ddr_vrn"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 1) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 194) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 5) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 6) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 195) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 8) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_we_n", "top/DDR_we_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 2) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 196) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 7) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 8) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 197) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 9) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_RAS_n", "top/DDR_RAS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 3) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 198) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 9) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 10) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 199) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 10) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ODT", "top/DDR_ODT"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 4) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 200) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 11) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 12) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 201) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 11) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_reset_n", "top/DDR_reset_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 5) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 202) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 13) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 14) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 203) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 12) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_p", "top/DDR_DQS_p"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 6) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 204) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 15) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 16) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 205) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 13) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_n", "top/DDR_DQS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 7) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 206) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 17) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 18) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 207) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 14) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQ", "top/DDR_DQ"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 8) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 208) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 19) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 20) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 209) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 15) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DM", "top/DDR_DM"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 9) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 210) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 21) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 22) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 211) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 16) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CS_n", "top/DDR_CS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 10) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 212) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 23) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 24) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 213) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 17) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CKE", "top/DDR_CKE"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 11) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 214) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 25) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 26) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 215) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 18) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_p", "top/DDR_Ck_p"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 12) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 216) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 27) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 28) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 217) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 19) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_n", "top/DDR_Ck_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 13) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 218) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 29) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 30) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 219) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 20) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CAS_n", "top/DDR_CAS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 14) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 220) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 31) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 32) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 221) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 21) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ba", "top/DDR_ba"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 15) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 222) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 33) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 34) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 223) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 22) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Addr", "top/DDR_Addr"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 16) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 224) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 35) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 36) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 225) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 23) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_porb", "top/FIXED_IO_ps_porb"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 17) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 226) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 37) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 38) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 227) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 24) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_srstb", "top/FIXED_IO_ps_srstb"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 18) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 228) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 39) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 40) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 229) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 25) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_clk", "top/FIXED_IO_ps_clk"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 19) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 230) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 41) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 42) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 231) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .system)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 6) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrp", "top/FIXED_IO_ddr_vrp"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 0) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 192) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 3) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 4) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 193) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 7) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrn", "top/FIXED_IO_ddr_vrn"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 1) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 194) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 5) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 6) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 195) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 8) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_we_n", "top/DDR_we_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 2) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 196) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 7) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 8) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 197) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 9) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_RAS_n", "top/DDR_RAS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 3) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 198) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 9) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 10) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 199) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 10) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ODT", "top/DDR_ODT"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 4) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 200) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 11) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 12) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 201) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 11) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_reset_n", "top/DDR_reset_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 5) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 202) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 13) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 14) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 203) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 12) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_p", "top/DDR_DQS_p"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 6) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 204) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 15) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 16) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 205) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 13) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_n", "top/DDR_DQS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 7) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 206) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 17) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 18) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 207) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 14) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQ", "top/DDR_DQ"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 8) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 208) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 19) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 20) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 209) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 15) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DM", "top/DDR_DM"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 9) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 210) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 21) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 22) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 211) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 16) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CS_n", "top/DDR_CS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 10) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 212) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 23) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 24) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 213) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 17) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CKE", "top/DDR_CKE"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 11) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 214) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 25) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 26) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 215) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 18) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_p", "top/DDR_Ck_p"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 12) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 216) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 27) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 28) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 217) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 19) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_n", "top/DDR_Ck_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 13) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 218) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 29) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 30) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 219) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 20) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CAS_n", "top/DDR_CAS_n"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 14) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 220) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 31) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 32) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 221) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 21) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ba", "top/DDR_ba"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 15) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 222) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 33) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 34) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 223) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 22) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Addr", "top/DDR_Addr"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 16) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 20) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 112) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 179) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 224) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 35) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 36) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 225) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 178) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 23) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_porb", "top/FIXED_IO_ps_porb"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 17) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 226) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 37) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 38) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 227) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 24) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_srstb", "top/FIXED_IO_ps_srstb"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 18) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 228) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 39) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 40) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 229) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (List.forall_mem_cons.mpr ⟨⟨(List.mem_of_getElem (l := declaredNodesSpec) (i := 25) (h := by decide) rfl),
    ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_clk", "top/FIXED_IO_ps_clk"],
    (List.mem_of_getElem (l := inoutRoutes) (i := 19) (h := by decide) rfl),
    (List.mem_of_getElem (l := concreteDriverOrigins) (i := 19) (h := by decide) rfl), (List.mem_of_getElem (l := declaredNodesSpec) (i := 113) (h := by decide) rfl), rfl,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 181) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 230) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 41) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩,
    ⟨by decide,
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 42) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 231) (h := by decide) rfl),
      (List.forall_mem_cons.mpr ⟨(List.mem_of_getElem (l := (requiredWiresSpec .adc)) (i := 180) (h := by decide) rfl),
      (by intro item h; cases h)⟩)⟩)⟩)⟩⟩,
      (by intro item h; cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

/-- Every generated wire has two declared endpoints for arbitrary configuration
and factor values; no default-configuration or successful-build hypothesis. -/
theorem generated_wire_endpoints_exist (c : Config) (f : Clock.Factors) :
    AllEndpointsPresent (generatedNodes c f) (generatedWires c f) := by
  rw [(generated_topology_is_source_complete c f).1,
      (generated_topology_is_source_complete c f).2]
  exact declared_wire_endpoints_exist c.clockSource

/-- Fixed public outputs have a nonempty path from concrete source component or
state drivers. The output set does not shrink when generated wiring is deleted. -/
theorem generated_public_outputs_have_drivers (c : Config) (f : Clock.Factors) :
    AllOutputsDriven c (generatedNodes c f) (generatedWires c f) := by
  rw [(generated_topology_is_source_complete c f).1,
      (generated_topology_is_source_complete c f).2]
  exact declared_outputs_have_concrete_drivers c

theorem generated_inout_endpoints_connected (c : Config) (f : Clock.Factors) :
    ∀ output ∈ requiredInoutNodes,
      InoutConnected (generatedNodes c f) (generatedWires c f) output := by
  rw [(generated_topology_is_source_complete c f).1,
      (generated_topology_is_source_complete c f).2]
  exact declared_inouts_are_connected c.clockSource

set_option maxRecDepth 4096 in
theorem structural_netlist_complete (c : Config) (f : Clock.Factors) :
    StructuralSpec c (generatedNodes c f) (generatedWires c f) := by
  constructor
  · rw [(generated_topology_is_source_complete c f).1]; decide
  · rw [(generated_topology_is_source_complete c f).2]
    cases c.clockSource <;> decide
  · decide
  · exact generated_wire_endpoints_exist c f
  · rw [(generated_topology_is_source_complete c f).2]
    exact fun _ h => h
  · exact generated_public_outputs_have_drivers c f
  · exact generated_inout_endpoints_connected c f

end Structural
-- END XPS_RED_PITAYA STRUCTURAL CONTRACT

end CasperLean.XpsRedPitaya

namespace CasperLean.XpsRedPitaya
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "xps_red_pitaya"
  kind := "platform"
  notes := "Resolve board initialization, clocks and compiler actions."

theorem contract (c : Config) (library : Bool) (hubs : List String)
    (ctx : CompilerContext) (selector : String) (callback : CallbackState) (cycles : Nat) :
    ConfigurationCases c ∧
    PlanSpec c (resolvedFactors c.clockRate) (runPlan c) ∧
    InitSpec library hubs c.hardware (initializeMask library hubs c.hardware) ∧
    CompilerSpec ctx c (compilePlan ctx c) ∧
    CallbackSpec selector callback (clockCallback selector callback) ∧
    EmptyTraceSpec cycles (simulateEmpty cycles) ∧
    firstMissing familyAvailable (clockRequirements c.clockSource) = none :=
  complete_contract c library hubs ctx selector callback cycles

end Simulink
end CasperLean.XpsRedPitaya
