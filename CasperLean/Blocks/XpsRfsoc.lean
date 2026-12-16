import Std

/-!
The source platform mask has no data ports or child blocks.  Its substantive
observable behavior is configuration, not an RF data stream.  The exact menu
and default strings below come from the pinned xps_library SLX, SID 262:264.
The ASCII parser is a concrete frontend for advertised menu values.  Equality
with MATLAB regexp on arbitrary Unicode/raw MATLAB values is not asserted.
-/

namespace Casper.Blocks.XpsRfsoc

inductive Hardware where
  | rfsoc4x2 | zcu216 | zcu208 | zcu111 | zrf16_49dr | zrf16_29dr | rfsoc2x2
  deriving DecidableEq, BEq

inductive SynthesisTool where
  | leonardoSpectrum | synplify | synplifyPro | xst
  deriving DecidableEq, BEq

def Hardware.platformName : Hardware → String
  | .rfsoc4x2 => "RFSoC4x2"
  | .zcu216 => "ZCU216"
  | .zcu208 => "ZCU208"
  | .zcu111 => "ZCU111"
  | .zrf16_49dr => "ZRF16_49dr"
  | .zrf16_29dr => "ZRF16_29dr"
  | .rfsoc2x2 => "RFSoC2x2"

def Hardware.partName : Hardware → String
  | .rfsoc4x2 => "xczu48dr-ffvg1517-2-e"
  | .zcu216 => "xczu49dr-ffvf1760-2-e"
  | .zcu208 => "xczu48dr-fsvg1517-2-e"
  | .zcu111 => "xczu28dr-ffvg1517-2-e"
  | .zrf16_49dr => "xczu49dr-ffvf1760-2-e"
  | .zrf16_29dr => "xczu29dr-ffvf1760-2-e"
  | .rfsoc2x2 => "xczu28dr-ffvg1517-2-e"

def Hardware.jasperName : Hardware → String
  | .rfsoc4x2 => "rfsoc4x2"
  | .zcu216 => "zcu216"
  | .zcu208 => "zcu208"
  | .zcu111 => "zcu111"
  | .zrf16_49dr => "zrf16_49dr"
  | .zrf16_29dr => "zrf16_29dr"
  | .rfsoc2x2 => "rfsoc2x2"

def Hardware.maskValue (board : Hardware) : String :=
  board.platformName ++ ":" ++ board.partName

def SynthesisTool.maskValue : SynthesisTool → String
  | .leonardoSpectrum => "Leonardo Spectrum"
  | .synplify => "Synplify"
  | .synplifyPro => "Synplify Pro"
  | .xst => "XST"

def hardwareMenu : List Hardware :=
  [.rfsoc4x2, .zcu216, .zcu208, .zcu111, .zrf16_49dr, .zrf16_29dr, .rfsoc2x2]

def synthesisMenu : List SynthesisTool :=
  [.leonardoSpectrum, .synplify, .synplifyPro, .xst]

structure Parameters where
  hwSys : String
  clkSrc : String
  clkRate : String
  plClkRate : String
  samplePeriod : String
  synthesisTool : String
  deriving DecidableEq, BEq

def parameterNames : List String :=
  ["hw_sys", "clk_src", "clk_rate", "pl_clk_rate", "sample_period", "synthesis_tool"]

/-- Edit expressions remain arbitrary strings; the callback does not evaluate them. -/
def menuParameters (board : Hardware) (tool : SynthesisTool)
    (userRate plRate period : String) : Parameters :=
  { hwSys := board.maskValue, clkSrc := "adc_clk", clkRate := userRate,
    plClkRate := plRate, samplePeriod := period, synthesisTool := tool.maskValue }

def defaultParameters : Parameters :=
  menuParameters .rfsoc4x2 .xst "245.76" "122.88" "1"

/-- This predicate describes the advertised menu space, without numeric guards. -/
def Advertised (p : Parameters) : Prop :=
  ∃ board : Hardware, ∃ tool : SynthesisTool,
    p.hwSys = board.maskValue ∧ p.clkSrc = "adc_clk" ∧
      p.synthesisTool = tool.maskValue

theorem configurations_exhaustive (board : Hardware) (tool : SynthesisTool) :
    board ∈ hardwareMenu ∧ tool ∈ synthesisMenu := by
  constructor
  · cases board <;> simp [hardwareMenu]
  · cases tool <;> simp [synthesisMenu]

theorem menu_cardinalities :
    hardwareMenu.length = 7 ∧ synthesisMenu.length = 4 ∧
      hardwareMenu.Nodup ∧ synthesisMenu.Nodup ∧ parameterNames.length = 6 := by
  decide

theorem menu_parameters_advertised (board : Hardware) (tool : SynthesisTool)
    (userRate plRate period : String) :
    Advertised (menuParameters board tool userRate plRate period) := by
  exact ⟨board, tool, rfl, rfl, rfl⟩

theorem advertised_exhaustive (p : Parameters) (h : Advertised p) :
    ∃ board : Hardware, ∃ tool : SynthesisTool,
      p = menuParameters board tool p.clkRate p.plClkRate p.samplePeriod := by
  obtain ⟨board, tool, hhw, hclk, htool⟩ := h
  refine ⟨board, tool, ?_⟩
  cases p
  simp_all [menuParameters]

theorem all_edit_expressions_preserved (board : Hardware) (tool : SynthesisTool)
    (userRate plRate period : String) :
    (menuParameters board tool userRate plRate period).clkRate = userRate ∧
    (menuParameters board tool userRate plRate period).plClkRate = plRate ∧
    (menuParameters board tool userRate plRate period).samplePeriod = period := by
  exact ⟨rfl, rfl, rfl⟩

theorem literal_defaults :
    defaultParameters =
      { hwSys := "RFSoC4x2:xczu48dr-ffvg1517-2-e", clkSrc := "adc_clk",
        clkRate := "245.76", plClkRate := "122.88", samplePeriod := "1",
        synthesisTool := "XST" } := by
  decide

structure Interface where
  inputPorts : List String
  outputPorts : List String
  blocks : List String
  lines : List (String × String)
  deriving DecidableEq, BEq

def sourceInterface : Interface := ⟨[], [], [], []⟩

theorem source_interface_empty :
    sourceInterface.inputPorts = [] ∧ sourceInterface.outputPorts = [] ∧
      sourceInterface.blocks = [] ∧ sourceInterface.lines = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

structure ParsedHardware where
  platformName : String
  partName : String
  deriving DecidableEq, BEq

def asciiWord (c : Char) : Bool :=
  decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ c.toNat = 95)

def splitAsciiWord : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if asciiWord c then
      let result := splitAsciiWord rest
      (c :: result.1, result.2)
    else ([], c :: rest)

def removeOptionalColon : List Char → List Char
  | ':' :: rest => rest
  | rest => rest

/-- Greedy ASCII word prefix, optional colon, then an uninterpreted suffix. -/
def parseAscii (raw : String) : Option ParsedHardware :=
  let pieces := splitAsciiWord raw.toList
  match pieces.1 with
  | [] => none
  | _ :: _ => some
      { platformName := String.ofList pieces.1,
        partName := String.ofList (removeOptionalColon pieces.2) }

theorem parseAscii_menu (board : Hardware) :
    parseAscii board.maskValue =
      some { platformName := board.platformName, partName := board.partName } := by
  cases board <;> decide

theorem parser_boundary_witnesses :
    parseAscii "" = none ∧
    parseAscii ":xczu48dr" = none ∧
    parseAscii "-bad:part" = none ∧
    parseAscii "ZCU216" = some ⟨"ZCU216", ""⟩ ∧
    parseAscii "_board:part:tail" = some ⟨"_board", "part:tail"⟩ ∧
    parseAscii "7" = some ⟨"7", ""⟩ := by
  decide

/-! Fixed platform entry point and the RFSoC-specific timing and revision
projections of the generator. These execute separately from the six-field mask
callback. The timing model starts after platform and hub discovery. -/

def maskFileStem : String := "xps_vmc_conf_mask"

def maskFunction : String := "xps_vmc_conf_mask"

def platformCalls : List (String × String) :=
  [("262:263", "xps_vmc_conf_mask"), ("262:264", "xps_vmc_conf_mask"),
   ("262:265", "xps_vmc_conf_mask")]

theorem mask_entrypoints_resolve (sid name : String)
    (caller : (sid, name) ∈ platformCalls) :
    name = maskFunction ∧ maskFunction = maskFileStem ∧
    ("262:264", name) ∈ platformCalls := by
  simp [platformCalls] at caller
  rcases caller with h | h | h <;> simp [h.2, platformCalls, maskFunction, maskFileStem]

namespace Timing

/-- The numeric case is the resolved real scalar in the binary64 model.
Invalid shape, type or complex values use the invalid alternative. -/
inductive Value where
  | numeric (value : Float)
  | logical (value : Bool)
  | text (value : String)
  | invalid

def lookup : List (String × Value) → String → Option Value
  | [], _ => none
  | (key, value) :: rest, name =>
      if key = name then some value else lookup rest name

def number (parse : String → Float) : Value → Option Float
  | .numeric value => some value
  | .logical bit => some (if bit then 1 else 0)
  | .text text => some (parse text)
  | .invalid => none

def validate (x : Float) : Option Float :=
  if x.isFinite then if 0 < x then some x else none else none

def Valid (x : Float) : Prop := x.isFinite = true ∧ 0 < x

def platformValue (parse : String → Float) (workspace : List (String × Value))
    (name : String) (fallback : Value) : Option Float :=
  (number parse ((lookup workspace name).getD fallback)).bind validate

theorem mask_first_match (before after : List (String × Value))
    (name : String) (v : Value) (fresh : ∀ p ∈ before, p.1 ≠ name) :
    lookup (before ++ (name, v) :: after) name = some v := by
  induction before with
  | nil => simp [lookup]
  | cons p ps ih =>
    have hn := fresh p (by simp)
    have rest : ∀ q ∈ ps, q.1 ≠ name := fun q h => fresh q (by simp [h])
    rcases p with ⟨k, val⟩
    simp [lookup, hn, ih rest]

theorem validation_iff (x y : Float) :
    validate x = some y ↔ Valid x ∧ x = y := by
  by_cases hf : x.isFinite = true <;> by_cases hp : 0 < x <;>
    simp [validate, Valid, hf, hp]

theorem successful_value_valid (parse : String → Float) (ws : List (String × Value))
    (name : String) (raw : Value) (x : Float)
    (ok : platformValue parse ws name raw = some x) : Valid x := by
  unfold platformValue at ok
  cases h : number parse ((lookup ws name).getD raw) with
  | none => simp [h] at ok
  | some n =>
    have hv : validate n = some x := by simpa [h] using ok
    obtain ⟨good, rfl⟩ := (validation_iff n x).mp hv
    exact good

theorem evaluation_overrides_text (parse : String → Float) (ws : List (String × Value))
    (name raw : String) (x : Float) (found : lookup ws name = some (.numeric x))
    (valid : Valid x) :
    platformValue parse ws name (.text raw) = some x := by
  simpa [platformValue, found, number] using (validation_iff x x).mpr ⟨valid, rfl⟩

theorem legacy_text_fallback (parse : String → Float) (ws : List (String × Value))
    (name raw : String) (missing : lookup ws name = none) :
    platformValue parse ws name (.text raw) = validate (parse raw) := by
  simp [platformValue, missing, number]

/-- Only an absent DialogParameters field selects the legacy default.
An invalid value in a present field cannot fall back to one. -/
def sampleValue (parse : String → Float) (ws : List (String × Value))
    (field : Option Value) : Option Float :=
  match field with
  | none => some 1
  | some raw => platformValue parse ws "sample_period" raw

inductive Encoding where
  | formatted17 (value : Float)
  | labelRounded3 (value : Float)

structure Request where
  key : String
  payload : Encoding

def vmc (parse : String → Float) (ws : List (String × Value)) (clock : Value)
    (sample : Option Value) : Option (List Request) := do
  let rate ← platformValue parse ws "clk_rate" clock
  let period := 1000 / rate
  if period.isFinite then
    let step ← sampleValue parse ws sample
    return [⟨"FPGAClockPeriod", .formatted17 period⟩,
            ⟨"SimulinkSystemPeriod", .formatted17 step⟩]
  else none

/-- Projection of gen_block_file on the advertised clock and sample fields.
A label is a separate request, never a rounded replacement for clk_rate. -/
def exportTiming (parse : String → Float) (ws : List (String × Value)) (clock sample : Value)
    (hasRfdc : Bool) : Option (List Request) := do
  let rate ← platformValue parse ws "clk_rate" clock
  let step ← platformValue parse ws "sample_period" sample
  return (if hasRfdc then [⟨"rfdc_clk_label", .labelRounded3 rate⟩] else []) ++
    [⟨"clk_rate", .formatted17 rate⟩, ⟨"sample_period", .formatted17 step⟩]

/-- Independent specification over the two validated scalar results and the
finite reciprocal check. Absence represents failure before any timing writes. -/
def VmcSpec (rate step : Option Float) (result : Option (List Request)) : Prop :=
  match rate, step with
  | some r, some s =>
    (if (1000 / r).isFinite then
       result = some [⟨"FPGAClockPeriod", .formatted17 (1000 / r)⟩,
                      ⟨"SimulinkSystemPeriod", .formatted17 s⟩]
     else result = none)
  | _, _ => result = none

theorem vmc_contract (parse : String → Float) (ws : List (String × Value))
    (clock : Value) (sample : Option Value) :
    VmcSpec (platformValue parse ws "clk_rate" clock)
      (sampleValue parse ws sample) (vmc parse ws clock sample) := by
  cases h : platformValue parse ws "clk_rate" clock with
  | none => simp [VmcSpec, vmc, h]
  | some r =>
    cases hs : sampleValue parse ws sample <;> cases hf : (1000 / r).isFinite <;>
      simp [VmcSpec, vmc, h, hs, hf]

theorem resolved_timing_agreement (parse : String → Float)
    (ws : List (String × Value)) (clock sample : Value) (rate step : Float) (hasRfdc : Bool)
    (hc : platformValue parse ws "clk_rate" clock = some rate)
    (hs : platformValue parse ws "sample_period" sample = some step)
    (finite : (1000 / rate).isFinite = true) :
    Valid rate ∧ Valid step ∧
    vmc parse ws clock (some sample) = some
      [⟨"FPGAClockPeriod", .formatted17 (1000 / rate)⟩,
       ⟨"SimulinkSystemPeriod", .formatted17 step⟩] ∧
    exportTiming parse ws clock sample hasRfdc = some
      ((if hasRfdc then [⟨"rfdc_clk_label", .labelRounded3 rate⟩] else []) ++
       [⟨"clk_rate", .formatted17 rate⟩, ⟨"sample_period", .formatted17 step⟩]) := by
  refine ⟨successful_value_valid _ _ _ _ _ hc, successful_value_valid _ _ _ _ _ hs, ?_, ?_⟩
  · simp [vmc, hc, finite, sampleValue, hs]
  · simp [exportTiming, hc, hs]

theorem sample_default_only_if_absent (parse : String → Float)
    (ws : List (String × Value)) (sample : Value) :
    sampleValue parse ws none = some 1 ∧
    sampleValue parse ws (some sample) = platformValue parse ws "sample_period" sample :=
  ⟨rfl, rfl⟩

theorem invalid_sample_rejected (parse : String → Float)
    (ws : List (String × Value)) (clock sample : Value)
    (invalid : platformValue parse ws "sample_period" sample = none) :
    vmc parse ws clock (some sample) = none := by
  have h := vmc_contract parse ws clock (some sample)
  cases hr : platformValue parse ws "clk_rate" clock <;>
    simpa [VmcSpec, hr, sampleValue, invalid] using h

theorem period_overflow_rejected (parse : String → Float)
    (ws : List (String × Value)) (clock : Value) (sample : Option Value) (rate : Float)
    (hc : platformValue parse ws "clk_rate" clock = some rate)
    (overflow : (1000 / rate).isFinite = false) :
    vmc parse ws clock sample = none := by
  simp [vmc, hc, overflow]

theorem workspace_compilation (parse : String → Float) (rawClock rawSample : String)
    (rate step : Float) (hr : Valid rate) (hs : Valid step)
    (hz : (1000 / rate).isFinite = true) :
    vmc parse [("clk_rate", .numeric rate), ("sample_period", .numeric step)]
        (.text rawClock) (some (.text rawSample)) =
      some [⟨"FPGAClockPeriod", .formatted17 (1000 / rate)⟩,
            ⟨"SimulinkSystemPeriod", .formatted17 step⟩] := by
  let ws : List (String × Value) := [("clk_rate", .numeric rate), ("sample_period", .numeric step)]
  have hc := evaluation_overrides_text parse ws "clk_rate" rawClock rate (by simp [ws, lookup]) hr
  have hv := evaluation_overrides_text parse ws "sample_period" rawSample step (by simp [ws, lookup]) hs
  exact (resolved_timing_agreement parse ws _ _ rate step false hc hv hz).2.2.1

theorem expression_and_edited_sample (parse : String → Float) :
    vmc parse [("clk_rate", .numeric 100), ("sample_period", .numeric 2)]
        (.text "50*2") (some (.text "2")) =
      some [⟨"FPGAClockPeriod", .formatted17 10⟩,
            ⟨"SimulinkSystemPeriod", .formatted17 2⟩] := by
  exact workspace_compilation parse "50*2" "2" 100 2
    (by unfold Valid; decide) (by unfold Valid; decide) (by decide)

end Timing

namespace Revision

/-- Distinguish a packed integer from the legacy literal-hexadecimal path. -/
inductive RegisterDefault where
  | integer (n : Nat)
  | hexText (digits : String)

inductive RegisterAction where
  | formatHex (n : Nat)
  | preserveHex (digits : String)
  | overflow
  deriving DecidableEq

def registerAction : RegisterDefault → RegisterAction
  | .integer n => if n < 2^32 then .formatHex n else .overflow
  | .hexText digits => .preserveHex digits

def revRegister (major minor : Nat) : RegisterAction :=
  registerAction (.integer ((major <<< 16) + minor))

theorem numeric_revision_contract (major minor : Nat)
    (major16 : major < 65536) (minor16 : minor < 65536) :
    revRegister major minor = .formatHex (major * 2^16 + minor) ∧
    (major * 2^16 + minor) / 65536 = major ∧
    (major * 2^16 + minor) % 65536 = minor := by
  have bound : major * 2^16 + minor < 2^32 := by omega
  constructor
  · simp only [revRegister, Nat.shiftLeft_eq, registerAction, ite_eq_left bound]
  · omega

theorem rfsoc4x2_revision :
    revRegister 2 0 = .formatHex 0x20000 ∧
    revRegister 10 15 = .formatHex 0xA000F ∧
    revRegister 2 0 ≠ .preserveHex "131072" := by
  decide

end Revision

end Casper.Blocks.XpsRfsoc
