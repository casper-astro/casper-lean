import Std
import Init.Data.Nat.ToString

/-!
Resolved generator and empty Simulink interface for xps_library/IO/i2c_interface.
Source pin: 399af2dbf3766648359443b6389f79f72bb1368b.
Names are resolved Python strings. Integer indices retain their sign; other
Python values enter at an explicit string-rendering/platform-index boundary.
The planner does not invent validation absent from the family source.
The collision theorem covers the complete platform pin universe enumerated by
the repaired source: every bank and every index in `range(len(pins))`. Raw
negative or rendered indices still have their exact generated names, but are
not silently identified with members of that enumerated universe.
-/
namespace Casper.Blocks.I2cInterface

inductive PinIndex where
  | integer (value : Int)
  | rendered (text : String)
  deriving DecidableEq

def indexText : PinIndex → String
  | .integer n => toString n
  | .rendered text => text

/-- The resolved Python dictionary entries `(bank, len(pins))`.  Enumeration
retains order and multiplicity; the injectivity result does not need to assume
that the input list has distinct bank keys. -/
def platformPinUniverse (banks : List (String × Nat)) : List (String × Nat) :=
  banks.flatMap (fun bank => (List.range bank.2).map (fun n => (bank.1, n)))

def legacyPinKey (pin : String × Nat) : String := pin.1 ++ toString pin.2

/-- `Counter(f'{bank}{index}' for ... for index in range(len(pins)))`. -/
def legacyPinCount (key : String) : List (String × Nat) → Nat
  | [] => 0
  | pin :: pins => (if legacyPinKey pin = key then 1 else 0) + legacyPinCount key pins

/-- Lowercase, two hexadecimal digits for each byte; this is Python
`bank.encode("utf-8").hex()` on the resolved Unicode string. -/
def hexadecimalBytes : List UInt8 → List Char
  | [] => []
  | byte :: rest =>
      (byte.toNat / 16).digitChar :: (byte.toNat % 16).digitChar :: hexadecimalBytes rest

def bankHexadecimal (bank : String) : String :=
  String.ofList (hexadecimalBytes bank.toByteArray.data.toList)

def externalPinStem (banks : List (String × Nat)) (bank : String)
    (index : PinIndex) : String :=
  if legacyPinCount (bank ++ indexText index) (platformPinUniverse banks) ≤ 1 then
    "i2c_" ++ bank ++ indexText index
  else
    "i2cpin_" ++ bankHexadecimal bank ++ "_" ++ indexText index

def externalPinName (banks : List (String × Nat)) (bank : String)
    (index : PinIndex) (role : String) : String :=
  externalPinStem banks bank index ++ "_" ++ role ++ "_io"

structure Config where
  fullName : String
  uniqueName : String
  sdaGroup : String
  sdaIndex : PinIndex
  sclGroup : String
  sclIndex : PinIndex
  platformBanks : List (String × Nat) := []
  deriving DecidableEq

def defaultConfig (fullName uniqueName : String) : Config :=
  ⟨fullName, uniqueName, "lib_path", .integer 0, "ip_name", .integer 0, []⟩

def sdaName (c : Config) : String :=
  externalPinName c.platformBanks c.sdaGroup c.sdaIndex "sda"

def sclName (c : Config) : String :=
  externalPinName c.platformBanks c.sclGroup c.sclIndex "scl"

def trimSpaces (text : String) : String :=
  String.ofList (((text.toList.dropWhile (fun c => c == ' ')).reverse.dropWhile
    (fun c => c == ' ')).reverse)

def terminateConstraint (text : String) : String :=
  if text.endsWith "\n" then text else text ++ "\n"

structure PinConstraint where
  port : String
  group : String
  portIndex : List Nat
  groupIndex : List PinIndex
  width : Nat
  isVector : Bool
  loc : List (Option String)
  iostd : List (Option String)
  driveStrength : List (Option Int)
  diffTerm : List (Option String)
  deriving DecidableEq

inductive Constraint where
  | pin (value : PinConstraint)
  | raw (text : String)
  deriving DecidableEq

def makePinConstraint (port group : String) (index : PinIndex) : Constraint :=
  .pin ⟨trimSpaces port, trimSpaces group, [0], [index], 1, true,
    [none], [none], [none], [none]⟩

def makeSlewConstraint (port : String) : Constraint :=
  .raw (terminateConstraint ("set_property SLEW SLOW [get_ports " ++ port ++ "]"))

def genConstraints (c : Config) : List Constraint :=
  [makePinConstraint (sclName c) c.sclGroup c.sclIndex,
   makePinConstraint (sdaName c) c.sdaGroup c.sdaIndex,
   makeSlewConstraint (sclName c), makeSlewConstraint (sdaName c)]

inductive Direction where
  | input | output | inout
  deriving DecidableEq

structure Connection where
  port : String
  signal : String
  direction : Direction
  width : Nat
  parentPort : Bool
  deriving DecidableEq

structure BusInterface where
  registerName : String
  mode : String
  bytes : Nat
  typeCode : Nat
  requestedOffset : Int
  interruptConnected : Bool
  deriving DecidableEq

structure Instance where
  entity : String
  name : String
  parameters : List (String × String)
  ports : List Connection
  deriving DecidableEq

def controllerConnections (c : Config) : List Connection :=
  [⟨"arst_i", "1'b0", .input, 1, false⟩,
   ⟨"scl_pad_i", c.fullName ++ "_scl_pad_i", .input, 1, false⟩,
   ⟨"scl_pad_o", c.fullName ++ "_scl_pad_o", .output, 1, false⟩,
   ⟨"scl_padoen_o", c.fullName ++ "_scl_padoen_o", .output, 1, false⟩,
   ⟨"sda_pad_i", c.fullName ++ "_sda_pad_i", .input, 1, false⟩,
   ⟨"sda_pad_o", c.fullName ++ "_sda_pad_o", .output, 1, false⟩,
   ⟨"sda_padoen_o", c.fullName ++ "_sda_padoen_o", .output, 1, false⟩]

def infrastructureConnections (c : Config) : List Connection :=
  [⟨"scl_pad_i", c.fullName ++ "_scl_pad_o", .input, 1, false⟩,
   ⟨"scl_pad_o", c.fullName ++ "_scl_pad_i", .output, 1, false⟩,
   ⟨"scl_padoen_i", c.fullName ++ "_scl_padoen_o", .input, 1, false⟩,
   ⟨"sda_pad_i", c.fullName ++ "_sda_pad_o", .input, 1, false⟩,
   ⟨"sda_pad_o", c.fullName ++ "_sda_pad_i", .output, 1, false⟩,
   ⟨"sda_padoen_i", c.fullName ++ "_sda_padoen_o", .input, 1, false⟩,
   ⟨"scl_io", sclName c, .inout, 1, true⟩,
   ⟨"sda_io", sdaName c, .inout, 1, true⟩]

structure Plan where
  instances : List Instance
  bus : BusInterface
  constraints : List Constraint
  sourcePattern : String
  requirementsAttribute : List String
  requiresAttribute : List String
  platformSupport : String
  simulinkInputs : List String
  simulinkOutputs : List String
  simulinkChildren : List String
  deriving DecidableEq

/-- Requested construction for one isolated family instance. Existing-top
instance reuse, conflict checks and global resource allocation are external
composition boundaries; this pure plan carries no mutable top context. -/
def generatePlan (c : Config) : Plan where
  instances := [⟨"i2c_master_top", c.fullName,
    [("ARST_LVL", "1'b1"), ("WB_PULSED", "1'b1")],
    controllerConnections c⟩,
    ⟨"i2c_infrastructure", c.fullName ++ "_infra", [], infrastructureConnections c⟩]
  bus := ⟨c.uniqueName, "rw", 64, 255, -1, false⟩
  constraints := genConstraints c
  sourcePattern := "i2c/*.v"
  requirementsAttribute := []
  requiresAttribute := ["wb_clk"]
  platformSupport := "all"
  simulinkInputs := []
  simulinkOutputs := []
  simulinkChildren := []

/-- Independent public structural requirements; no call to the generator. -/
def PlanContract (c : Config) (p : Plan) : Prop :=
  p.instances = [
    ⟨"i2c_master_top", c.fullName, [("ARST_LVL", "1'b1"), ("WB_PULSED", "1'b1")],
      [⟨"arst_i", "1'b0", .input, 1, false⟩,
       ⟨"scl_pad_i", c.fullName ++ "_scl_pad_i", .input, 1, false⟩,
       ⟨"scl_pad_o", c.fullName ++ "_scl_pad_o", .output, 1, false⟩,
       ⟨"scl_padoen_o", c.fullName ++ "_scl_padoen_o", .output, 1, false⟩,
       ⟨"sda_pad_i", c.fullName ++ "_sda_pad_i", .input, 1, false⟩,
       ⟨"sda_pad_o", c.fullName ++ "_sda_pad_o", .output, 1, false⟩,
       ⟨"sda_padoen_o", c.fullName ++ "_sda_padoen_o", .output, 1, false⟩]⟩,
    ⟨"i2c_infrastructure", c.fullName ++ "_infra", [],
      [⟨"scl_pad_i", c.fullName ++ "_scl_pad_o", .input, 1, false⟩,
       ⟨"scl_pad_o", c.fullName ++ "_scl_pad_i", .output, 1, false⟩,
       ⟨"scl_padoen_i", c.fullName ++ "_scl_padoen_o", .input, 1, false⟩,
       ⟨"sda_pad_i", c.fullName ++ "_sda_pad_o", .input, 1, false⟩,
       ⟨"sda_pad_o", c.fullName ++ "_sda_pad_i", .output, 1, false⟩,
       ⟨"sda_padoen_i", c.fullName ++ "_sda_padoen_o", .input, 1, false⟩,
       ⟨"scl_io", externalPinName c.platformBanks c.sclGroup c.sclIndex "scl", .inout, 1, true⟩,
       ⟨"sda_io", externalPinName c.platformBanks c.sdaGroup c.sdaIndex "sda", .inout, 1, true⟩]⟩] ∧
  p.bus = ⟨c.uniqueName, "rw", 64, 255, -1, false⟩ ∧
  p.sourcePattern = "i2c/*.v" ∧ p.requirementsAttribute = [] ∧
  p.requiresAttribute = ["wb_clk"] ∧ p.platformSupport = "all" ∧
  p.simulinkInputs = [] ∧ p.simulinkOutputs = [] ∧ p.simulinkChildren = [] ∧
  p.constraints = [
    .pin ⟨trimSpaces (externalPinName c.platformBanks c.sclGroup c.sclIndex "scl"),
      trimSpaces c.sclGroup, [0], [c.sclIndex], 1, true,
      [none], [none], [none], [none]⟩,
    .pin ⟨trimSpaces (externalPinName c.platformBanks c.sdaGroup c.sdaIndex "sda"),
      trimSpaces c.sdaGroup, [0], [c.sdaIndex], 1, true,
      [none], [none], [none], [none]⟩,
    .raw (terminateConstraint ("set_property SLEW SLOW [get_ports " ++
      externalPinName c.platformBanks c.sclGroup c.sclIndex "scl" ++ "]")),
    .raw (terminateConstraint ("set_property SLEW SLOW [get_ports " ++
      externalPinName c.platformBanks c.sdaGroup c.sdaIndex "sda" ++ "]"))]

theorem planner_contract (c : Config) : PlanContract c (generatePlan c) := by
  simp [PlanContract, generatePlan, controllerConnections, infrastructureConnections,
    genConstraints, makePinConstraint, makeSlewConstraint, sclName, sdaName,
    String.append_assoc]

def IndexPartition (index : PinIndex) : Prop :=
  (∃ n : Int, index = .integer n ∧ n < 0) ∨ index = .integer 0 ∨
  (∃ n : Int, index = .integer n ∧ 0 < n) ∨ ∃ text, index = .rendered text

theorem index_partition (index : PinIndex) : IndexPartition index := by
  cases index with
  | rendered text => exact Or.inr (Or.inr (Or.inr ⟨text, rfl⟩))
  | integer n =>
    by_cases hn : n < 0
    · exact Or.inl ⟨n, rfl, hn⟩
    · by_cases hz : n = 0
      · subst n; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨n, rfl, by omega⟩))

theorem configuration_partition (c : Config) :
    IndexPartition c.sdaIndex ∧ IndexPartition c.sclIndex ∧
    PlanContract c (generatePlan c) :=
  ⟨index_partition _, index_partition _, planner_contract c⟩

theorem all_configurations_have_empty_simulink_interface (c : Config) :
    (generatePlan c).simulinkInputs = [] ∧
    (generatePlan c).simulinkOutputs = [] ∧
    (generatePlan c).simulinkChildren = [] := by
  simp [generatePlan]

theorem plan_shape (c : Config) :
    (generatePlan c).instances.length = 2 ∧
    (generatePlan c).constraints.length = 4 ∧ (generatePlan c).bus.bytes = 64 := by
  simp [generatePlan, genConstraints]

theorem external_names_ignore_instance (c : Config) (full unique : String) :
    sclName { c with fullName := full, uniqueName := unique } = sclName c ∧
    sdaName { c with fullName := full, uniqueName := unique } = sdaName c := by
  simp [sclName, sdaName]

theorem default_mask_names (full unique : String) :
    sdaName (defaultConfig full unique) = "i2c_lib_path0_sda_io" ∧
    sclName (defaultConfig full unique) = "i2c_ip_name0_scl_io" := by
  simp only [sdaName, sclName, defaultConfig, externalPinName, externalPinStem,
    platformPinUniverse, List.flatMap_nil, legacyPinCount, indexText]
  decide

theorem negative_indices_preserved (full unique : String) :
    sclName ⟨full, unique, "p", .integer (-1), "p", .integer (-2), []⟩ =
      "i2c_p-2_scl_io" := by
  simp only [sclName, externalPinName, externalPinStem, platformPinUniverse,
    List.flatMap_nil, legacyPinCount, indexText]
  decide

theorem concatenated_name_collision_repaired :
    sclName ⟨"a", "a", "s", .integer 0, "p1", .integer 2, [("p1", 3), ("p", 13)]⟩ ≠
    sclName ⟨"b", "b", "s", .integer 0, "p", .integer 12, [("p1", 3), ("p", 13)]⟩ := by
  decide

theorem clock_requirement_registered (c : Config) :
    (generatePlan c).requirementsAttribute = [] ∧
    (generatePlan c).requiresAttribute = ["wb_clk"] := by simp [generatePlan]

/-- The DRC consumes `requires`, which the repaired initializer extends from
the empty list installed by `YellowBlock.__init__`. -/
def DrcRequirementsSatisfied (c : Config) (provided : List String) : Prop :=
  ∀ requirement ∈ (generatePlan c).requiresAttribute, requirement ∈ provided

theorem clock_requirement_contract (c : Config) (provided : List String) :
    DrcRequirementsSatisfied c provided ↔ "wb_clk" ∈ provided := by
  simp [DrcRequirementsSatisfied, generatePlan]

theorem generated_wishbone_is_pulsed (c : Config) :
    (generatePlan c).instances.map Instance.parameters =
      [[("ARST_LVL", "1'b1"), ("WB_PULSED", "1'b1")], []] := by rfl


private theorem digitChar_injective_below_sixteen {a b : Nat}
    (ha : a < 16) (hb : b < 16) (h : a.digitChar = b.digitChar) : a = b := by
  have inj : ∀ x y : Fin 16, x.val.digitChar = y.val.digitChar → x = y := by decide
  exact congrArg Fin.val (inj ⟨a, ha⟩ ⟨b, hb⟩ h)

private theorem hexadecimalBytes_injective {xs ys : List UInt8}
    (h : hexadecimalBytes xs = hexadecimalBytes ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [hexadecimalBytes]
  | cons x xs ih =>
      cases ys with
      | nil => simp [hexadecimalBytes] at h
      | cons y ys =>
          simp only [hexadecimalBytes, List.cons.injEq] at h
          have hx := x.toNat_lt
          have hy := y.toNat_lt
          have hdiv := digitChar_injective_below_sixteen (by omega) (by omega) h.1
          have hmod := digitChar_injective_below_sixteen (by omega) (by omega) h.2.1
          have hxy : x = y := UInt8.toNat_inj.mp (by omega)
          cases hxy
          cases ih h.2.2
          rfl

private theorem hexadecimalBytes_no_separator (bytes : List UInt8) :
    '_' ∉ hexadecimalBytes bytes := by
  induction bytes with
  | nil => simp [hexadecimalBytes]
  | cons byte bytes ih =>
      simp only [hexadecimalBytes, List.mem_cons, not_or]
      exact ⟨(Nat.digitChar_ne '_' (by decide)).symm,
        (Nat.digitChar_ne '_' (by decide)).symm, ih⟩

theorem bank_hexadecimal_injective {a b : String}
    (h : bankHexadecimal a = bankHexadecimal b) : a = b := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply hexadecimalBytes_injective
  simpa only [bankHexadecimal, String.toList_ofList] using congrArg String.toList h

private theorem separated_lists_injective {as bs cs ds : List Char}
    (ha : '_' ∉ as) (hb : '_' ∉ bs)
    (h : as ++ '_' :: cs = bs ++ '_' :: ds) : as = bs ∧ cs = ds := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => simpa using h
      | cons b bs =>
          have hhead : '_' = b := (List.cons.inj h).1
          exact False.elim (hb (List.mem_cons.mpr (Or.inl hhead)))
  | cons a as ih =>
      cases bs with
      | nil =>
          have hhead : a = '_' := (List.cons.inj h).1
          exact False.elim (ha (by simp [hhead]))
      | cons b bs =>
          have hh := List.cons.inj h
          have ht := ih (by simpa using (show '_' ∉ as from fun hm => ha (by simp [hm])))
            (by simpa using (show '_' ∉ bs from fun hm => hb (by simp [hm]))) hh.2
          exact ⟨by rw [hh.1, ht.1], ht.2⟩

private theorem natural_text_injective {a b : Nat}
    (h : toString a = toString b) : a = b := by
  have q := congrArg (fun s : String => Nat.ofDigitChars 10 s.toList 0) h
  simpa only [Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    Nat.ofDigitChars_ten_toDigits] using q

private theorem fallback_stem_injective {a b : String} {i j : Nat}
    (h : "i2cpin_" ++ bankHexadecimal a ++ "_" ++ toString i =
      "i2cpin_" ++ bankHexadecimal b ++ "_" ++ toString j) : a = b ∧ i = j := by
  have hs : bankHexadecimal a ++ "_" ++ toString i =
      bankHexadecimal b ++ "_" ++ toString j := by
    simpa only [String.append_assoc, String.append_right_inj] using h
  have hl : hexadecimalBytes a.toByteArray.data.toList ++ '_' :: (toString i).toList =
      hexadecimalBytes b.toByteArray.data.toList ++ '_' :: (toString j).toList := by
    simpa only [String.toList_append, bankHexadecimal, String.toList_ofList,
      show "_".toList = ['_'] from rfl,
      List.append_assoc, List.cons_append, List.nil_append] using congrArg String.toList hs
  have split := separated_lists_injective (hexadecimalBytes_no_separator _)
    (hexadecimalBytes_no_separator _) hl
  refine ⟨bank_hexadecimal_injective ?_, natural_text_injective ?_⟩
  · exact congrArg String.ofList split.1
  · exact String.toList_injective split.2

private theorem legacy_fallback_prefixes_disjoint (a b : String) :
    "i2c_" ++ a ≠ "i2cpin_" ++ b := by
  intro h
  have q := congrArg (fun s : String => s.toList.take 4) h
  simp [String.toList_append] at q

private theorem legacy_count_positive {pins : List (String × Nat)}
    {pin : String × Nat} {key : String} (hm : pin ∈ pins) (hk : legacyPinKey pin = key) :
    0 < legacyPinCount key pins := by
  induction pins with
  | nil => simp at hm
  | cons p pins ih =>
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · simp only [legacyPinCount, hk, ↓reduceIte]
        omega
      · have hp := ih hm
        simp only [legacyPinCount]
        split <;> omega

private theorem legacy_key_unique_when_count_le_one {pins : List (String × Nat)}
    {a b : String × Nat} (ha : a ∈ pins) (hb : b ∈ pins)
    (hkey : legacyPinKey a = legacyPinKey b)
    (hc : legacyPinCount (legacyPinKey a) pins ≤ 1) : a = b := by
  induction pins with
  | nil => simp at ha
  | cons p pins ih =>
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · rfl
        · have hp := legacy_count_positive hb hkey.symm
          simp only [legacyPinCount, ↓reduceIte] at hc
          omega
      · rcases hb with rfl | hb
        · have hp := legacy_count_positive ha (Eq.refl _)
          simp only [legacyPinCount, hkey.symm, ↓reduceIte] at hc
          omega
        · apply ih ha hb
          simp only [legacyPinCount] at hc
          split at hc <;> omega

/-- Positive CASPER-451 contract for every valid pin enumerated by the Python
platform Counter. The comparison is within a single platform and signal role. -/
theorem external_pin_name_injective (banks : List (String × Nat)) (role : String)
    (a b : String) (i j : Nat)
    (ha : (a, i) ∈ platformPinUniverse banks)
    (hb : (b, j) ∈ platformPinUniverse banks)
    (heq : externalPinName banks a (.integer i) role =
      externalPinName banks b (.integer j) role) : a = b ∧ i = j := by
  have hs : externalPinStem banks a (.integer i) = externalPinStem banks b (.integer j) := by
    simpa only [externalPinName, String.append_assoc, String.append_left_inj] using heq
  change (if legacyPinCount (legacyPinKey (a, i)) (platformPinUniverse banks) ≤ 1 then
      "i2c_" ++ a ++ toString i else "i2cpin_" ++ bankHexadecimal a ++ "_" ++ toString i) =
    (if legacyPinCount (legacyPinKey (b, j)) (platformPinUniverse banks) ≤ 1 then
      "i2c_" ++ b ++ toString j else "i2cpin_" ++ bankHexadecimal b ++ "_" ++ toString j) at hs
  split at hs <;> split at hs
  · rename_i hc hd
    have hkey : legacyPinKey (a, i) = legacyPinKey (b, j) := by
      simpa only [legacyPinKey, String.append_assoc, String.append_right_inj] using hs
    exact Prod.mk.inj (legacy_key_unique_when_count_le_one ha hb hkey hc)
  · exact False.elim (legacy_fallback_prefixes_disjoint _ _ (by
      simpa only [String.append_assoc] using hs))
  · exact False.elim (legacy_fallback_prefixes_disjoint _ _ (by
      simpa only [String.append_assoc] using hs.symm))
  · exact fallback_stem_injective hs

theorem external_pin_roles_distinct (banks₁ banks₂ : List (String × Nat))
    (bank₁ bank₂ : String) (index₁ index₂ : PinIndex) :
    externalPinName banks₁ bank₁ index₁ "sda" ≠
      externalPinName banks₂ bank₂ index₂ "scl" := by
  intro h
  have q := congrArg (fun s : String => s.toList.reverse.take 7) h
  simp [externalPinName, String.toList_append, List.reverse_append] at q

theorem unique_legacy_names_preserved (banks : List (String × Nat))
    (bank : String) (index : PinIndex) (role : String)
    (hc : legacyPinCount (bank ++ indexText index) (platformPinUniverse banks) ≤ 1) :
    externalPinName banks bank index role =
      "i2c_" ++ bank ++ indexText index ++ "_" ++ role ++ "_io" := by
  simp [externalPinName, externalPinStem, hc]

theorem ambiguous_names_use_encoded_bank (banks : List (String × Nat))
    (bank : String) (index : PinIndex) (role : String)
    (hc : 1 < legacyPinCount (bank ++ indexText index) (platformPinUniverse banks)) :
    externalPinName banks bank index role =
      "i2cpin_" ++ bankHexadecimal bank ++ "_" ++ indexText index ++ "_" ++ role ++ "_io" := by
  simp [externalPinName, externalPinStem, Nat.not_le_of_gt hc]

/-- Both selected pins are canonical entries in the source Counter's complete
platform enumeration. This is a specification domain, not an invented check
performed by the Python initializer. -/
def EnumeratedPinConfiguration (c : Config) : Prop :=
  (∃ i : Nat, c.sdaIndex = .integer i ∧ (c.sdaGroup, i) ∈ platformPinUniverse c.platformBanks) ∧
  (∃ i : Nat, c.sclIndex = .integer i ∧ (c.sclGroup, i) ∈ platformPinUniverse c.platformBanks)

/-- Complete external-name identity across arbitrary two configurations on
the same platform: equal names identify the same bank and canonical index,
and SDA/SCL remain distinct for every raw configuration. -/
theorem generated_external_names_collision_free (c d : Config)
    (hplatform : c.platformBanks = d.platformBanks)
    (hc : EnumeratedPinConfiguration c) (hd : EnumeratedPinConfiguration d) :
    (sdaName c = sdaName d ↔ c.sdaGroup = d.sdaGroup ∧ c.sdaIndex = d.sdaIndex) ∧
    (sclName c = sclName d ↔ c.sclGroup = d.sclGroup ∧ c.sclIndex = d.sclIndex) ∧
    sdaName c ≠ sclName d := by
  rcases hc with ⟨⟨ci, hci, hcim⟩, ⟨cj, hcj, hcjm⟩⟩
  rcases hd with ⟨⟨di, hdi, hdim⟩, ⟨dj, hdj, hdjm⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, external_pin_roles_distinct _ _ _ _ _ _⟩
  · intro h
    have hdmem : (d.sdaGroup, di) ∈ platformPinUniverse c.platformBanks := by
      rw [hplatform]
      exact hdim
    have heq : externalPinName c.platformBanks c.sdaGroup (.integer ci) "sda" =
        externalPinName c.platformBanks d.sdaGroup (.integer di) "sda" := by
      simpa only [sdaName, hci, hdi, hplatform] using h
    obtain ⟨hg, hi⟩ := external_pin_name_injective _ _ _ _ _ _ hcim hdmem heq
    exact ⟨hg, by rw [hci, hdi, hi]⟩
  · rintro ⟨hg, hi⟩
    simp only [sdaName, hplatform, hg, hi]
  · intro h
    have hdmem : (d.sclGroup, dj) ∈ platformPinUniverse c.platformBanks := by
      rw [hplatform]
      exact hdjm
    have heq : externalPinName c.platformBanks c.sclGroup (.integer cj) "scl" =
        externalPinName c.platformBanks d.sclGroup (.integer dj) "scl" := by
      simpa only [sclName, hcj, hdj, hplatform] using h
    obtain ⟨hg, hi⟩ := external_pin_name_injective _ _ _ _ _ _ hcjm hdmem heq
    exact ⟨hg, by rw [hcj, hdj, hi]⟩
  · rintro ⟨hg, hi⟩
    simp only [sclName, hplatform, hg, hi]

/-- The repaired initializer does not validate raw indices. Its uniqueness
guarantee must not be extended to negative indices outside `range(len(pins))`.
These raw bank spellings also cross the external HDL-identifier boundary. -/
theorem raw_negative_index_alias :
    sclName ⟨"a", "a", "p", .integer 0, "p", .integer (-1), [("p", 1), ("p-", 2)]⟩ =
    sclName ⟨"b", "b", "p", .integer 0, "p-", .integer 1, [("p", 1), ("p-", 2)]⟩ := by
  decide


end Casper.Blocks.I2cInterface
