import CasperLean.Blocks.Cmult4bitBrArithmetic

/- Exact SID140 source graph, resolved configuration, and combinational routing.
   XML extraction is checked separately; no proprietary vendor parser is assumed. -/
namespace Casper.Cmult4bitBr

structure Parameters where
  multLatency : Int
  addLatency : Int
  deriving DecidableEq

structure Config where
  multLatency : Nat
  addLatency : Nat
  deriving DecidableEq

inductive ConfigError where
  | negativeRomLatency
  | negativeAdderLatency
  deriving DecidableEq

/-- This is the Lean adapter's policy, not a CASPER source validation order. -/
def resolve (p : Parameters) : Except ConfigError Config :=
  if p.multLatency < 0 then .error .negativeRomLatency
  else if p.addLatency < 0 then .error .negativeAdderLatency
  else .ok ⟨p.multLatency.toNat, p.addLatency.toNat⟩

def defaultParameters : Parameters := ⟨1, 0⟩

def defaultConfig : Config := ⟨1, 0⟩

def latency (c : Config) : Nat := c.multLatency + c.addLatency

theorem configuration_coverage (p : Parameters) :
    (p.multLatency < 0 ∧ resolve p = .error .negativeRomLatency) ∨
    (0 ≤ p.multLatency ∧ p.addLatency < 0 ∧
      resolve p = .error .negativeAdderLatency) ∨
    (0 ≤ p.multLatency ∧ 0 ≤ p.addLatency ∧
      resolve p = .ok ⟨p.multLatency.toNat, p.addLatency.toNat⟩) := by
  by_cases hm : p.multLatency < 0
  · exact Or.inl ⟨hm, by simp [resolve, hm]⟩
  · by_cases ha : p.addLatency < 0
    · exact Or.inr (Or.inl ⟨by omega, ha, by simp [resolve, hm, ha]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [resolve, hm, ha]⟩)

theorem every_latency_pair (m a : Nat) :
    resolve ⟨(m : Int), (a : Int)⟩ = .ok ⟨m, a⟩ := by
  have hm : ¬ (m : Int) < 0 := by omega
  have ha : ¬ (a : Int) < 0 := by omega
  simp [resolve, hm, ha]

theorem latency_partition (c : Config) :
    (c.multLatency = 0 ∧ c.addLatency = 0) ∨
    (c.multLatency = 0 ∧ 0 < c.addLatency) ∨
    (0 < c.multLatency ∧ c.addLatency = 0) ∨
    (0 < c.multLatency ∧ 0 < c.addLatency) := by omega

theorem defaults : resolve defaultParameters = .ok defaultConfig := rfl

inductive Lane where
  | ac | bd | bc | ad
  deriving DecidableEq

inductive Component where
  | real | imag
  deriving DecidableEq

abbrev Endpoint := Nat × Nat
abbrev Wire := Endpoint × Endpoint

def nodeInventory : List (Nat × String) :=
  [(149, "a"),
    (150, "b"),
    (151, "c"),
    (152, "d"),
    (153, "Concat"),
    (154, "Concat1"),
    (155, "Concat2"),
    (156, "Concat3"),
    (157, "ROM"),
    (158, "ROM1"),
    (159, "ROM2"),
    (160, "ROM3"),
    (161, "Reinterpret1"),
    (162, "Reinterpret2"),
    (163, "Reinterpret3"),
    (164, "Reinterpret4"),
    (165, "Reinterpret5"),
    (166, "Reinterpret6"),
    (167, "Reinterpret7"),
    (168, "Reinterpret8"),
    (169, "Resource Estimator"),
    (170, "imag_sum"),
    (171, "real_sum"),
    (172, "real"),
    (173, "imag")]

def wires : List Wire :=
  [((157, 1), (171, 1)),
    ((158, 1), (171, 2)),
    ((159, 1), (170, 1)),
    ((160, 1), (170, 2)),
    ((149, 1), (163, 1)),
    ((149, 1), (167, 1)),
    ((151, 1), (161, 1)),
    ((151, 1), (166, 1)),
    ((150, 1), (162, 1)),
    ((150, 1), (165, 1)),
    ((152, 1), (164, 1)),
    ((152, 1), (168, 1)),
    ((171, 1), (172, 1)),
    ((170, 1), (173, 1)),
    ((153, 1), (157, 1)),
    ((154, 1), (158, 1)),
    ((155, 1), (159, 1)),
    ((156, 1), (160, 1)),
    ((163, 1), (153, 1)),
    ((161, 1), (153, 2)),
    ((162, 1), (154, 1)),
    ((164, 1), (154, 2)),
    ((165, 1), (155, 1)),
    ((166, 1), (155, 2)),
    ((167, 1), (156, 1)),
    ((168, 1), (156, 2))]

def sourceParameters : List (Nat × List (String × String)) :=
  [(153, [("num_inputs", "2"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.1.01")]),
    (154, [("num_inputs", "2"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.1.01")]),
    (155, [("num_inputs", "2"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.1.01")]),
    (156, [("num_inputs", "2"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "concat"), ("block_version", "9.1.01")]),
    (157, [("depth", "256"), ("initVector", "transpose(transpose([0:7 -8:-1]) * [0:7 -8:-1]) / 64"), ("distributed_mem", "Block RAM"), ("rst", "off"), ("init_reg", "0"), ("en", "off"), ("latency", "mult_latency"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "6"), ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"), ("optimize", "Area"), ("use_rpm", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0 0 1 0 0 0 0]"), ("simulation_type", "fast_sim"), ("has_advanced_control", "0"), ("block_type", "sprom"), ("block_version", "9.1.01")]),
    (158, [("depth", "256"), ("initVector", "transpose([0:7 -8:-1]) * [0:7 -8:-1] / 64"), ("distributed_mem", "Block RAM"), ("rst", "off"), ("init_reg", "0"), ("en", "off"), ("latency", "mult_latency"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "6"), ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"), ("optimize", "Area"), ("use_rpm", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0 0 1 0 0 0 0]"), ("simulation_type", "fast_sim"), ("has_advanced_control", "0"), ("block_type", "sprom"), ("block_version", "9.1.01")]),
    (159, [("depth", "256"), ("initVector", "transpose([0:7 -8:-1]) * [0:7 -8:-1] / 64"), ("distributed_mem", "Block RAM"), ("rst", "off"), ("init_reg", "0"), ("en", "off"), ("latency", "mult_latency"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "6"), ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"), ("optimize", "Area"), ("use_rpm", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0 0 1 0 0 0 0]"), ("simulation_type", "fast_sim"), ("has_advanced_control", "0"), ("block_type", "sprom"), ("block_version", "9.1.01")]),
    (160, [("depth", "256"), ("initVector", "transpose([0:7 -8:-1]) * [0:7 -8:-1] / 64"), ("distributed_mem", "Block RAM"), ("rst", "off"), ("init_reg", "0"), ("en", "off"), ("latency", "mult_latency"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "6"), ("preci_type", "Single"), ("exp_width", "8"), ("frac_width", "24"), ("optimize", "Area"), ("use_rpm", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0 0 1 0 0 0 0]"), ("simulation_type", "fast_sim"), ("has_advanced_control", "0"), ("block_type", "sprom"), ("block_version", "9.1.01")]),
    (161, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (162, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (163, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (164, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (165, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (166, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (167, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (168, [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"), ("bin_pt", "0"), ("has_advanced_control", "0"), ("block_type", "reinterpret"), ("block_version", "9.1.01")]),
    (169, [("Slices", "10"), ("FFs", "18"), ("BRAMs", "4"), ("LUTs", "16"), ("IOBs", "0"), ("EBMs", "0"), ("TBUFs", "0"), ("xl_use_estimator_area", "off"), ("est_options", "Estimate"), ("xl_estimator_area", "[10 18 4 16 0 0 0]"), ("mrp_directory", "B:\\projects\\eor_eight_station"), ("simulink_period", "1"), ("has_advanced_control", "0"), ("block_type", "resource_estimator"), ("block_version", "9.1.01")]),
    (170, [("mode", "Addition"), ("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"), ("latency", "add_latency"), ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"), ("use_behavioral_HDL", "on"), ("hw_selection", "Fabric"), ("pipelined", "off"), ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[5 9 0 8 0 0 0]"), ("has_advanced_control", "0"), ("block_type", "addsub"), ("block_version", "9.1.01")]),
    (171, [("mode", "Subtraction"), ("use_carryin", "off"), ("use_carryout", "off"), ("en", "off"), ("latency", "add_latency"), ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"), ("use_behavioral_HDL", "on"), ("hw_selection", "Fabric"), ("pipelined", "off"), ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[5 9 0 8 0 0 0]"), ("has_advanced_control", "0"), ("block_type", "addsub"), ("block_version", "9.1.01")])]

def driver (destination : Endpoint) : Endpoint :=
  ((wires.find? fun w => w.2 == destination).map Prod.fst).getD (0, 0)

def sourceParameter (sid : Nat) (key : String) : String :=
  let attrs := ((sourceParameters.find? fun n => n.1 == sid).map Prod.snd).getD []
  ((attrs.find? fun item => item.1 == key).map Prod.snd).getD ""

def romSid : Lane → Nat
  | .ac => 157 | .bd => 158 | .bc => 159 | .ad => 160

def laneOfSid (sid : Nat) : Lane :=
  if sid = 157 then .ac else if sid = 158 then .bd
  else if sid = 159 then .bc else .ad

def sumSid : Component → Nat
  | .real => 171 | .imag => 170

def outputSid : Component → Nat
  | .real => 172 | .imag => 173

def componentOfSid (sid : Nat) : Component := if sid = 171 then .real else .imag

def sumInput (o : Component) (port : Nat) : Lane :=
  laneOfSid (driver (sumSid o, port)).1

def publicDriver (o : Component) : Component :=
  componentOfSid (driver (outputSid o, 1)).1

def inputAt (sid : Nat) (x : Sample) : Nibble :=
  if sid = 149 then x.a else if sid = 150 then x.b
  else if sid = 151 then x.c else x.d

/-- Each represented reinterpret discards arithmetic metadata, preserving four bits. -/
def reinterpretAt (sid : Nat) (x : Sample) : Nibble := inputAt (driver (sid, 1)).1 x

def concatAt (sid : Nat) (x : Sample) : Fin 256 :=
  packedAddress (reinterpretAt (driver (sid, 1)).1 x)
    (reinterpretAt (driver (sid, 2)).1 x)

def romValue (lane : Lane) (x : Sample) : Int :=
  romRead (concatAt (driver (romSid lane, 1)).1 x)

def applySum (o : Component) (left right : Int) : Int :=
  if sourceParameter (sumSid o) "mode" == "Subtraction" then left - right
  else left + right

def routedValue (x : Sample) : ComplexWord :=
  ⟨applySum (publicDriver .real)
      (romValue (sumInput (publicDriver .real) 1) x)
      (romValue (sumInput (publicDriver .real) 2) x),
   applySum (publicDriver .imag)
      (romValue (sumInput (publicDriver .imag) 1) x)
      (romValue (sumInput (publicDriver .imag) 2) x)⟩

theorem graph_shape : nodeInventory.length = 25 ∧ wires.length = 26 := by decide

theorem graph_sids : nodeInventory.map Prod.fst = List.range' 149 25 := by decide

theorem graph_unique_drivers : (wires.map Prod.snd).Nodup := by decide

/-- All SIDs in order, including both public ports and the portless estimator.
    Only the 19 vendor primitives have instance parameters. -/
theorem graph_nodes :
    nodeInventory = (List.range' 149 25).zip
      ["a", "b", "c", "d", "Concat", "Concat1", "Concat2", "Concat3",
       "ROM", "ROM1", "ROM2", "ROM3", "Reinterpret1", "Reinterpret2",
       "Reinterpret3", "Reinterpret4", "Reinterpret5", "Reinterpret6",
       "Reinterpret7", "Reinterpret8", "Resource Estimator", "imag_sum",
       "real_sum", "real", "imag"] ∧
    sourceParameters.map Prod.fst = List.range' 153 19 ∧
    (List.range' 153 19).map (fun sid => sourceParameter sid "block_type") =
      List.replicate 4 "concat" ++ List.replicate 4 "sprom" ++
      List.replicate 8 "reinterpret" ++ ["resource_estimator", "addsub", "addsub"] := by
  decide

/-- Independent wiring specification in signal order. Each row gives a destination
    and the driving SIDs in input port order. Every source uses output port one. -/
def requiredInputs : List (Nat × List Nat) :=
  [(161, [151]), (162, [150]), (163, [149]), (164, [152]),
   (165, [150]), (166, [151]), (167, [149]), (168, [152]),
   (153, [163, 161]), (154, [162, 164]), (155, [165, 166]), (156, [167, 168]),
   (157, [153]), (158, [154]), (159, [155]), (160, [156]),
   (171, [157, 158]), (170, [159, 160]), (172, [171]), (173, [170])]

def requiredWires : List Wire :=
  requiredInputs.flatMap fun row =>
    (row.2.zipIdx 1).map fun input => ((input.1, 1), (row.1, input.2))

/-- Both directions, including multiplicities, independently of XML line order. -/
theorem graph_wiring : wires.Perm requiredWires := by decide

/-- Every lookup used in the datapath has the specified driver and port. -/
theorem graph_drivers : ∀ w ∈ requiredWires, driver w.2 = w.1 := by decide

theorem concat_addresses (x : Sample) :
    concatAt 153 x = packedAddress x.a x.c ∧
    concatAt 154 x = packedAddress x.b x.d ∧
    concatAt 155 x = packedAddress x.b x.c ∧
    concatAt 156 x = packedAddress x.a x.d :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem source_lane_parameters (lane : Lane) :
    sourceParameter (driver (romSid lane, 1)).1 "num_inputs" = "2" ∧
    sourceParameter (romSid lane) "initVector" =
      (if lane = .ac then "transpose(transpose([0:7 -8:-1]) * [0:7 -8:-1]) / 64"
       else "transpose([0:7 -8:-1]) * [0:7 -8:-1] / 64") := by
  cases lane <;> decide

theorem source_sum_modes :
    sourceParameter (sumSid .real) "mode" = "Subtraction" ∧
    sourceParameter (sumSid .imag) "mode" = "Addition" := by decide

theorem public_ports :
    driver (172, 1) = (171, 1) ∧ driver (173, 1) = (170, 1) ∧
    publicDriver .real = .real ∧ publicDriver .imag = .imag := by decide

theorem product_routing (x : Sample) :
    romValue .ac x = romProduct x.a x.c ∧
    romValue .bd x = romProduct x.b x.d ∧
    romValue .bc x = romProduct x.b x.c ∧
    romValue .ad x = romProduct x.a x.d := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem sum_routing :
    sumInput .real 1 = .ac ∧ sumInput .real 2 = .bd ∧
    sumInput .imag 1 = .bc ∧ sumInput .imag 2 = .ad := by decide

theorem source_rom_parameters (lane : Lane) :
    sourceParameter (romSid lane) "depth" = "256" ∧
    sourceParameter (romSid lane) "arith_type" = "Signed  (2's comp)" ∧
    sourceParameter (romSid lane) "distributed_mem" = "Block RAM" ∧
    sourceParameter (romSid lane) "n_bits" = "8" ∧
    sourceParameter (romSid lane) "bin_pt" = "6" ∧
    sourceParameter (romSid lane) "latency" = "mult_latency" ∧
    sourceParameter (romSid lane) "init_reg" = "0" ∧
    sourceParameter (romSid lane) "en" = "off" ∧
    sourceParameter (romSid lane) "rst" = "off" := by cases lane <;> decide

theorem source_add_parameters (o : Component) :
    sourceParameter (sumSid o) "precision" = "Full" ∧
    sourceParameter (sumSid o) "latency" = "add_latency" ∧
    sourceParameter (sumSid o) "arith_type" = "Unsigned" ∧
    sourceParameter (sumSid o) "n_bits" = "8" ∧
    sourceParameter (sumSid o) "bin_pt" = "2" ∧
    sourceParameter (sumSid o) "en" = "off" ∧
    sourceParameter (sumSid o) "use_carryin" = "off" ∧
    sourceParameter (sumSid o) "use_carryout" = "off" ∧
    sourceParameter (sumSid o) "hw_selection" = "Fabric" ∧
    sourceParameter (sumSid o) "pipelined" = "off" := by cases o <;> decide

theorem source_reinterpret_parameters (sid : Nat) (h : 161 ≤ sid ∧ sid ≤ 168) :
    sourceParameter sid "force_arith_type" = "on" ∧
    sourceParameter sid "arith_type" = "Unsigned" ∧
    sourceParameter sid "force_bin_pt" = "on" ∧
    sourceParameter sid "bin_pt" = "0" := by
  have hs : sid = 161 ∨ sid = 162 ∨ sid = 163 ∨ sid = 164 ∨
      sid = 165 ∨ sid = 166 ∨ sid = 167 ∨ sid = 168 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem applySum_real (a b : Int) : applySum .real a b = a - b := rfl
theorem applySum_imag (a b : Int) : applySum .imag a b = a + b := rfl

theorem routedValue_eq_circuit (x : Sample) : routedValue x = circuitValue x := rfl

theorem routedValue_eq_spec (x : Sample) : routedValue x = specValue x := by
  rw [routedValue_eq_circuit, circuitValue_eq_spec]

structure InputWord where
  bits : Nibble
  signed : Bool
  binaryPoint : Int

structure InputWords where
  a : InputWord
  b : InputWord
  c : InputWord
  d : InputWord

def eraseMetadata (x : InputWords) : Sample := ⟨x.a.bits, x.b.bits, x.c.bits, x.d.bits⟩

theorem metadata_irrelevant (x y : InputWords)
    (h : eraseMetadata x = eraseMetadata y) :
    routedValue (eraseMetadata x) = routedValue (eraseMetadata y) := by rw [h]

end Casper.Cmult4bitBr
