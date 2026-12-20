import CasperLean.Blocks.Ddr4Hardware
import CasperLean.Blocks.Ddr4Source

/-!
Resolved connection requests of the pinned Python DDR4 yellow block and fixed
wrapper/IP parameters. Generic signed-width descriptors remain available for
comparison, but only the guarded generator emits an artifact. Successful source
initialization fixes the user, MIG and byte-lane widths to 512, 64 and 8. These
plans are source structure, not HDL elaboration or vendor-IP correctness.
-/
namespace Casper.Blocks.Ddr4.Interface

inductive Direction where
  | input | output | inout
  deriving DecidableEq

/-- `none` records an omitted Python keyword; it is not a proved vendor default. -/
structure PortRequest where
  modulePort : String
  signal : String
  width : Option Int
  parentPort : Bool
  direction : Option Direction
  deriving DecidableEq

def localPort (name signal : String) (width : Option Int) : PortRequest :=
  ⟨name, signal, width, false, none⟩

def physicalPort (stem name suffix : String) (width : Option Int)
    (direction : Direction) : PortRequest :=
  ⟨name, stem ++ suffix, width, true, some direction⟩

def userPorts (stem : String) (w m : Int) (sourcePath : String := stem)
    (bindings : Gateway.Bindings := Gateway.noBindings) : List PortRequest :=
  [localPort "user_clk" "user_clk" none,
   localPort "sys_rst" "sys_rst" none,
   localPort "user_addr" (Gateway.signal sourcePath bindings (.input .addr)) (some 30),
   localPort "user_valid" (Gateway.signal sourcePath bindings (.input .vld)) none,
   localPort "user_cmd" (Gateway.signal sourcePath bindings (.input .cmd)) (some 3),
   localPort "user_cmd_ready" (Gateway.signal sourcePath bindings (.output .userCmdReady)) none,
   localPort "user_wr_data" (Gateway.signal sourcePath bindings (.input .din)) (some w),
   localPort "user_wr_mask" (Gateway.signal sourcePath bindings (.input .dinMask)) (some m),
   localPort "user_rd_tdata" (Gateway.signal sourcePath bindings (.output .dout)) (some w),
   localPort "user_rd_tvalid" (Gateway.signal sourcePath bindings (.output .outVld)) none,
   localPort "user_rd_tready" (Gateway.signal sourcePath bindings (.input .userRdReady)) none,
   localPort "ddr_fifo_ready" (Gateway.signal sourcePath bindings (.output .ddrFifoReady)) none]

def physicalPorts (stem : String) (m : Int) : List PortRequest :=
  [physicalPort stem "ddr4_c0_sys_clk_n" "_c0_sys_clk_n" none .input,
   physicalPort stem "ddr4_c0_sys_clk_p" "_c0_sys_clk_p" none .input,
   physicalPort stem "ddr4_dm_dbi_n" "_ddr4_dm_dbi_n" (some (m / 8)) .inout,
   physicalPort stem "ddr4_dq" "_ddr4_dq" (some m) .inout,
   physicalPort stem "ddr4_dqs_c" "_ddr4_dqs_c" (some (m / 8)) .inout,
   physicalPort stem "ddr4_dqs_t" "_ddr4_dqs_t" (some (m / 8)) .inout,
   physicalPort stem "ddr4_act_n" "_ddr4_act_n" none .output,
   physicalPort stem "ddr4_adr" "_ddr4_adr" (some 17) .output,
   physicalPort stem "ddr4_ba" "_ddr4_ba" (some 2) .output,
   physicalPort stem "ddr4_bg" "_ddr4_bg" none .output,
   physicalPort stem "ddr4_ck_c" "_ddr4_ck_c" none .output,
   physicalPort stem "ddr4_ck_t" "_ddr4_ck_t" none .output,
   physicalPort stem "ddr4_cke" "_ddr4_cke" none .output,
   physicalPort stem "ddr4_cs_n" "_ddr4_cs_n" none .output,
   physicalPort stem "ddr4_odt" "_ddr4_odt" none .output,
   physicalPort stem "ddr4_reset_n" "_ddr4_reset_n" none .output]

def allPorts (stem : String) (w m : Int) (sourcePath : String := stem)
    (bindings : Gateway.Bindings := Gateway.noBindings) : List PortRequest :=
  userPorts stem w m sourcePath bindings ++ physicalPorts stem m

/-- Resolved `range(n)` for all Python integer values, including n ≤ 0. -/
def indexRange (n : Int) : List Int := (List.range n.toNat).map Int.ofNat

structure PinConstraint where
  signal : String
  group : String
  portIndices : Option (List Int)
  groupIndices : List Int
  deriving DecidableEq

def scalarConstraint (stem signalSuffix groupSuffix : String) : PinConstraint :=
  ⟨stem ++ signalSuffix, "ddr4_0" ++ groupSuffix, none, [0]⟩

def rangedConstraint (stem signalSuffix groupSuffix : String) (n : Int) : PinConstraint :=
  ⟨stem ++ signalSuffix, "ddr4_0" ++ groupSuffix,
   some (indexRange n), indexRange n⟩

def pinConstraints (stem : String) (m : Int) : List PinConstraint :=
  [scalarConstraint stem "_c0_sys_clk_n" "_sys_clk_n",
   scalarConstraint stem "_c0_sys_clk_p" "_sys_clk_p",
   rangedConstraint stem "_ddr4_dm_dbi_n" "_dm_dbi_n" (m / 8),
   rangedConstraint stem "_ddr4_dq" "_dq" m,
   rangedConstraint stem "_ddr4_dqs_c" "_dqs_c" (m / 8),
   rangedConstraint stem "_ddr4_dqs_t" "_dqs_t" (m / 8),
   scalarConstraint stem "_ddr4_act_n" "_act_n",
   rangedConstraint stem "_ddr4_adr" "_adr" 17,
   rangedConstraint stem "_ddr4_ba" "_ba" 2,
   scalarConstraint stem "_ddr4_bg" "_bg",
   scalarConstraint stem "_ddr4_ck_c" "_ck_c",
   scalarConstraint stem "_ddr4_ck_t" "_ck_t",
   scalarConstraint stem "_ddr4_cke" "_cke",
   scalarConstraint stem "_ddr4_cs_n" "_cs_n",
   scalarConstraint stem "_ddr4_odt" "_odt",
   scalarConstraint stem "_ddr4_reset_n" "_reset_n"]

structure ClockGroup where
  first : String
  second : String
  relation : String
  deriving DecidableEq

def clockGroups : List ClockGroup :=
  [⟨"pl_clk_mmcm", "-of_objects [get_nets ddr4_ui_clk]", "asynchronous"⟩]

def wrapperDefaults : List (String × Nat) :=
  [("DDR_ADDR_WID", 32), ("DDR_DATA_WID", 512), ("TX_FIFO_DEPTH", 256),
   ("RX_FIFO_DEPTH", 256), ("DM_DBI_WID", 8), ("DQ_WID", 64),
   ("DQS_WID", 8), ("DDR_ADR_WID", 17), ("BA_WID", 2)]

/-- The Python `modify_top` body contains no parameter-override request. -/
def parameterOverrides : List (String × Int) := []

def sourceFiles : List String := ["ddr4/ddr4_isov.sv"]

structure IpRequest where
  name : String
  vendor : String
  libraryName : String
  version : String
  moduleName : String
  properties : List (String × String)
  deriving DecidableEq

def migIp : IpRequest :=
  ⟨"ddr4", "xilinx.com", "ip", "2.2", "ddr4_core",
   [("CONFIG.C0.DDR4_CasLatency", "17"),
    ("CONFIG.C0.DDR4_DataWidth", "64"),
    ("CONFIG.C0.DDR4_InputClockPeriod", "4998"),
    ("CONFIG.C0.DDR4_MemoryPart", "MT40A1G16RC-062E"),
    ("CONFIG.C0.DDR4_TimePeriod", "833") ]⟩

def vendorInstances : List (String × String) :=
  [("cmd_fifo_axis", "xpm_fifo_axis"), ("rx_fifo_axis", "xpm_fifo_axis"),
   ("ddr4_inst", "ddr4_core"), ("cdc_inst", "xpm_cdc_single")]

def cdcParameters : List (String × Nat) :=
  [("DEST_SYNC_FF", 3), ("INIT_SYNC_FF", 1), ("SIM_ASSERT_CHK", 1), ("SRC_INPUT_REG", 0)]

/-- Every explicit XPM FIFO parameter, in the source's declaration order. -/
def fifoParameters (depth destinationWidth idWidth : String)
    (progFullThresh : String := "10") (advFeatures : String := "1000") : List (String × String) :=
  [("CASCADE_HEIGHT", "0"), ("CDC_SYNC_STAGES", "2"),
   ("CLOCKING_MODE", "independent_clock"), ("ECC_MODE", "no_ecc"),
   ("EN_SIM_ASSERT_ERR", "warning"), ("FIFO_DEPTH", depth),
   ("FIFO_MEMORY_TYPE", "auto"), ("PACKET_FIFO", "false"),
   ("PROG_EMPTY_THRESH", "10"), ("PROG_FULL_THRESH", progFullThresh),
   ("RD_DATA_COUNT_WIDTH", "1"), ("RELATED_CLOCKS", "0"),
   ("SIM_ASSERT_CHK", "0"), ("TDATA_WIDTH", "DDR_DATA_WID"),
   ("TDEST_WIDTH", destinationWidth), ("TID_WIDTH", idWidth), ("TUSER_WIDTH", "1"),
   ("USE_ADV_FEATURES", advFeatures), ("WR_DATA_COUNT_WIDTH", "1")]

def txFifoParameters : List (String × String) :=
  fifoParameters "TX_FIFO_DEPTH" "DDR_ADDR_WID" "3"

def rxFifoParameters : List (String × String) :=
  fifoParameters "RX_FIFO_DEPTH" "1" "1" "RX_PROG_FULL_THRESH" "1002"

theorem port_counts (stem : String) (w m : Int) :
    (userPorts stem w m).length = 12 ∧ (physicalPorts stem m).length = 16 ∧
    (allPorts stem w m).length = 28 := by
  simp [userPorts, physicalPorts, allPorts]

theorem user_port_names (stem : String) (w m : Int) :
    (userPorts stem w m).map PortRequest.modulePort =
      ["user_clk", "sys_rst", "user_addr", "user_valid", "user_cmd", "user_cmd_ready",
       "user_wr_data", "user_wr_mask", "user_rd_tdata", "user_rd_tvalid",
       "user_rd_tready", "ddr_fifo_ready"] := rfl

theorem user_width_requests (stem : String) (w m : Int) :
    (userPorts stem w m).map PortRequest.width =
      [none, none, some 30, none, some 3, none, some w, some m, some w, none, none, none] := rfl

theorem physical_width_requests (stem : String) (m : Int) :
    (physicalPorts stem m).map PortRequest.width =
      [none, none, some (m / 8), some m, some (m / 8), some (m / 8), none,
       some 17, some 2, none, none, none, none, none, none, none] := rfl

theorem physical_directions (stem : String) (m : Int) :
    (physicalPorts stem m).map PortRequest.direction =
      [some .input, some .input, some .inout, some .inout, some .inout, some .inout,
       some .output, some .output, some .output, some .output, some .output,
       some .output, some .output, some .output, some .output, some .output] := rfl

theorem exact_constraint_coverage (stem : String) (m : Int) :
    (physicalPorts stem m).map PortRequest.signal =
      (pinConstraints stem m).map PinConstraint.signal := rfl

theorem constraint_counts (stem : String) (m : Int) :
    (pinConstraints stem m).length = 16 ∧ clockGroups.length = 1 ∧
    (pinConstraints stem m).length + clockGroups.length = 17 := by
  simp [pinConstraints, clockGroups]

theorem constraint_group_names (stem : String) (m : Int) :
    (pinConstraints stem m).map PinConstraint.group =
      ["ddr4_0_sys_clk_n", "ddr4_0_sys_clk_p", "ddr4_0_dm_dbi_n", "ddr4_0_dq",
       "ddr4_0_dqs_c", "ddr4_0_dqs_t", "ddr4_0_act_n", "ddr4_0_adr", "ddr4_0_ba",
       "ddr4_0_bg", "ddr4_0_ck_c", "ddr4_0_ck_t", "ddr4_0_cke", "ddr4_0_cs_n",
       "ddr4_0_odt", "ddr4_0_reset_n"] := rfl

theorem index_range_length (n : Int) : (indexRange n).length = n.toNat := by
  simp [indexRange]

theorem nonpositive_index_range (n : Int) (h : n ≤ 0) : indexRange n = [] := by
  have hn : n.toNat = 0 := by omega
  simp [indexRange, hn]

theorem ranged_indices_match (stem signalSuffix groupSuffix : String) (n : Int) :
    (rangedConstraint stem signalSuffix groupSuffix n).portIndices =
      some (rangedConstraint stem signalSuffix groupSuffix n).groupIndices := rfl

theorem wrapper_defaults_exact :
    wrapperDefaults =
      [("DDR_ADDR_WID", 32), ("DDR_DATA_WID", 512), ("TX_FIFO_DEPTH", 256),
       ("RX_FIFO_DEPTH", 256), ("DM_DBI_WID", 8), ("DQ_WID", 64),
       ("DQS_WID", 8), ("DDR_ADR_WID", 17), ("BA_WID", 2)] ∧
    parameterOverrides = [] := ⟨rfl, rfl⟩

theorem mig_request_exact :
    migIp.name = "ddr4" ∧ migIp.vendor = "xilinx.com" ∧ migIp.libraryName = "ip" ∧
    migIp.version = "2.2" ∧ migIp.moduleName = "ddr4_core" ∧
    migIp.properties =
      [("CONFIG.C0.DDR4_CasLatency", "17"), ("CONFIG.C0.DDR4_DataWidth", "64"),
       ("CONFIG.C0.DDR4_InputClockPeriod", "4998"),
       ("CONFIG.C0.DDR4_MemoryPart", "MT40A1G16RC-062E"),
       ("CONFIG.C0.DDR4_TimePeriod", "833")] := by decide

theorem vendor_instance_inventory :
    vendorInstances.length = 4 ∧
    vendorInstances = [("cmd_fifo_axis", "xpm_fifo_axis"), ("rx_fifo_axis", "xpm_fifo_axis"),
      ("ddr4_inst", "ddr4_core"), ("cdc_inst", "xpm_cdc_single")] := by decide

theorem fifo_parameter_inventory :
    txFifoParameters.length = 19 ∧ rxFifoParameters.length = 19 ∧
    txFifoParameters.map Prod.fst = rxFifoParameters.map Prod.fst := by decide

theorem cdc_parameters_exact : cdcParameters =
    [("DEST_SYNC_FF", 3), ("INIT_SYNC_FF", 1), ("SIM_ASSERT_CHK", 1), ("SRC_INPUT_REG", 0)] := rfl

/-- Generic descriptors for comparison. Only generateParsed gates source emission. -/
theorem generator_structure_contract (stem : String) (w m : Int) :
    (allPorts stem w m).length = 28 ∧
    (physicalPorts stem m).map PortRequest.signal =
      (pinConstraints stem m).map PinConstraint.signal ∧
    (pinConstraints stem m).length + clockGroups.length = 17 ∧
    (Hardware.plan w m).addressWidth = 30 ∧
    (Hardware.plan w m).wrapperAddressWidth = 32 ∧
    parameterOverrides = [] := by
  exact ⟨(port_counts stem w m).2.2, exact_constraint_coverage stem m,
    (constraint_counts stem m).2.2, rfl, rfl, rfl⟩

/-- Independent fixed-width user interface, using the mask/reference contract. -/
def fixedUserPortSpec (sourcePath : String) (bindings : Gateway.Bindings) : List PortRequest :=
  [localPort "user_clk" "user_clk" none,
   localPort "sys_rst" "sys_rst" none,
   localPort "user_addr" (Gateway.referenceSpec sourcePath bindings (.input .addr)) (some 30),
   localPort "user_valid" (Gateway.referenceSpec sourcePath bindings (.input .vld)) none,
   localPort "user_cmd" (Gateway.referenceSpec sourcePath bindings (.input .cmd)) (some 3),
   localPort "user_cmd_ready" (Gateway.referenceSpec sourcePath bindings (.output .userCmdReady)) none,
   localPort "user_wr_data" (Gateway.referenceSpec sourcePath bindings (.input .din)) (some 512),
   localPort "user_wr_mask" (Gateway.referenceSpec sourcePath bindings (.input .dinMask)) (some 64),
   localPort "user_rd_tdata" (Gateway.referenceSpec sourcePath bindings (.output .dout)) (some 512),
   localPort "user_rd_tvalid" (Gateway.referenceSpec sourcePath bindings (.output .outVld)) none,
   localPort "user_rd_tready" (Gateway.referenceSpec sourcePath bindings (.input .userRdReady)) none,
   localPort "ddr_fifo_ready" (Gateway.referenceSpec sourcePath bindings (.output .ddrFifoReady)) none]

structure Artifact where
  entity : String
  instanceName : String
  plan : Hardware.TopPlan
  ports : List PortRequest
  pins : List PinConstraint
  clocks : List ClockGroup
  sources : List String
  overrides : List (String × Int)
  deriving DecidableEq

def artifact (stem sourcePath : String) (bindings : Gateway.Bindings) (p : Hardware.TopPlan) : Artifact :=
  ⟨"ddr4_isov", stem ++ "_inst", p, allPorts stem p.dataWidth p.migWidth sourcePath bindings,
    pinConstraints stem p.migWidth, clockGroups, sourceFiles, parameterOverrides⟩

/-- No source registration, top construction, or constraints are emitted when
resolved initialization rejects. Host-local assignments precede this boundary. -/
def generateParsed (platformWidth blockWidth : Option Hardware.ParsedWidth)
    (stem sourcePath : String) (bindings : Gateway.Bindings) : Except Hardware.InitError Artifact :=
  match Hardware.resolveParsedConfig platformWidth blockWidth with
  | .error error => .error error
  | .ok p => .ok (artifact stem sourcePath bindings p)

def generate (platformWidth blockWidth : Option Int) (stem sourcePath : String)
    (bindings : Gateway.Bindings) : Except Hardware.InitError Artifact :=
  generateParsed (platformWidth.map Hardware.parsedInteger) (blockWidth.map Hardware.parsedInteger)
    stem sourcePath bindings

def fixedArtifactSpec (stem sourcePath : String) (bindings : Gateway.Bindings) : Artifact :=
  ⟨"ddr4_isov", stem ++ "_inst", Hardware.fixedPlan,
    fixedUserPortSpec sourcePath bindings ++ physicalPorts stem 64,
    pinConstraints stem 64, clockGroups, sourceFiles, parameterOverrides⟩

theorem user_gateway_wiring (stem sourcePath : String) (bindings : Gateway.Bindings) :
    userPorts stem 512 64 sourcePath bindings = fixedUserPortSpec sourcePath bindings := by
  unfold userPorts fixedUserPortSpec
  simp only [Gateway.reference_contract]

/-- Every registered role keeps the exact supplied reference; normalized names
are not assumed to be the final nets selected by whole-design binding. -/
theorem registered_user_gateway_wiring (stem sourcePath : String)
    (references : Gateway.Port → String) :
    (userPorts stem 512 64 sourcePath (Gateway.registeredBindings references)).map
      PortRequest.signal =
      ["user_clk", "sys_rst", references (.input .addr), references (.input .vld),
       references (.input .cmd), references (.output .userCmdReady), references (.input .din),
       references (.input .dinMask), references (.output .dout), references (.output .outVld),
       references (.input .userRdReady), references (.output .ddrFifoReady)] := rfl

theorem unregistered_user_gateway_wiring (stem sourcePath : String) :
    (userPorts stem 512 64 sourcePath Gateway.noBindings).map PortRequest.signal =
      ["user_clk", "sys_rst", Gateway.maskName sourcePath (.input .addr),
       Gateway.maskName sourcePath (.input .vld), Gateway.maskName sourcePath (.input .cmd),
       Gateway.maskName sourcePath (.output .userCmdReady), Gateway.maskName sourcePath (.input .din),
       Gateway.maskName sourcePath (.input .dinMask), Gateway.maskName sourcePath (.output .dout),
       Gateway.maskName sourcePath (.output .outVld), Gateway.maskName sourcePath (.input .userRdReady),
       Gateway.maskName sourcePath (.output .ddrFifoReady)] := by
  simp only [userPorts, List.map_cons, List.map_nil, localPort, Gateway.unregistered_reference]

theorem fixed_artifact_contract (stem sourcePath : String) (bindings : Gateway.Bindings) :
    artifact stem sourcePath bindings Hardware.fixedPlan = fixedArtifactSpec stem sourcePath bindings := by
  unfold artifact fixedArtifactSpec allPorts Hardware.fixedPlan Hardware.plan
  simp only [user_gateway_wiring]

theorem parsed_generation_contract (w m : Hardware.ParsedWidth) (stem sourcePath : String)
    (bindings : Gateway.Bindings) :
    generateParsed (some m) (some w) stem sourcePath bindings =
      .ok (fixedArtifactSpec stem sourcePath bindings) ↔
      Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64 := by
  by_cases h : Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64
  · have hr := (Hardware.parsed_initialize_contract w m).2 h
    simp only [generateParsed, hr, fixed_artifact_contract]
    exact ⟨fun _ => h, fun _ => True.intro⟩
  · have hr := (Hardware.parsed_rejection_exact w m).2 h
    simp only [generateParsed, hr]
    constructor
    · intro he
      cases he
    · intro he
      exact False.elim (h he)

theorem parsed_generation_rejected (w m : Hardware.ParsedWidth) (stem sourcePath : String)
    (bindings : Gateway.Bindings) (h : ¬ (Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64)) :
    generateParsed (some m) (some w) stem sourcePath bindings = .error .widthMismatch := by
  simp [generateParsed, (Hardware.parsed_rejection_exact w m).2 h]

theorem generated_artifact_is_fixed (w m : Hardware.ParsedWidth) (stem sourcePath : String)
    (bindings : Gateway.Bindings) (result : Artifact)
    (h : generateParsed (some m) (some w) stem sourcePath bindings = .ok result) :
    result = fixedArtifactSpec stem sourcePath bindings := by
  unfold generateParsed at h
  cases hr : Hardware.resolveParsedConfig (some m) (some w) with
  | error error => simp [hr] at h
  | ok p =>
    have hp := ((Hardware.parsed_result_exact w m p).1 hr).2.2
    subst p
    simpa [hr, fixed_artifact_contract] using h.symm

theorem generated_interface_dimensions (w m : Hardware.ParsedWidth) (stem sourcePath : String)
    (bindings : Gateway.Bindings) (result : Artifact)
    (h : generateParsed (some m) (some w) stem sourcePath bindings = .ok result) :
    Hardware.FixedInterfaceCompatible result.plan ∧
    result.ports.length = 28 ∧ result.pins.length = 16 ∧
    result.pins.map (fun p => p.groupIndices.length) =
      [1, 1, 8, 64, 8, 8, 1, 17, 2, 1, 1, 1, 1, 1, 1, 1] := by
  rw [generated_artifact_is_fixed w m stem sourcePath bindings result h]
  simp [fixedArtifactSpec, Hardware.FixedInterfaceCompatible, Hardware.fixedPlan, Hardware.plan,
    fixedUserPortSpec, physicalPorts, pinConstraints, scalarConstraint, rangedConstraint, indexRange]

theorem integer_generation_contract (w m : Int) (stem sourcePath : String)
    (bindings : Gateway.Bindings) :
    generate (some m) (some w) stem sourcePath bindings =
      .ok (fixedArtifactSpec stem sourcePath bindings) ↔ w = 512 ∧ m = 64 := by
  simpa [generate, Hardware.ExactWidth, Hardware.parsedInteger] using
    parsed_generation_contract (Hardware.parsedInteger w) (Hardware.parsedInteger m)
      stem sourcePath bindings

end Casper.Blocks.Ddr4.Interface
