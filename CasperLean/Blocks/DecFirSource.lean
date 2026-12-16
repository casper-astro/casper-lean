import CasperLean.Blocks.DecFirConfiguration

/-!
Source-generated ports, column wiring, and realization metadata for dec_fir.
The graph is a hierarchical source graph.  The execution theorem in the
contract module covers its explicit expression expansion, not an external
MATLAB execution or a blanket theorem about arbitrary vendor netlists.
-/

namespace Casper.DecFir

def sourceCatalogEntry : String := "casper_library_downconverter/dec_fir"
def sourceRevision : String := "ae0a1f9e9c6024a59410d6ca41f0443e9f646898"
def sourceMaskCoefficientLiteral : String := "0.10000000000000000555111512312578"

inductive SourceChannel | real | imag
  deriving DecidableEq, Repr

def SourceChannel.offset : SourceChannel → Nat
  | .real => 0
  | .imag => 1

def sourceChannels : List SourceChannel := [.real, .imag]

inductive SourceNode
  | syncIn | input (channel : SourceChannel) (lane : Nat)
  | column (index : Nat) | sum (channel : SourceChannel)
  | shift (channel : SourceChannel) | convert (channel : SourceChannel)
  | pack | syncDelay | syncOut | dataOut
  deriving DecidableEq, Repr

structure SourceEndpoint where
  node : SourceNode
  pin : Nat
  deriving DecidableEq, Repr

structure SourceWire where
  source : SourceEndpoint
  target : SourceEndpoint
  deriving DecidableEq, Repr

structure SourcePort where
  node : SourceNode
  number : Nat
  deriving DecidableEq, Repr

def sourceInputNumber (side : SourceChannel) (lane : Nat) : Nat :=
  2 * lane + 2 + side.offset

def sourceFrontPin (side : SourceChannel) (lane : Nat) : Nat :=
  2 * lane + 1 + side.offset

def sourceBackPin (c : Config) (side : SourceChannel) (lane : Nat) : Nat :=
  2 * c.lanes + sourceFrontPin side lane

def sourceSumPin (c : Config) (side : SourceChannel) : Nat :=
  (if c.folded then 4 else 2) * c.lanes + 1 + side.offset

def sourceInputPorts (c : Config) : List SourcePort :=
  ⟨.syncIn, 1⟩ :: (List.range c.lanes).flatMap (fun lane =>
    sourceChannels.map (fun side => ⟨.input side lane, sourceInputNumber side lane⟩))

def sourceOutputPorts : List SourcePort := [⟨.syncOut, 1⟩, ⟨.dataOut, 2⟩]

/-- Empty library configurations have no ports; unresolved construction
branches make no claim about the partially drawn host interface. -/
def resolvedSourcePorts : Resolution → Option (List SourcePort × List SourcePort)
  | .empty => some ([], [])
  | .active c => some (sourceInputPorts c, sourceOutputPorts)
  | _ => none

theorem empty_source_interface (r : RawConfig) (h : r.nInputs = 0) :
    resolvedSourcePorts (resolve r) = some ([], []) := by
  rw [(empty_precedes_bad_settings r h).2]
  rfl

/-- Columns receive a reversed lane-sized slice of the original vector. -/
def sourceCoefficientIndex (c : Config) (column lane : Nat) : Nat :=
  column * c.lanes + (c.lanes - 1 - lane)

def sourceColumnCoefficients (c : Config) (column : Nat) : List DecimalCoeff :=
  (List.range c.lanes).map (fun lane =>
    (c.coeffs[sourceCoefficientIndex c column lane]?).getD ⟨0, 1⟩)

def sourceForwardWire (_c : Config) (column lane : Nat) (side : SourceChannel) : SourceWire :=
  { source := if column = 0 then ⟨.input side lane, 1⟩
      else ⟨.column (column - 1), sourceFrontPin side lane⟩
    target := ⟨.column column, sourceFrontPin side lane⟩ }

/-- Last forward output turns into its own backward input; preceding columns
receive the next column's registered backward output. -/
def sourceBackwardWire (c : Config) (column lane : Nat) (side : SourceChannel) : SourceWire :=
  { source := if column + 1 < c.columns then
      ⟨.column (column + 1), sourceBackPin c side lane⟩
    else ⟨.column column, sourceFrontPin side lane⟩
    target := ⟨.column column, sourceBackPin c side lane⟩ }

def sourceColumnSumWire (c : Config) (column : Nat) (side : SourceChannel) : SourceWire :=
  ⟨⟨.column column, sourceSumPin c side⟩, ⟨.sum side, column + 2⟩⟩

def sourceForwardWires (c : Config) : List SourceWire :=
  (List.range c.columns).flatMap (fun column =>
    (List.range c.lanes).flatMap (fun lane =>
      sourceChannels.map (sourceForwardWire c column lane)))

def sourceBackwardWires (c : Config) : List SourceWire :=
  (List.range c.columns).flatMap (fun column =>
    (List.range c.lanes).flatMap (fun lane =>
      sourceChannels.map (sourceBackwardWire c column lane)))

def sourceColumnSumWires (c : Config) : List SourceWire :=
  (List.range c.columns).flatMap (fun column =>
    sourceChannels.map (sourceColumnSumWire c column))

def sourceTailWires : List SourceWire :=
  [⟨⟨.sum .real, 2⟩, ⟨.shift .real, 1⟩⟩,
   ⟨⟨.sum .imag, 2⟩, ⟨.shift .imag, 1⟩⟩,
   ⟨⟨.shift .real, 1⟩, ⟨.convert .real, 1⟩⟩,
   ⟨⟨.shift .imag, 1⟩, ⟨.convert .imag, 1⟩⟩,
   ⟨⟨.convert .real, 1⟩, ⟨.pack, 1⟩⟩,
   ⟨⟨.convert .imag, 1⟩, ⟨.pack, 2⟩⟩,
   ⟨⟨.pack, 1⟩, ⟨.dataOut, 1⟩⟩,
   ⟨⟨.syncIn, 1⟩, ⟨.syncDelay, 1⟩⟩,
   ⟨⟨.syncDelay, 1⟩, ⟨.sum .real, 1⟩⟩,
   ⟨⟨.syncDelay, 1⟩, ⟨.sum .imag, 1⟩⟩,
   ⟨⟨.sum .real, 1⟩, ⟨.syncOut, 1⟩⟩]

def sourceWires (c : Config) : List SourceWire :=
  sourceForwardWires c ++ sourceColumnSumWires c ++ sourceTailWires ++
    (if c.folded then sourceBackwardWires c else [])

def sourceColumnType (c : Config) : String :=
  if c.folded then "casper_library_downconverter/fir_dbl_col"
  else "casper_library_downconverter/fir_col"

def sourceSyncType (_c : Config) : String := "xbsIndex_r4/Delay"
def sourceSyncParameter (_c : Config) : String := "latency"
def syncRequest (c : Config) : String × String × List (String × String) :=
  ("sync_pipeline", sourceSyncType c, [("en","off"), (sourceSyncParameter c, toString c.preSyncLatency)])

/-- Source-written parameters; vendor template defaults are not filled in. -/
structure SourceColumnMetadata where
  lanes : Nat
  coeffs : List DecimalCoeff
  coefficientWidth : Nat
  coefficientBP : Int
  multiplierLatency : Nat
  adderLatency : Nat
  firstStageHdl : Bool
  adderImplementation : AdderImpl
  deriving DecidableEq, Repr

def sourceColumnMetadata (c : Config) (column : Nat) : SourceColumnMetadata :=
  ⟨c.lanes, sourceColumnCoefficients c column, c.coeffWidth, c.coeffBP,
   c.multLatency, c.addLatency, c.absorbAdders, c.adderImpl⟩

/-- Exact declared pinned adder_tree mask names, including inherited fixed
point and dvalid settings. No `latency` alias is declared. -/
def sourceAdderTreeMaskKeys : List String :=
  ["n_inputs", "csp_latency", "adder_imp", "first_stage_hdl", "floating_point",
   "dvalid_en", "float_type", "frac_width", "exp_width"]

def sourceInnerAdderRequestKeys (c : Config) : List String :=
  if 1 < c.lanes then
    ["n_inputs", "csp_latency",
      "first_stage_hdl", "adder_imp"]
  else []

def sourceInnerAdderRequestAccepted (c : Config) : Bool :=
  (sourceInnerAdderRequestKeys c).all (fun key => sourceAdderTreeMaskKeys.contains key)

theorem column_tree_keys (c : Config) :
    sourceInnerAdderRequestKeys c =
      (if 1 < c.lanes then ["n_inputs","csp_latency","first_stage_hdl","adder_imp"] else []) ∧
    sourceInnerAdderRequestAccepted c = true := by
  by_cases h : 1 < c.lanes <;>
    simp [sourceInnerAdderRequestKeys, sourceInnerAdderRequestAccepted, sourceAdderTreeMaskKeys, h]

theorem ordinary_child_keys_declared (c : Config) (_hf : c.folded = false) :
    sourceInnerAdderRequestAccepted c = true := (column_tree_keys c).2

theorem one_lane_bypasses_child_tree (c : Config) (hn : c.lanes = 1) :
    sourceInnerAdderRequestKeys c = [] := by
  simp [sourceInnerAdderRequestKeys, hn]

structure SourceOutputMetadata where
  channelWidth : Nat
  channelBP : Int
  channelSigned : Bool
  quantization : Quantization
  converterLatency : Nat
  leftShift : Nat
  packedWidth : Nat
  packedBP : Int
  packedSigned : Bool
  realIsHigh : Bool
  deriving DecidableEq, Repr

def sourceOutputMetadata (c : Config) : SourceOutputMetadata :=
  ⟨c.outWidth, c.outBP, true, c.quantization, c.convLatency, c.lshift,
   2 * c.outWidth, 0, false, true⟩

def backwardFrameAge (c : Config) (column : Nat) : Nat :=
  2 * c.columns - 1 - column

def backwardLane (c : Config) (lane : Nat) : Nat := c.lanes - 1 - lane

/-- The source's cache path retains the prior graph without claiming that a
hash collision or hand-edited graph satisfies a new configuration contract.
Failure after construction starts is None: the host may retain a partially
mutated graph, and this adapter does not claim transactional rollback. -/
def applyInitializer {Graph : Type} (old empty : Graph) (draw : Config → Graph)
    (result : InitResult) : Option Graph :=
  match result with
  | .draw .empty => some empty
  | .draw (.active c) => some (draw c)
  | .keepExisting | .maskMismatch | .evaluationFailure | .rejected _ => some old
  | .rewireFailure | .draw _ => none

theorem cached_graph_is_preserved {Graph : Type} (old empty : Graph)
    (draw : Config → Graph) (r : RawConfig) (h : validate r = none) :
    applyInitializer old empty draw (initializeModel true true true r) = some old := by
  rw [cache_return r h]
  rfl

theorem empty_graph_is_cleared {Graph : Type} (old empty : Graph)
    (draw : Config → Graph) (r : RawConfig) (h : r.nInputs = 0) :
    applyInitializer old empty draw (initializeModel true true false r) = some empty := by
  rw [changed_state_plan r (empty_precedes_bad_settings r h).1, (empty_precedes_bad_settings r h).2]
  rfl

theorem source_output_interface :
    sourceOutputPorts = [⟨.syncOut, 1⟩, ⟨.dataOut, 2⟩] := by rfl

theorem source_input_numbers (lane : Nat) :
    sourceInputNumber .real lane = 2 * lane + 2 ∧
    sourceInputNumber .imag lane = 2 * lane + 3 := by
  simp [sourceInputNumber, SourceChannel.offset]

theorem source_input_port_count (c : Config) :
    (sourceInputPorts c).length = 1 + 2 * c.lanes := by
  have hh (xs : List Nat) : (xs.map (fun _ => 2)).sum = xs.length * 2 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  simp [sourceInputPorts, sourceChannels, List.length_flatMap, hh,
    Nat.mul_comm, Nat.add_comm]

theorem source_no_extra_control_ports (c : Config) (p : SourcePort)
    (h : p ∈ sourceInputPorts c) :
    p.node = .syncIn ∨ ∃ side lane, lane < c.lanes ∧ p.node = .input side lane := by
  simp only [sourceInputPorts, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_range] at h
  rcases h with h | ⟨lane, hl, side, _, hp⟩
  · subst p
    exact Or.inl rfl
  · subst p
    exact Or.inr ⟨side, lane, hl, rfl⟩

theorem source_front_pin_range (c : Config) (lane : Nat) (side : SourceChannel)
    (h : lane < c.lanes) :
    1 ≤ sourceFrontPin side lane ∧ sourceFrontPin side lane ≤ 2 * c.lanes := by
  cases side <;> simp [sourceFrontPin, SourceChannel.offset] <;> omega

theorem source_back_pin_range (c : Config) (lane : Nat) (side : SourceChannel)
    (h : lane < c.lanes) :
    2 * c.lanes < sourceBackPin c side lane ∧
      sourceBackPin c side lane ≤ 4 * c.lanes := by
  have hp := source_front_pin_range c lane side h
  unfold sourceBackPin
  omega

theorem source_first_column_input (c : Config) (lane : Nat) (side : SourceChannel) :
    (sourceForwardWire c 0 lane side).source = ⟨.input side lane, 1⟩ := by
  simp [sourceForwardWire]

theorem source_next_column_input (c : Config) (column lane : Nat) (side : SourceChannel) :
    (sourceForwardWire c (column + 1) lane side).source =
      ⟨.column column, sourceFrontPin side lane⟩ := by
  simp [sourceForwardWire]

theorem source_backward_next (c : Config) (column lane : Nat) (side : SourceChannel)
    (h : column + 1 < c.columns) :
    (sourceBackwardWire c column lane side).source =
      ⟨.column (column + 1), sourceBackPin c side lane⟩ := by
  simp [sourceBackwardWire, h]

theorem source_backward_turn (c : Config) (lane : Nat) (side : SourceChannel)
    (h : 0 < c.columns) :
    (sourceBackwardWire c (c.columns - 1) lane side).source =
      ⟨.column (c.columns - 1), sourceFrontPin side lane⟩ := by
  have hn : ¬c.columns - 1 + 1 < c.columns := by omega
  simp [sourceBackwardWire, hn]

theorem source_forward_wire_present (c : Config) (column lane : Nat)
    (side : SourceChannel) (hc : column < c.columns) (hl : lane < c.lanes) :
    sourceForwardWire c column lane side ∈ sourceWires c := by
  have h : sourceForwardWire c column lane side ∈ sourceForwardWires c := by
    apply List.mem_flatMap.mpr
    refine ⟨column, List.mem_range.mpr hc, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨lane, List.mem_range.mpr hl, ?_⟩
    apply List.mem_map.mpr
    exact ⟨side, by cases side <;> simp [sourceChannels], rfl⟩
  simp [sourceWires, h]

theorem source_sum_wire_present (c : Config) (column : Nat)
    (side : SourceChannel) (hc : column < c.columns) :
    sourceColumnSumWire c column side ∈ sourceWires c := by
  have h : sourceColumnSumWire c column side ∈ sourceColumnSumWires c := by
    apply List.mem_flatMap.mpr
    refine ⟨column, List.mem_range.mpr hc, ?_⟩
    apply List.mem_map.mpr
    exact ⟨side, by cases side <;> simp [sourceChannels], rfl⟩
  simp [sourceWires, h]

theorem source_backward_wire_present (c : Config) (column lane : Nat)
    (side : SourceChannel) (hc : column < c.columns) (hl : lane < c.lanes)
    (hf : c.folded = true) :
    sourceBackwardWire c column lane side ∈ sourceWires c := by
  have h : sourceBackwardWire c column lane side ∈ sourceBackwardWires c := by
    apply List.mem_flatMap.mpr
    refine ⟨column, List.mem_range.mpr hc, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨lane, List.mem_range.mpr hl, ?_⟩
    apply List.mem_map.mpr
    exact ⟨side, by cases side <;> simp [sourceChannels], rfl⟩
  simp [sourceWires, hf, h]

theorem source_coefficient_column_length (c : Config) (column : Nat) :
    (sourceColumnCoefficients c column).length = c.lanes := by
  simp [sourceColumnCoefficients]

theorem source_coefficient_index_bound (c : Config) (column lane : Nat)
    (hc : column < c.columns) (hl : lane < c.lanes) :
    sourceCoefficientIndex c column lane < c.columns * c.lanes := by
  have hm := Nat.mul_le_mul_right c.lanes (show column + 1 ≤ c.columns by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hm
  unfold sourceCoefficientIndex
  omega

theorem source_coefficient_column (c : Config) (column lane : Nat)
    (hl : lane < c.lanes) :
    sourceCoefficientIndex c column lane / c.lanes = column := by
  have hn : 0 < c.lanes := by omega
  have ho : c.lanes - 1 - lane < c.lanes := by omega
  unfold sourceCoefficientIndex
  rw [Nat.mul_comm column c.lanes, Nat.add_comm,
    Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ho, Nat.zero_add]

theorem source_coefficient_lane (c : Config) (column lane : Nat)
    (hl : lane < c.lanes) :
    sourceCoefficientIndex c column lane % c.lanes = c.lanes - 1 - lane := by
  have ho : c.lanes - 1 - lane < c.lanes := by omega
  simp [sourceCoefficientIndex, Nat.add_mod, Nat.mod_eq_of_lt ho]

/-- Coefficient/event identities cannot be confused by equal input payloads. -/
theorem source_coefficient_index_injective (c : Config) (c₁ c₂ j₁ j₂ : Nat)
    (h₁ : j₁ < c.lanes) (h₂ : j₂ < c.lanes)
    (h : sourceCoefficientIndex c c₁ j₁ = sourceCoefficientIndex c c₂ j₂) :
    c₁ = c₂ ∧ j₁ = j₂ := by
  have hc := congrArg (fun n => n / c.lanes) h
  rw [source_coefficient_column c c₁ j₁ h₁, source_coefficient_column c c₂ j₂ h₂] at hc
  have hj := congrArg (fun n => n % c.lanes) h
  rw [source_coefficient_lane c c₁ j₁ h₁, source_coefficient_lane c c₂ j₂ h₂] at hj
  exact ⟨hc, by omega⟩

theorem backward_age_at_turn (c : Config) (h : 0 < c.columns) :
    backwardFrameAge c (c.columns - 1) = c.columns := by
  unfold backwardFrameAge
  omega

theorem backward_age_step (c : Config) (column : Nat) (h : column + 1 < c.columns) :
    backwardFrameAge c column = backwardFrameAge c (column + 1) + 1 := by
  unfold backwardFrameAge
  omega

theorem backward_lane_involution (c : Config) (lane : Nat) (h : lane < c.lanes) :
    backwardLane c (backwardLane c lane) = lane := by
  unfold backwardLane
  omega

/-- The two scalar event offsets in a folded tap are complementary in the
full 2*columns*lanes coefficient window; the backward lane reversal matters. -/
theorem folded_pair_mirror_identity (c : Config) (column lane : Nat)
    (hc : column < c.columns) (hl : lane < c.lanes) :
    sourceCoefficientIndex c column lane +
      (backwardFrameAge c column * c.lanes + lane) + 1 =
        (2 * c.columns) * c.lanes := by
  have hage : column + backwardFrameAge c column + 1 = 2 * c.columns := by
    unfold backwardFrameAge
    omega
  have hm := congrArg (fun n => n * c.lanes) hage
  simp only [Nat.add_mul, Nat.one_mul] at hm
  unfold sourceCoefficientIndex
  omega

theorem source_output_metadata_complete (c : Config) :
    (sourceOutputMetadata c).channelSigned = true ∧
    (sourceOutputMetadata c).channelWidth = c.outWidth ∧
    (sourceOutputMetadata c).channelBP = c.outBP ∧
    (sourceOutputMetadata c).packedWidth = 2 * c.outWidth ∧
    (sourceOutputMetadata c).packedBP = 0 ∧
    (sourceOutputMetadata c).packedSigned = false ∧
    (sourceOutputMetadata c).realIsHigh = true := by
  simp [sourceOutputMetadata]

theorem source_sync_all (c : Config) :
    syncRequest c = ("sync_pipeline", "xbsIndex_r4/Delay",
      [("en","off"), ("latency",toString c.preSyncLatency)]) := rfl

def sourceNodes (c : Config) : List SourceNode :=
  [.syncIn] ++ (List.range c.lanes).flatMap (fun j => sourceChannels.map (SourceNode.input · j)) ++
  [.sum .real, .sum .imag] ++ (List.range c.columns).map SourceNode.column ++
  [.shift .real, .shift .imag, .convert .real, .convert .imag, .pack, .syncOut, .dataOut, .syncDelay]

theorem all_source_nodes (c : Config) :
    sourceNodes c = [.syncIn] ++ (List.range c.lanes).flatMap
      (fun j => [.input .real j, .input .imag j]) ++
      [.sum .real, .sum .imag] ++ (List.range c.columns).map SourceNode.column ++
      [.shift .real, .shift .imag, .convert .real, .convert .imag, .pack, .syncOut, .dataOut, .syncDelay] ∧
    sourceInputPorts c = ⟨.syncIn,1⟩ :: (List.range c.lanes).flatMap
      (fun j => [⟨.input .real j, 2*j+2⟩, ⟨.input .imag j, 2*j+3⟩]) := ⟨rfl,rfl⟩

theorem complete_forward_edges (c : Config) :
    sourceForwardWires c = (List.range c.columns).flatMap (fun i =>
      (List.range c.lanes).flatMap (fun j => [
        ⟨if i = 0 then ⟨.input .real j,1⟩ else ⟨.column (i-1),2*j+1⟩, ⟨.column i,2*j+1⟩⟩,
        ⟨if i = 0 then ⟨.input .imag j,1⟩ else ⟨.column (i-1),2*j+2⟩, ⟨.column i,2*j+2⟩⟩])) := rfl

theorem complete_backward_edges (c : Config) :
    sourceBackwardWires c = (List.range c.columns).flatMap (fun i =>
      (List.range c.lanes).flatMap (fun j => [
        ⟨if i+1 < c.columns then ⟨.column (i+1),2*c.lanes+(2*j+1)⟩ else ⟨.column i,2*j+1⟩,
          ⟨.column i,2*c.lanes+(2*j+1)⟩⟩,
        ⟨if i+1 < c.columns then ⟨.column (i+1),2*c.lanes+(2*j+2)⟩ else ⟨.column i,2*j+2⟩,
          ⟨.column i,2*c.lanes+(2*j+2)⟩⟩])) := rfl

theorem complete_sum_edges (c : Config) :
    sourceColumnSumWires c = (List.range c.columns).flatMap (fun i =>
      [⟨⟨.column i, (if c.folded then 4 else 2)*c.lanes+1⟩, ⟨.sum .real,i+2⟩⟩,
       ⟨⟨.column i, (if c.folded then 4 else 2)*c.lanes+2⟩, ⟨.sum .imag,i+2⟩⟩]) := rfl

theorem complete_source_graph (c : Config) :
    sourceWires c = sourceForwardWires c ++ sourceColumnSumWires c ++
      [⟨⟨.sum .real,2⟩,⟨.shift .real,1⟩⟩, ⟨⟨.sum .imag,2⟩,⟨.shift .imag,1⟩⟩,
       ⟨⟨.shift .real,1⟩,⟨.convert .real,1⟩⟩, ⟨⟨.shift .imag,1⟩,⟨.convert .imag,1⟩⟩,
       ⟨⟨.convert .real,1⟩,⟨.pack,1⟩⟩, ⟨⟨.convert .imag,1⟩,⟨.pack,2⟩⟩,
       ⟨⟨.pack,1⟩,⟨.dataOut,1⟩⟩, ⟨⟨.syncIn,1⟩,⟨.syncDelay,1⟩⟩,
       ⟨⟨.syncDelay,1⟩,⟨.sum .real,1⟩⟩, ⟨⟨.syncDelay,1⟩,⟨.sum .imag,1⟩⟩,
       ⟨⟨.sum .real,1⟩,⟨.syncOut,1⟩⟩] ++
      (if c.folded then sourceBackwardWires c else []) := rfl

theorem node_parameters (c : Config) (i : Nat) :
    sourceColumnType c = (if c.folded then "casper_library_downconverter/fir_dbl_col"
      else "casper_library_downconverter/fir_col") ∧
    sourceColumnMetadata c i = ⟨c.lanes, (List.range c.lanes).map (fun j =>
      (c.coeffs[i*c.lanes + (c.lanes-1-j)]?).getD ⟨0,1⟩), c.coeffWidth,
      c.coeffBP,c.multLatency,c.addLatency,c.absorbAdders,c.adderImpl⟩ ∧
    sourceOutputMetadata c = ⟨c.outWidth,c.outBP,true,c.quantization,c.convLatency,c.lshift,
      2*c.outWidth,0,false,true⟩ := ⟨rfl,rfl,rfl⟩

/-- Child wiring. A tap's forward register uses the same lane. Both its
backward input and register output use the reversed external lane. -/
inductive ColumnNode
  | input (back : Bool) (side : SourceChannel) (lane : Nat)
  | output (back : Bool) (side : SourceChannel) (lane : Nat)
  | tap (lane : Nat)
  | one (side : SourceChannel) | tree (side : SourceChannel)
  | term (side : SourceChannel) | sum (side : SourceChannel)
  deriving DecidableEq, Repr

abbrev ColumnEdge := ColumnNode × Nat × ColumnNode × Nat

def tapEdges (c : Config) (j : Nat) (s : SourceChannel) : List ColumnEdge :=
  let k := backwardLane c j
  [(.input false s j,1,.tap j,1+s.offset), (.tap j,1+s.offset,.output false s j,1)] ++
    (if c.folded then [(.input true s k,1,.tap j,3+s.offset),
      (.tap j,3+s.offset,.output true s k,1)] else []) ++
    [if 1 < c.lanes then (.tap j,(if c.folded then 5 else 3)+s.offset,.tree s,j+2)
     else (.tap j,(if c.folded then 5 else 3)+s.offset,.sum s,1)]

def columnEdges (c : Config) : List ColumnEdge :=
  (List.range c.lanes).flatMap (fun j => sourceChannels.flatMap (tapEdges c j)) ++
    (if 1 < c.lanes then sourceChannels.flatMap (fun s =>
      [(.one s,1,.tree s,1),(.tree s,1,.term s,1),(.tree s,2,.sum s,1)]) else [])

theorem tap_routing (c : Config) (j : Nat) (s : SourceChannel) :
    let p := if s = .real then 1 else 2
    let k := c.lanes-1-j
    let product := if c.folded then 4+p else 2+p
    tapEdges c j s = [(.input false s j,1,.tap j,p),(.tap j,p,.output false s j,1)] ++
      (if c.folded then [(.input true s k,1,.tap j,2+p),(.tap j,2+p,.output true s k,1)] else []) ++
      [if 1 < c.lanes then (.tap j,product,.tree s,j+2) else (.tap j,product,.sum s,1)] := by
  cases s <;> cases hf : c.folded <;> simp [tapEdges, backwardLane, SourceChannel.offset, hf]

theorem column_routing (c : Config) :
    columnEdges c = (List.range c.lanes).flatMap (fun j => tapEdges c j .real ++ tapEdges c j .imag) ++
      (if 1 < c.lanes then [(.one .real,1,.tree .real,1),(.tree .real,1,.term .real,1),
        (.tree .real,2,.sum .real,1),(.one .imag,1,.tree .imag,1),(.tree .imag,1,.term .imag,1),
        (.tree .imag,2,.sum .imag,1)] else []) := by
  simp [columnEdges, sourceChannels]

end Casper.DecFir
