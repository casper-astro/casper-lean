import CasperLean.Candidates

namespace Casper.Blocks.XengTvg.Client

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    runCircuit c input t = Specification.output c input t :=
  full_contract c input t

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    stateAt c input t = Specification.state c input t :=
  state_refinement c input t

example (c : Config) (input : Stream (Input c.dataFormat)) :
    runCircuit c input 0 = ⟨false, some startup, false⟩ :=
  run_initial c input

example (r : RawConfig) :
    (r.xIntBits < 0 ∧ resolve r = .error .negativeIntegrationBit) ∨
    (0 ≤ r.xIntBits ∧ r.syncPeriod < 0 ∧ resolve r = .error .negativeSyncBit) ∨
    (0 ≤ r.xIntBits ∧ 0 ≤ r.syncPeriod ∧ r.dataWidth ≤ 0 ∧
      resolve r = .error .nonpositiveDataWidth) ∨
    (0 ≤ r.xIntBits ∧ 0 ≤ r.syncPeriod ∧ 0 < r.dataWidth ∧
      r.arithmetic = .floating ∧ resolve r = .error .mixedFloatingPoint) ∨
    (0 ≤ r.xIntBits ∧ 0 ≤ r.syncPeriod ∧ 0 < r.dataWidth ∧
      r.arithmetic = .fixed ∧ ∃ c, resolve r = .ok c) :=
  configurations_exhaustive r

example (r : RawConfig) (h : r.xIntBits < 0) :
    resolve r = .error .negativeIntegrationBit :=
  resolve_negative_integration r h

example (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : r.syncPeriod < 0) :
    resolve r = .error .negativeSyncBit :=
  resolve_negative_sync r hx hs

example (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : 0 ≤ r.syncPeriod) (hw : r.dataWidth ≤ 0) :
    resolve r = .error .nonpositiveDataWidth :=
  resolve_nonpositive_width r hx hs hw

example (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : 0 ≤ r.syncPeriod)
    (hw : 0 < r.dataWidth) (ha : r.arithmetic = .floating) :
    resolve r = .error .mixedFloatingPoint :=
  resolve_mixed_floating r hx hs hw ha

example (r : RawConfig)
    (hx : 0 ≤ r.xIntBits) (hs : 0 ≤ r.syncPeriod)
    (hw : 0 < r.dataWidth) (ha : r.arithmetic = .fixed) :
    resolve r = .ok ⟨r.antBits, r.xIntBits.toNat, r.syncPeriod.toNat,
      ⟨r.dataWidth.toNat, r.dataBinPt, r.signed⟩, r.constantNibble⟩ :=
  resolve_fixed_success r hx hs hw ha

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    upCounter c input t = Specification.phase c input t % 16 ∧
    downCounter c input t = 15 - Specification.phase c input t % 16 ∧
    rowCounter c input t = Specification.phase c input t % 8 :=
  pattern_cycles c input t

example (up down : Nat) (hu : up < 16) (hd : down < 16) :
    packRamp up down < 65536 ∧
    packRamp up down / 4096 = up ∧
    packRamp up down / 256 % 16 = down ∧
    packRamp up down / 16 % 16 = up ∧
    packRamp up down % 16 = down :=
  packed_polarizations up down hu hd

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 1) :
    let u := Specification.phase c input t % 16
    let v := 15 - u
    downCounter c input t = v ∧ (v + 1) % 16 = (16 - u) % 16 ∧
    v ≠ (16 - u) % 16 ∧
    (runCircuit c input (t + 2)).data =
      some ⟨Specification.codeNumerator c.dataFormat (257 * (16 * u + v)), .ramp t⟩ :=
  ramp_delivery c input t mode

example :
    let c := simulationTraceConfig
    let x := witnessInput c 1 false
    (runCircuit c x 6).data = some ⟨0x0F0F, .ramp 4⟩ ∧
    (runCircuit c x 10).data = some ⟨0x4B4B, .ramp 8⟩ ∧
    decode ⟨4, 0, true⟩ 0xF = -1 ∧ decode ⟨4, 0, true⟩ 0xB = -5 ∧
    decode ⟨4, 0, true⟩ (BitVec.ofNat 4 ((16 - 0) % 16)) = 0 ∧
    decode ⟨4, 0, true⟩ (BitVec.ofNat 4 ((16 - 4) % 16)) = -4 :=
  ramp_examples

example (c : Config) (ant : Int)
    (input : Stream (Input c.dataFormat)) (t : Nat) :
    stateAt { c with antBits := ant } input t = stateAt c input t ∧
    runCircuit { c with antBits := ant } input t = runCircuit c input t :=
  antBits_irrelevant c ant input t

example (c : Config) (input : Stream (Input c.dataFormat)) (t k offset : Nat)
    (age : Specification.elapsed c input t = 2 ^ c.xIntBits * k + offset)
    (inside : offset < 2 ^ c.xIntBits) :
    upCounter c input (t + 1) = k % 16 ∧ downCounter c input (t + 1) = 15 - k % 16 ∧
    rowCounter c input (t + 1) = k % 8 :=
  dwell_codes c input t k offset age inside

example :
    let c := { defaultConfig with xIntBits := 0, syncPeriod := 5 }
    let x := simulationInput c 3 false
    c.antBits = 2 ∧
    rowCounter c x 11 = 7 ∧ rowCounter c x 12 = 0 ∧ upCounter c x 12 = 8 ∧
    upCounter c x 19 = 15 ∧ downCounter c x 19 = 0 ∧
    upCounter c x 20 = 0 ∧ downCounter c x 20 = 15 ∧
    (runCircuit c x 14).data = some ⟨0, .table 12 0⟩ :=
  default_antenna_wrap

example :
    sourceMask = ["ant_bits", "x_int_bits", "sync_period"] ∧
    configurationDefaults = (2, 5, 15) ∧
    defaultConfig = ⟨2, 5, 15, ⟨16, 0, false⟩, 1⟩ ∧
    sourcePorts = [("tvg_sel", 1, "ufix_2_0"), ("sync", 2, "Boolean"),
      ("data_in", 3, "Inherited"), ("valid_in", 4, "Boolean"), ("sync_out", 1, "Boolean"),
      ("data_out", 2, "Resolved by the data mux"), ("valid_out", 3, "Boolean")] ∧
    sourceBlockNames.take 4 ++ sourceBlockNames.drop 67 = sourcePorts.map Prod.fst :=
  documented_interface

example :
    sourceDelays = [("Delay1", 1), ("Delay10", 1), ("Delay2", 2), ("Delay3", 1),
      ("Delay4", 1), ("Delay5", 1), ("Delay6", 1), ("Delay7", 1), ("Delay8", 1),
      ("Delay9", 1)] ∧
    sourceMuxLatencies = [("Mux1", 0), ("Mux2", 1), ("Mux3", 1), ("Mux4", 0)] ∧
    controlTags = [("Goto", "use_tvg"), ("From1", "use_tvg"), ("From2", "use_tvg")] :=
  pipeline_inventory

example : sourceConnections.length = 75 ∧ namedWires.length = 75 := by
  refine ⟨signal_routes.2.1, ?_⟩
  rw [signal_routes.2.2]
  rfl

example (f : Format) :
    outputFormat f =
      ⟨max (f.width + (-f.binPt).toNat) (16 + f.binPt.toNat + if f.signed then 1 else 0),
       max f.binPt 0, f.signed⟩ :=
  mux_format f

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input (t + 1)).selector = 0) :
    (runCircuit c input (t + 3)).data =
      some ⟨Specification.inputNumerator c.dataFormat (input t).data, .input t⟩ :=
  bypass_delivery c input t mode

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (mode : (input t).selector = 2) :
    (runCircuit c input (t + 2)).data =
      some ⟨Specification.codeNumerator c.dataFormat (4096 * c.constantNibble.val + 0xA4E),
        .constant⟩ ∧
    (c.constantNibble.val = 1 → (runCircuit c input (t + 2)).data =
      some ⟨Specification.codeNumerator c.dataFormat 0x1A4E, .constant⟩) :=
  constant_delivery c input t mode

example (left right : Fin 8 → BitVec 32) (row : Nat)
    (h : (left ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536 =
         (right ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536) :
    tableCode left row = tableCode right (row + 8) ∧
    tableCode left row = (left ⟨row % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536 :=
  register_slice left right row h

example (c : Config) (input : Stream (Input c.dataFormat)) (s d : Nat)
    (start : s = 0 ∨ ∃ r, s = r + 1 ∧ Specification.syncSelected c input r = true)
    (quiet : ∀ i, i < d → Specification.syncSelected c input (s + i) = false)
    (mode : (input (s + d + 1)).selector = 3) :
    let row := d / 2 ^ c.xIntBits % 8
    rowCounter c input (s + d + 1) = row ∧
    (runCircuit c input (s + d + 3)).data =
      some ⟨Specification.codeNumerator c.dataFormat
        (((input (s + d + 1)).registers ⟨row, Nat.mod_lt _ (by decide)⟩).toNat % 65536),
        .table (s + d + 1) row⟩ :=
  register_delivery c input s d start quiet mode

example (c : Config) (input : Stream (Input c.dataFormat)) :
    runCircuit c input 0 = ⟨false, some ⟨0, .startup⟩, false⟩ ∧
    runCircuit c input 1 = ⟨false, some ⟨0, .startup⟩, false⟩ ∧
    ((input 0).selector = 0 → runCircuit c input 2 = ⟨false, some ⟨0, .startup⟩, false⟩) ∧
    (runCircuit c input 3).sync = (input 0).sync ∧
    (runCircuit c input 3).valid = (input 0).valid ∧
    (runCircuit c input 4).sync = (input 1).sync ∧
    (runCircuit c input 4).valid = (input 1).valid :=
  startup_ports c input

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    (runCircuit c input (t + 5)).sync =
      (if (input t).selector = 0 then (input (t + 2)).sync
       else decide (t % 2 ^ c.syncPeriod = 0)) ∧
    (runCircuit c input (t + 5)).valid =
      (if (input t).selector = 0 then (input (t + 2)).valid else true) :=
  sideband_sources c input t

example (c : Config)
    (input : Stream (Input c.dataFormat)) (t : Nat) :
    integrationCounter c input t = Specification.integrationValue c input t ∧
    bitAt (integrationCounter c input t) c.xIntBits =
      decide (Specification.elapsed c input t / 2 ^ c.xIntBits % 2 = 1) :=
  integration_epoch c input t

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    rowCounter c input t = Specification.rowValue c input t ∧
    rowCounter c input t < 8 :=
  register_phase c input t

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) :
    Specification.phase c input (t + 1) = Specification.elapsed c input t / 2 ^ c.xIntBits :=
  elapsed_phase c input t

example (c : Config) (input : Stream (Input c.dataFormat)) (s d : Nat)
    (start : s = 0 ∨ ∃ r, s = r + 1 ∧ Specification.syncSelected c input r = true)
    (quiet : ∀ i, i < d → Specification.syncSelected c input (s + i) = false) :
    Specification.elapsed c input (s + d) = d :=
  uninterrupted_clocks c input s d start quiet

example (c : Config) (t : Nat) :
    generatedSync c (t + 2) = decide (t % 2 ^ c.syncPeriod = 0) :=
  sync_cadence c t

example (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat)
    (h : Specification.syncSelected c input t = true) :
    integrationCounter c input (t + 1) = 0 ∧
    upCounter c input (t + 2) = 0 ∧ downCounter c input (t + 2) = 15 ∧
    rowCounter c input (t + 2) = 0 :=
  sync_restart c input t h

example :
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 3 =
      ⟨false, some ⟨0, .table 1 0⟩, false⟩ ∧
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 4 =
      ⟨false, some ⟨4369, .table 2 1⟩, false⟩ ∧
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 5 =
      ⟨true, some ⟨8738, .table 3 2⟩, true⟩ ∧
    runCircuit simulationTraceConfig (simulationInput simulationTraceConfig 3 false) 6 =
      ⟨false, some ⟨0, .table 4 0⟩, true⟩ :=
  single_clock_rows

example :
    let c := { defaultConfig with xIntBits := 1, syncPeriod := 3 }
    let x := simulationInput c 3 false
    (runCircuit c x 4).data = some ⟨0, .table 2 0⟩ ∧
    (runCircuit c x 5).data = some ⟨4369, .table 3 1⟩ ∧
    (runCircuit c x 6).data = some ⟨0, .table 4 0⟩ ∧
    (runCircuit c x 7).data = some ⟨0, .table 5 0⟩ ∧
    (runCircuit c x 8).data = some ⟨4369, .table 6 1⟩ :=
  shortened_row

example (c : Config) (input : Stream (Input c.dataFormat))
    (t : Nat) (h : 4 ≤ (input t).selector) :
    (runCircuit c input (t + 2)).data = none :=
  invalid_selector_absent c input t h

example (c : Config) :
    (runCircuit c (witnessInput c 2 false) 2).data = some (constantPacket c) ∧
    (runCircuit c (witnessInput c 2 false) 2).valid = false ∧
    (runCircuit c (witnessInput c 2 false) 5).valid = true :=
  generated_valid_startup_discrepancy c

example (c : Config) :
    (runCircuit c (switchingWitness c) 5).data = some (constantPacket c) ∧
    (runCircuit c (switchingWitness c) 5).valid = false ∧
    (runCircuit c (switchingWitness c) 8).valid = true :=
  switching_selector_discrepancy c

end Casper.Blocks.XengTvg.Client
