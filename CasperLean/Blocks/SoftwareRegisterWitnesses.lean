import CasperLean.Blocks.SoftwareRegisterContract

namespace Casper.SoftwareRegister

/-- A legal productive input exists for every represented field configuration. -/
theorem productive_to (c : Config) (hne : c.fields ≠ []) (s : Nat) :
    Shaped c.fields (zeroFrame c.fields) ∧
    (runToAt c (fun _ => some (zeroFrame c.fields)) (s + (c.ioDelay + 1))).gateway =
      some ⟨some s, specificationWord (zeroFrame c.fields)⟩ := by
  exact ⟨zeroFrame_shaped c.fields, to_event_delivery c _ s _ hne rfl⟩

theorem productive_from (c : Config) (hne : c.fields ≠ []) (s : Nat) :
    (zeroBits 32).length = 32 ∧
    runFromGatewayAt c (fun _ => some (zeroBits 32)) (s + c.ioDelay) =
      some ⟨some s, unpackSpec c.fields (zeroBits 32)⟩ := by
  exact ⟨by simp [zeroBits], from_event_delivery c _ s _ hne rfl⟩

theorem from_public_shape (c : Config) (bits : Bits) (hc : c.Legal)
    (hbits : bits.length = 32) : Shaped c.fields (unpackSpec c.fields bits) := by
  rw [← unpack_spec]
  apply unpack_shaped
  simpa [hbits] using hc.1

/-- Productive witnesses for BOTH directions: the To runtime delivers a packed
word and the From runtime delivers a shaped unpacked frame, each at its own
source latency.  The direction-dispatched public `run` agrees with whichever
specification `cfg.direction` selects (`complete_contract`). -/
theorem uniform_productive (n : Nat) (f : Field) (d : Nat) (simulation : Bool)
    (hn : 0 < n) (hf : fieldLegal f = true) (hfit : n * f.width ≤ 32) (s : Nat) :
    (uniformConfig n f .toProcessor d simulation).Legal ∧
    (∃ value, Shaped (uniformConfig n f .toProcessor d simulation).fields value ∧
      (runToAt (uniformConfig n f .toProcessor d simulation) (fun _ => some value)
        (s + (d + 1))).gateway = some ⟨some s, specificationWord value⟩) ∧
    (uniformConfig n f .fromProcessor d simulation).Legal ∧
    (∃ word, word.length = 32 ∧
      ∃ value, Shaped (uniformConfig n f .fromProcessor d simulation).fields value ∧
      runFromGatewayAt (uniformConfig n f .fromProcessor d simulation) (fun _ => some word)
        (s + d) = some ⟨some s, value⟩) := by
  have hne : ∀ dir, (uniformConfig n f dir d simulation).fields ≠ [] := by
    intro dir he
    have hl := uniform_config_field_count n f dir d simulation
    rw [he] at hl
    simp only [List.length_nil] at hl
    omega
  have hlt := uniform_config_legal n f .toProcessor d simulation hf hfit
  have hlf := uniform_config_legal n f .fromProcessor d simulation hf hfit
  refine ⟨hlt, ⟨zeroFrame (uniformConfig n f .toProcessor d simulation).fields,
    productive_to (uniformConfig n f .toProcessor d simulation) (hne _) s⟩, hlf,
    zeroBits 32, by simp [zeroBits], _,
    from_public_shape _ (zeroBits 32) hlf (by simp [zeroBits]),
    (productive_from (uniformConfig n f .fromProcessor d simulation) (hne _) s).2⟩

theorem gateway_always_32_bits (c : Config) (input : Nat → Option Frame) (t : Nat) :
    (runToAt c input t).gateway.map (fun p => p.value.length) =
      (runToAt c input t).gateway.map (fun _ => 32) := by
  by_cases he : c.fields = []
  · simp [runToAt, he]
  · rw [to_gateway_history c input t he]
    generalize (if c.ioDelay + 1 ≤ t then tagInput input (t - (c.ioDelay + 1))
      else initialPacket (zeroFrame c.fields)) = source
    cases source <;> simp [mapPacket, specificationWord, pad32_length]

theorem gateway_no_numerical_loss (c : Config) (frame : Frame)
    (hc : c.Legal) (hshape : Shaped c.fields frame) :
    unsigned (specificationWord frame) = unsignedSpec (packSpec frame) := by
  have hlen : (pack frame).length ≤ 32 := by
    rw [pack_length c.fields frame hshape]
    exact hc.1
  rw [← encodeWord_spec]
  exact (pad32_exact_unsigned (pack frame) hlen).trans (packed_numerical_correct frame)

/-- Slicing/reinterpreting a legal packed register recovers every field exactly. -/
theorem field_roundtrip (c : Config) (frame : Frame) (hc : c.Legal)
    (hshape : Shaped c.fields frame) :
    unpackSpec c.fields (specificationWord frame) = frame := by
  rw [← unpack_spec, ← encodeWord_spec]
  exact unpack_pad32_pack c.fields frame hshape hc.1

theorem from_simulation_roundtrip (c : Config) (input : Nat → Option Frame)
    (s : Nat) (value : Frame) (hc : c.Legal) (hne : c.fields ≠ [])
    (hsim : c.simPort = true) (hin : input s = some value)
    (hshape : Shaped c.fields value) :
    runFromSimulationAt c input (s + c.ioDelay) = some ⟨some s, value⟩ := by
  rw [from_simulation_history c input _ hne]
  simp [hsim, tagInput, hin, mapPacket, field_roundtrip c value hc hshape]

/-- The actual delivered packet has the exact independent positional value. -/
theorem delivered_numerical_contract (c : Config) (input : Nat → Option Frame)
    (s : Nat) (value : Frame) (hc : c.Legal) (hne : c.fields ≠ [])
    (hin : input s = some value) (hshape : Shaped c.fields value) :
    ∃ packet, (runToAt c input (s + (c.ioDelay + 1))).gateway = some packet ∧
      packet.origin = some s ∧ packet.value.length = 32 ∧
      unsigned packet.value = unsignedSpec (packSpec value) := by
  refine ⟨⟨some s, specificationWord value⟩, to_event_delivery c input s value hne hin,
    rfl, ?_, gateway_no_numerical_loss c value hc hshape⟩
  exact pad32_length (packSpec value)

theorem delivered_field_shape (c : Config) (input : Nat → Option Bits)
    (s : Nat) (value : Bits) (hc : c.Legal) (hne : c.fields ≠ [])
    (hin : input s = some value) (hwidth : value.length = 32) :
    ∃ packet, runFromGatewayAt c input (s + c.ioDelay) = some packet ∧
      packet.origin = some s ∧ Shaped c.fields packet.value := by
  exact ⟨⟨some s, unpackSpec c.fields value⟩, from_event_delivery c input s value hne hin,
    rfl, from_public_shape c value hc hwidth⟩

def mixedConfig (direction : Direction) (d : Nat) (simulation : Bool) : Config :=
  { fields := [⟨"flag", 1, 0, .boolean⟩, ⟨"temperature", 7, 3, .signed⟩,
      ⟨"count", 8, -2, .unsigned⟩]
    direction := direction, ioDelay := d, simPort := simulation
    showFormat := true, samplePeriod := "1", initVal := "0" }

/-- A distinct-name, mixed-format productive family for every latency, in BOTH
directions: the To configuration is exercised by `runToAt` and the From
configuration by `runFromGatewayAt`.  The `count` field's binary point `-2` is a
Lean-model-domain witness only; vendor acceptance of `fixdt('ufix8_En-2')` and
of a negative Reinterpret/Assert `bin_pt` is an external boundary. -/
theorem mixed_config_productive (d : Nat) (simulation : Bool) (s : Nat) :
    (mixedConfig .toProcessor d simulation).Legal ∧
    (∃ value, Shaped (mixedConfig .toProcessor d simulation).fields value ∧
      (runToAt (mixedConfig .toProcessor d simulation) (fun _ => some value)
        (s + (d + 1))).gateway = some ⟨some s, specificationWord value⟩) ∧
    (mixedConfig .fromProcessor d simulation).Legal ∧
    (∃ word, word.length = 32 ∧
      ∃ value, Shaped (mixedConfig .fromProcessor d simulation).fields value ∧
      runFromGatewayAt (mixedConfig .fromProcessor d simulation) (fun _ => some word)
        (s + d) = some ⟨some s, value⟩) := by
  have hlt : (mixedConfig .toProcessor d simulation).Legal := by
    simp [Config.Legal, mixedConfig, totalWidth, fieldLegal]
  have hlf : (mixedConfig .fromProcessor d simulation).Legal := by
    simp [Config.Legal, mixedConfig, totalWidth, fieldLegal]
  refine ⟨hlt, ⟨zeroFrame (mixedConfig .toProcessor d simulation).fields,
    productive_to (mixedConfig .toProcessor d simulation) (by simp [mixedConfig]) s⟩, hlf,
    zeroBits 32, by simp [zeroBits], _,
    from_public_shape _ (zeroBits 32) hlf (by simp [zeroBits]),
    (productive_from (mixedConfig .fromProcessor d simulation) (by simp [mixedConfig]) s).2⟩

/-- The public direction-dispatched entrypoint selects the matching runtime. -/
theorem mixed_config_run_dispatch (d : Nat) (simulation : Bool)
    (input : Nat → Option Frame) (t : Nat) :
    run (mixedConfig .toProcessor d simulation) input t =
      .toProcessor (runToAt (mixedConfig .toProcessor d simulation) input t) ∧
    run (mixedConfig .fromProcessor d simulation) input t =
      .fromProcessor (runFromSimulationAt (mixedConfig .fromProcessor d simulation) input t) :=
  ⟨rfl, rfl⟩

def signedExample : Config :=
  { fields := [⟨"s", 8, 3, .signed⟩], direction := .toProcessor
    ioDelay := 2, simPort := true, showFormat := true
    samplePeriod := "1", initVal := "0" }

def exampleFrame : Frame := [List.replicate 8 true]

theorem signed_example_legal : signedExample.Legal := by decide
theorem signed_example_shaped : Shaped signedExample.fields exampleFrame := by
  simp [Shaped, signedExample, exampleFrame]

theorem wrong_latency_distinguished :
    clockOf (runToAt signedExample (fun _ => some exampleFrame) 2).gateway = none ∧
    clockOf (runToAt signedExample (fun _ => some exampleFrame) 3).gateway = some 0 := by
  decide

/-- From-direction configuration (matching `runFromGatewayAt`): zero `io_delay`
delivers clock 0 immediately, while `io_delay` 1 still shows the initial word. -/
theorem zero_from_latency_distinguished :
    ({ signedExample with direction := .fromProcessor, ioDelay := 0 } : Config).direction =
      .fromProcessor ∧
    clockOf (runFromGatewayAt { signedExample with direction := .fromProcessor, ioDelay := 0 }
      (fun _ => some (zeroBits 32)) 0) = some 0 ∧
    clockOf (runFromGatewayAt { signedExample with direction := .fromProcessor, ioDelay := 1 }
      (fun _ => some (zeroBits 32)) 0) = none ∧
    clockOf (runFromGatewayAt { signedExample with direction := .fromProcessor, ioDelay := 1 }
      (fun _ => some (zeroBits 32)) 1) = some 0 := by decide

theorem equal_payload_different_events :
    (runToAt signedExample (fun _ => some exampleFrame) 3).gateway.map Packet.value =
      (runToAt signedExample (fun _ => some exampleFrame) 4).gateway.map Packet.value ∧
    clockOf (runToAt signedExample (fun _ => some exampleFrame) 3).gateway = some 0 ∧
    clockOf (runToAt signedExample (fun _ => some exampleFrame) 4).gateway = some 1 := by
  decide

def gapInput : Nat → Option Frame
  | 0 => some exampleFrame
  | 1 => none
  | _ => some [zeroBits 8]

theorem absence_does_not_stall :
    clockOf (runToAt signedExample gapInput 3).gateway = some 0 ∧
    (runToAt signedExample gapInput 4).gateway = none ∧
    clockOf (runToAt signedExample gapInput 5).gateway = some 2 := by decide

theorem simulation_disabled_distinguished :
    (runToAt { signedExample with simPort := false }
      (fun _ => some exampleFrame) 3).simulation = none ∧
    clockOf (runToAt { signedExample with simPort := false }
      (fun _ => some exampleFrame) 3).gateway = some 0 := by decide

theorem field_order_distinguished :
    pack [[true, false], [false, true]] = [false, true, true, false] ∧
    unsigned (pack [[true, false], [false, true]]) = 6 := by decide

theorem signed_binary_point_distinguished :
    decodeField ⟨"s", 8, 3, .signed⟩ (List.replicate 8 true) = ⟨-1, -3⟩ ∧
    decodeField ⟨"u", 8, -2, .unsigned⟩ (List.replicate 8 true) = ⟨255, 2⟩ := by decide

theorem maximum_width_roundtrip_witness :
    unpack defaultConfig.fields (pad32 (pack [List.replicate 32 true])) =
      [List.replicate 32 true] := by decide

theorem empty_configuration_interface_witness :
    resolve { libraryDefaults with names := [] } = .ok { defaultConfig with fields := [] } ∧
    runToAt { defaultConfig with fields := [] } (fun _ => some []) 100 = ⟨none, none⟩ ∧
    runFromGatewayAt { defaultConfig with fields := [] } (fun _ => some (zeroBits 32)) 100 = none := by
  refine ⟨empty_fields_resolve, ?_, ?_⟩ <;> rfl

/-- Two-argument `dec2hex(n, minDigits)` initializes simulated From registers
when `sim_port = off`, matching MATLAB and `casper-slx` (`dec2hex(171, 4)`). -/
theorem two_arg_dec2hex_init_witness :
    resolvedInit "dec2hex(171, 4)" = some 171 ∧
    resolvedInit "dec2hex(171)" = some 171 ∧
    resolvedInit "dec2hex(171, -1)" = none ∧
    (runFromSimulationAt
      { defaultConfig with direction := .fromProcessor, simPort := false, initVal := "dec2hex(171, 4)" }
      (fun _ => none) 0).map (fun pkt => pkt.value.map unsigned) = some [171] := by
  decide

end Casper.SoftwareRegister
