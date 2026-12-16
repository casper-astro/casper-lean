import CasperLean.Core.Ports
import CasperLean.Blocks.RedPitayaDac

/-! Independent numerical/public contract and arbitrary gateway histories. -/
namespace CasperLean.RedPitayaDac

/-- Direct public formula, without any call to the graph interpreter, node
semantics, `quantize`, or `convert`. This fixes the rounding direction, binary
point, wrapping modulus, both channels, and the two independent controls. -/
def gatewaySpec (m : Mode) (i : Inputs) : GatewayResult m :=
  ⟨i.reset, i.valid,
   BitVec.ofInt (bits m) (i.dataI.numerator / (2 : Int) ^ i.dataI.fractionalBits),
   BitVec.ofInt (bits m) (i.dataQ.numerator / (2 : Int) ^ i.dataQ.fractionalBits)⟩

/-- Integer decoding specified independently from the implementation's signed
BitVec view. The public binary point is zero. -/
def signedDecode (m : Mode) (w : BitVec (bits m)) : Int :=
  if w.toNat < 2 ^ (bits m - 1) then (w.toNat : Int)
  else (w.toNat : Int) - (2 : Int) ^ bits m

def signedSpec (m : Mode) (x : Sample) : Int :=
  ((x.numerator / (2 : Int) ^ x.fractionalBits + (2 : Int) ^ (bits m - 1)) %
    (2 : Int) ^ bits m) - (2 : Int) ^ (bits m - 1)

theorem configuration_coverage (n : Int) :
    (resolveMode n = some .bits10 ↔ n = 10) ∧
    (resolveMode n = some .bits14 ↔ n = 14) ∧
    (resolveMode n = none ↔ n ≠ 10 ∧ n ≠ 14) := by
  by_cases h10 : n = 10 <;> by_cases h14 : n = 14 <;>
    simp_all [resolveMode]

theorem every_mode_covered (m : Mode) :
    m = .bits10 ∨ m = .bits14 := by
  cases m <;> simp

theorem all_nodes_evaluate (m : Mode) (i : Inputs) :
    runGraph m i .resetIn = some (.flag i.reset) ∧
    runGraph m i .validIn = some (.flag i.valid) ∧
    runGraph m i .iIn = some (.sample i.dataI) ∧
    runGraph m i .qIn = some (.sample i.dataQ) ∧
    runGraph m i .resetCast = some (.flag i.reset) ∧
    runGraph m i .validCast = some (.flag i.valid) ∧
    runGraph m i .iCast = some (.word (convert m i.dataI)) ∧
    runGraph m i .qCast = some (.word (convert m i.dataQ)) ∧
    runGraph m i .resetOut = some (.flag i.reset) ∧
    runGraph m i .validOut = some (.flag i.valid) ∧
    runGraph m i .iOut = some (.word (convert m i.dataI)) ∧
    runGraph m i .qOut = some (.word (convert m i.dataQ)) := by
  simp [runGraph, circuit, evalNode, writeValue, evalPrimitive, List.foldl]

theorem runGateway_contract (m : Mode) (i : Inputs) :
    runGateway m i = some (gatewaySpec m i) := by
  simp [runGateway, runGraph, circuit, evalNode, writeValue, evalPrimitive,
    List.foldl, gatewaySpec, convert, quantize, scale]

theorem total_productive (m : Mode) (i : Inputs) :
    ∃ out, runGateway m i = some out :=
  ⟨gatewaySpec m i, runGateway_contract m i⟩

theorem scale_positive (x : Sample) : 0 < scale x := by
  exact Int.pow_pos (by decide : (0 : Int) < 2)

/-- Exact quantization error in input integer units. Dividing this nonnegative
remainder by scale gives a real error in [0,1), before modular wrap. -/
theorem quantization_remainder (x : Sample) :
    0 ≤ x.numerator % scale x ∧ x.numerator % scale x < scale x ∧
    x.numerator % scale x + scale x * quantize x = x.numerator := by
  have hp := scale_positive x
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp,
    Int.emod_add_mul_ediv _ _⟩

theorem converted_code_exact (m : Mode) (x : Sample) :
    (convert m x).toNat =
      ((x.numerator / (2 : Int) ^ x.fractionalBits) % (2 : Int) ^ bits m).toNat := by
  simp [convert, quantize, scale, BitVec.toNat_ofInt]

/-- Exact signed wrapping for every signed input numerator and every fractional
precision, including overflow by arbitrarily many periods. -/
theorem signed_conversion_exact (m : Mode) (x : Sample) :
    signedDecode m (convert m x) = signedSpec m x := by
  unfold signedDecode
  rw [converted_code_exact]
  cases m <;>
    simp [signedSpec, bits] <;> omega

theorem signed_output_range (m : Mode) (x : Sample) :
    -((2 : Int) ^ (bits m - 1)) ≤ signedDecode m (convert m x) ∧
    signedDecode m (convert m x) < (2 : Int) ^ (bits m - 1) := by
  rw [signed_conversion_exact]
  cases m <;> simp [signedSpec, bits] <;> omega

theorem in_range_integer_exact (m : Mode) (n : Int)
    (hl : -((2 : Int) ^ (bits m - 1)) ≤ n)
    (hu : n < (2 : Int) ^ (bits m - 1)) :
    signedDecode m (convert m ⟨n, 0⟩) = n := by
  rw [signed_conversion_exact]
  cases m <;> simp_all [signedSpec, bits] <;> omega

theorem fractional_error_before_wrap (x : Sample) :
    x.numerator = scale x * quantize x + x.numerator % scale x ∧
    0 ≤ x.numerator % scale x ∧ x.numerator % scale x < scale x := by
  obtain ⟨hn, hl, he⟩ := quantization_remainder x
  exact ⟨by omega, hn, hl⟩

theorem controls_do_not_gate_data (m : Mode) (i : Inputs) (r v : Bool) :
    runGateway m {i with reset := r, valid := v} =
      some ⟨r, v, (gatewaySpec m i).dataI, (gatewaySpec m i).dataQ⟩ := by
  rw [runGateway_contract]
  rfl

theorem runStream_contract (m : Mode) (input : Nat → Inputs) (t : Nat) :
    runStream m input t = some ⟨t, gatewaySpec m (input t)⟩ := by
  simp [runStream, runGateway_contract]

theorem stream_origin (m : Mode) (input : Nat → Inputs) (t : Nat) (out : Observation m)
    (h : runStream m input t = some out) : out.event = t := by
  rw [runStream_contract] at h
  cases Option.some.inj h
  rfl

theorem no_event_duplication (m : Mode) (input : Nat → Inputs) (t u : Nat)
    (out : Observation m) (ht : runStream m input t = some out)
    (hu : runStream m input u = some out) : t = u :=
  (stream_origin m input t out ht).symm.trans (stream_origin m input u out hu)

theorem event_order (m : Mode) (input : Nat → Inputs) (t u : Nat)
    (a b : Observation m) (ha : runStream m input t = some a)
    (hb : runStream m input u = some b) : a.event < b.event ↔ t < u := by
  rw [stream_origin m input t a ha, stream_origin m input u b hb]

theorem runPrefix_contract (m : Mode) (input : Nat → Inputs) (n : Nat) :
    runPrefix m input n = (List.range n).map
      (fun t => some (Observation.mk t (gatewaySpec m (input t)))) := by
  simp [runPrefix, runStream_contract]

theorem prefix_length (m : Mode) (input : Nat → Inputs) (n : Nat) :
    (runPrefix m input n).length = n := by simp [runPrefix]

theorem prefix_consistency (m : Mode) (input : Nat → Inputs) (n k : Nat) (h : n ≤ k) :
    (runPrefix m input k).take n = runPrefix m input n := by
  simp only [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem current_event_locality (m : Mode) (a b : Nat → Inputs) (t : Nat)
    (h : a t = b t) : runStream m a t = runStream m b t := by
  simp [runStream, h]

/-- Scalar Gateway Outs have no state, startup fill, enable, or drain. Every
arbitrary event has a defined observation, even with valid=false/reset=true. -/
theorem stream_productive (m : Mode) (input : Nat → Inputs) (t : Nat) :
    ∃ out, runStream m input t = some out ∧ out.event = t :=
  ⟨_, runStream_contract m input t, rfl⟩

/-- The independent callback specification takes the maximal recognized prefix,
collects its side effects, and finds the first unrecognized name. It does not
invoke either recursive callback implementation. -/
def converterActionSpec (width name : String) : List Action :=
  match classifyConverter name with
  | some .dataI | some .dataQ => [.setWidth name width]
  | _ => []

def converterSpec (width : String) (names : List String) : CallbackResult :=
  ⟨(names.takeWhile (fun n => (classifyConverter n).isSome)).flatMap
      (converterActionSpec width),
   names.find? (fun n => (classifyConverter n).isNone)⟩

def renameActionSpec (blockName name : String) : List Action :=
  match classifyGateway name with
  | some s => [.rename name (blockName ++ "_" ++ suffix s)]
  | none => []

def callbackSpec (blockName width : String) (gateways converters : List String) : CallbackResult :=
  let renames := (gateways.takeWhile (fun n => (classifyGateway n).isSome)).flatMap
    (renameActionSpec blockName)
  match gateways.find? (fun n => (classifyGateway n).isNone) with
  | some bad => ⟨renames, some bad⟩
  | none =>
      let c := converterSpec width converters
      ⟨renames ++ c.actions, c.error⟩

theorem convertActions_contract (width : String) (names : List String) :
    convertActions width names = converterSpec width names := by
  induction names with
  | nil => rfl
  | cons name rest ih =>
      cases h : classifyConverter name with
      | none => simp [convertActions, converterSpec, List.takeWhile, List.find?, h]
      | some s =>
          cases s <;>
            simp_all [convertActions, converterSpec, converterActionSpec,
              List.takeWhile, List.find?]

theorem callback_contract (blockName width : String) (gateways converters : List String) :
    callback blockName width gateways converters =
      callbackSpec blockName width gateways converters := by
  unfold callback
  induction gateways with
  | nil => simp [gatewayActions, callbackSpec, convertActions_contract]
  | cons name rest ih =>
      cases h : classifyGateway name with
      | none => simp [gatewayActions, callbackSpec, List.takeWhile, List.find?, h]
      | some s =>
          simp only [gatewayActions, h]
          rw [ih]
          cases he : rest.find? (fun n => (classifyGateway n).isNone) <;>
            simp [callbackSpec, renameActionSpec, List.takeWhile, List.find?, h, he]

theorem canonical_callback (blockName width : String) :
    callback blockName width canonicalGateways canonicalConverters =
      ⟨[.rename (suffix .dataI) (blockName ++ "_" ++ suffix .dataI),
        .rename (suffix .dataQ) (blockName ++ "_" ++ suffix .dataQ),
        .rename (suffix .valid) (blockName ++ "_" ++ suffix .valid),
        .rename (suffix .reset) (blockName ++ "_" ++ suffix .reset),
        .setWidth (converterSuffix .dataI) width,
        .setWidth (converterSuffix .dataQ) width], none⟩ := by rfl

theorem empty_callback (blockName width : String) :
    callback blockName width [] [] = ⟨[], none⟩ := rfl

theorem gateway_error_priority (blockName width bad : String) (rest cs : List String)
    (h : classifyGateway bad = none) :
    callback blockName width (bad :: rest) cs = ⟨[], some bad⟩ := by
  simp [callback, gatewayActions, h]

theorem converter_error (width bad : String) (rest : List String)
    (h : classifyConverter bad = none) :
    convertActions width (bad :: rest) = ⟨[], some bad⟩ := by
  simp [convertActions, h]

theorem prior_actions_retained (blockName width bad : String) (rest cs : List String)
    (h : classifyGateway bad = none) :
    callback blockName width (suffix .reset :: bad :: rest) cs =
      ⟨[.rename (suffix .reset) (blockName ++ "_" ++ suffix .reset)], some bad⟩ := by
  have hr : classifyGateway (suffix .reset) = some .reset := by decide
  simp [callback, gatewayActions, hr, h]

/-- Useful-operation witnesses are parameterized by every legal mode, signed
integer payload in range, and every control combination. -/
theorem every_mode_productive (m : Mode) (r v : Bool) (n : Int)
    (hl : -((2 : Int) ^ (bits m - 1)) ≤ n)
    (hu : n < (2 : Int) ^ (bits m - 1)) :
    ∃ out, runGateway m ⟨r, v, ⟨n, 0⟩, ⟨n, 0⟩⟩ = some out ∧
      out.reset = r ∧ out.valid = v ∧
      signedDecode m out.dataI = n ∧ signedDecode m out.dataQ = n := by
  refine ⟨gatewaySpec m _, runGateway_contract m _, rfl, rfl, ?_, ?_⟩ <;>
    exact in_range_integer_exact m n hl hu

theorem negative_fraction_rounds_down :
    signedDecode .bits10 (convert .bits10 ⟨-1, 1⟩) = -1 := by decide

theorem signed_wrap_endpoints :
    signedDecode .bits10 (convert .bits10 ⟨512, 0⟩) = -512 ∧
    signedDecode .bits10 (convert .bits10 ⟨-513, 0⟩) = 511 ∧
    signedDecode .bits14 (convert .bits14 ⟨8192, 0⟩) = -8192 ∧
    signedDecode .bits14 (convert .bits14 ⟨-8193, 0⟩) = 8191 := by decide

theorem independent_lanes_witness :
    runGateway .bits10 ⟨true, false, ⟨-1, 1⟩, ⟨5, 1⟩⟩ =
      some ⟨true, false, BitVec.ofNat 10 1023, BitVec.ofNat 10 2⟩ := by decide

theorem q_converter_suffix_witness :
    classifyConverter "convert_dac1_data_q_in1" = some .dataQ ∧
    classifyConverter "convert_dac1_data_q_in" = none := by decide

theorem invalid_popup_values :
    resolveMode (-1) = none ∧ resolveMode 0 = none ∧
    resolveMode 1 = none ∧ resolveMode 16 = none := by decide

end CasperLean.RedPitayaDac

namespace CasperLean.RedPitayaDac
namespace Simulink
open Casper.Simulink

def inputs (w bp : Nat) : Ports :=
  ⟨Signal, fun | .reset | .valid => flagTy | _ => signedTy w bp, true⟩

def outputs (m : Mode) : Ports :=
  ⟨Signal, fun | .reset | .valid => flagTy | _ => signedTy (bits m), true⟩

def readPins {w bp : Nat} (x : PortFrame (inputs w bp)) : Inputs :=
  ⟨(x.data .reset).getLsbD 0, (x.data .valid).getLsbD 0,
    ⟨(x.data .dataI).toInt, bp⟩, ⟨(x.data .dataQ).toInt, bp⟩⟩

def frame (m : Mode) (pulse : Bool) (v : GatewayResult m) : PortFrame (outputs m) where
  data
    | .reset => BitVec.ofBool v.reset
    | .valid => BitVec.ofBool v.valid
    | .dataI => v.dataI
    | .dataQ => v.dataQ
  pulse := pulse

def block (m : Mode) (w bp : Nat) : SimulinkBlock (inputs w bp) (outputs m) :=
  ⟨fun x t => match runStream m (readPins ∘ x) t with
    | some obs => frame m (x obs.event).sync obs.value
    | none => ⟨fun _ => 0, false⟩⟩

theorem spec (m : Mode) (w bp : Nat) :
    Spec (block m w bp) (fun x t => frame m (x t).sync (gatewaySpec m (readPins (x t)))) := by
  intro x
  funext t
  simp only [block, runStream_contract, Function.comp_apply]

theorem sync (m : Mode) (w bp : Nat) : SyncContract (block m w bp) 0 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec m w bp x]
  rfl

end Simulink
end CasperLean.RedPitayaDac
