import CasperLean.Blocks.LoOscContract

/-!
# Productive and distinguishing witnesses for the represented `lo_osc` family

The image witnesses are deliberately simple resolved ROM contents, not claims
about vendor sine coefficients. They expose request identity, ordering, port
routing, reset priority, pipeline persistence, and latency independently of
the numerical reference policies.
-/

namespace Casper.Blocks.LoOscFamily

/-- A legal resolved ROM image exists for every represented word width. -/
def zeroImages (c : Config) : Images c :=
  fun _ _ => ⟨0, Nat.pow_pos (by decide)⟩

/-- Address-coded words are defined for all widths using ordinary modular
encoding. If the output word has sufficient capacity, no address bits are lost. -/
def identifyingImages (c : Config) : Images c :=
  fun _ address =>
    ⟨address.val % (2 ^ c.bitWidth), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem identifyingImages_value (c : Config) (w : SincosFamily.Waveform)
    (address : Fin (2 ^ c.width)) :
    (identifyingImages c w address).val = address.val % (2 ^ c.bitWidth) := rfl

theorem identifyingImages_preserve_address (c : Config)
    (capacity : 2 ^ c.width ≤ 2 ^ c.bitWidth) (w : SincosFamily.Waveform)
    (address : Fin (2 ^ c.width)) :
    (identifyingImages c w address).val = address.val := by
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le address.isLt capacity)

theorem identifyingImages_distinguish (c : Config)
    (capacity : 2 ^ c.width ≤ 2 ^ c.bitWidth) (w : SincosFamily.Waveform)
    (a b : Fin (2 ^ c.width)) (different : a ≠ b) :
    identifyingImages c w a ≠ identifyingImages c w b := by
  intro equal
  apply different
  apply Fin.ext
  have values := congrArg Fin.val equal
  simpa only [identifyingImages_preserve_address c capacity] using values

/-- No image or reset hypothesis is necessary for clock-by-clock production. -/
theorem productive_family_witness (c : Config) (reset : Reset) :
    ∃ images : Images c, ∀ w t, ∃ token,
      outputAt (generate c images) (portInputs reset) (waveformPort w) t = some token := by
  exact ⟨zeroImages c, always_produces c (zeroImages c) reset⟩

/-- Even constant ROM values cannot conceal loss or duplication: two equal
payloads are delivered with distinct consecutive request identities. -/
theorem identical_payload_distinct_requests (c : Config) (reset : Reset)
    (w : SincosFamily.Waveform) (request : Nat) :
    outputAt (generate c (zeroImages c)) (portInputs reset) (waveformPort w)
      (request + c.latency) = some ⟨.data (word c 0), some request⟩ ∧
    outputAt (generate c (zeroImages c)) (portInputs reset) (waveformPort w)
      (request + 1 + c.latency) = some ⟨.data (word c 0), some (request + 1)⟩ ∧
    (some request : Option Nat) ≠ some (request + 1) := by
  constructor
  · simpa only [sampleSpec, zeroImages] using
      delivery c (zeroImages c) reset w request
  · constructor
    · simpa only [sampleSpec, zeroImages] using
        delivery c (zeroImages c) reset w (request + 1)
    · intro h
      have heq := Option.some.inj h
      omega

/-- Concrete positive-size family spanning every natural latency. -/
def witnessConfig (delay : Nat) : Config where
  bitWidth := 4
  width := 3
  latency := delay
  start := 1
  step := 1
  width_pos := by decide
  bitWidth_pos := by decide

/-- Distinct output ranges expose a plausible sine/cosine port swap:
the first ROM contains 0..7 and the second contains 8..15. -/
def witnessImages (delay : Nat) : Images (witnessConfig delay)
  | .sine, address => ⟨address.val, by
      have h : address.val < 8 := address.isLt
      change address.val < 16
      omega⟩
  | .cosine, address => ⟨address.val + 8, by
      have h : address.val < 8 := address.isLt
      change address.val + 8 < 16
      omega⟩

/-- Exactly one synchronous reset, sampled at edge 1. -/
def witnessReset (t : Nat) : Bool := t == 1

theorem witness_request_addresses :
    (specAddress 3 1 1 witnessReset 0).val = 1 ∧
    (specAddress 3 1 1 witnessReset 1).val = 2 ∧
    (specAddress 3 1 1 witnessReset 2).val = 1 := by
  decide

/-- Reset at edge 1 cannot flush either request 0 or request 1. Its newly
loaded start phase is request 2, delivered at clock 4 for latency two. -/
theorem reset_inflight_witness :
    outputAt (generate (witnessConfig 2) (witnessImages 2))
      (portInputs witnessReset) 1 2 =
      some ⟨.data (word (witnessConfig 2) 1), some 0⟩ ∧
    outputAt (generate (witnessConfig 2) (witnessImages 2))
      (portInputs witnessReset) 1 3 =
      some ⟨.data (word (witnessConfig 2) 2), some 1⟩ ∧
    outputAt (generate (witnessConfig 2) (witnessImages 2))
      (portInputs witnessReset) 1 4 =
      some ⟨.data (word (witnessConfig 2) 1), some 2⟩ := by
  exact ⟨delivery (witnessConfig 2) (witnessImages 2) witnessReset .sine 0,
    delivery (witnessConfig 2) (witnessImages 2) witnessReset .sine 1,
    delivery (witnessConfig 2) (witnessImages 2) witnessReset .sine 2⟩

/-- The two scalar output labels carry their own ROM words, simultaneously. -/
theorem scalar_output_order_witness :
    outputAt (generate (witnessConfig 2) (witnessImages 2))
      (portInputs witnessReset) 1 2 =
      some ⟨.data (word (witnessConfig 2) 1), some 0⟩ ∧
    outputAt (generate (witnessConfig 2) (witnessImages 2))
      (portInputs witnessReset) 2 2 =
      some ⟨.data (word (witnessConfig 2) 9), some 0⟩ ∧
    word (witnessConfig 2) 1 ≠ word (witnessConfig 2) 9 := by
  refine ⟨delivery (witnessConfig 2) (witnessImages 2) witnessReset .sine 0,
    delivery (witnessConfig 2) (witnessImages 2) witnessReset .cosine 0, ?_⟩
  decide

theorem first_delivery_all_latencies (delay : Nat) (reset : Reset) :
    outputAt (generate (witnessConfig delay) (witnessImages delay))
      (portInputs reset) 1 delay =
      some ⟨.data (word (witnessConfig delay) 1), some 0⟩ := by
  simpa [witnessConfig, waveformPort, sampleSpec, witnessImages,
    specAddress, phaseSpec, age, modulus] using
    delivery (witnessConfig delay) (witnessImages delay) reset .sine 0

theorem zero_latency_witness (reset : Reset) :
    outputAt (generate (witnessConfig 0) (witnessImages 0))
      (portInputs reset) 1 0 =
      some ⟨.data (word (witnessConfig 0) 1), some 0⟩ :=
  first_delivery_all_latencies 0 reset

theorem one_latency_witness (reset : Reset) :
    outputAt (generate (witnessConfig 1) (witnessImages 1))
      (portInputs reset) 1 0 =
      some ⟨.data (word (witnessConfig 1) 0), none⟩ ∧
    outputAt (generate (witnessConfig 1) (witnessImages 1))
      (portInputs reset) 1 1 =
      some ⟨.data (word (witnessConfig 1) 1), some 0⟩ := by
  exact ⟨startup (witnessConfig 1) (witnessImages 1) reset .sine 0 (by decide),
    first_delivery_all_latencies 1 reset⟩

theorem larger_latency_witness (extra : Nat) (reset : Reset) :
    outputAt (generate (witnessConfig (extra + 2)) (witnessImages (extra + 2)))
      (portInputs reset) 1 1 =
      some ⟨.data (word (witnessConfig (extra + 2)) 0), none⟩ ∧
    outputAt (generate (witnessConfig (extra + 2)) (witnessImages (extra + 2)))
      (portInputs reset) 1 (extra + 2) =
      some ⟨.data (word (witnessConfig (extra + 2)) 1), some 0⟩ := by
  refine ⟨startup (witnessConfig (extra + 2)) (witnessImages (extra + 2)) reset
    .sine 1 ?_, first_delivery_all_latencies (extra + 2) reset⟩
  change 1 < extra + 2
  omega

/-- All four small original integer widths that resolve to positive effective
widths: -1, 0, 1, 2. Their actual transformed starts/steps remain explicit. -/
theorem low_width_productive_witness (bits originalWidth start step latency : Int)
    (hb : 0 < bits) (hlow : -1 ≤ originalWidth) (hhigh : originalWidth ≤ 2)
    (hl : 0 ≤ latency) :
    ∃ c, resolve ⟨bits, originalWidth, start, step, latency⟩ = .running c ∧
      c.width = (originalWidth + 2).toNat ∧ c.start = start * 4 ∧ c.step = step * 4 ∧
      ∀ reset w t, ∃ token,
        outputAt (generate c (zeroImages c)) (portInputs reset) (waveformPort w) t =
          some token := by
  let raw : RawConfig := ⟨bits, originalWidth, start, step, latency⟩
  have hs : raw.counterWidth < 3 := by change originalWidth < 3; omega
  have hd : WordDomain raw := by
    refine ⟨hb, ?_, hl⟩
    rw [effectiveWidth_low raw hs]
    change 0 < originalWidth + 2
    omega
  refine ⟨resolvedConfig raw hd, resolve_valid raw hd, ?_, ?_, ?_, ?_⟩
  · change (effectiveWidth raw).toNat = (originalWidth + 2).toNat
    rw [effectiveWidth_low raw hs]
  · change effectiveStart raw = start * 4
    rw [effectiveStart_low raw hs]
  · change effectiveStep raw = step * 4
    rw [effectiveStep_low raw hs]
  · intro reset w t
    exact always_produces _ _ reset w t

theorem low_width_classes (originalWidth : Int)
    (hlow : -1 ≤ originalWidth) (hhigh : originalWidth ≤ 2) :
    originalWidth = -1 ∨ originalWidth = 0 ∨ originalWidth = 1 ∨ originalWidth = 2 := by
  omega

/-- Every represented raw configuration has a concrete productive image;
this includes the entire unchanged-width branch with arbitrary signed steps. -/
theorem raw_productive_witness (raw : RawConfig) (h : WordDomain raw) :
    ∃ c, resolve raw = .running c ∧ ∀ reset w t, ∃ token,
      outputAt (generate c (zeroImages c)) (portInputs reset) (waveformPort w) t = some token := by
  refine ⟨resolvedConfig raw h, resolve_valid raw h, ?_⟩
  intro reset w t
  exact always_produces _ _ reset w t

/-- Principal resolver-to-execution theorem: the source-order raw adapter's
actual widths, latency, start, and step accompany the entire executable public
contract. There is no premise asserting any child output or refinement. -/
theorem resolve_executable_contract (raw : RawConfig) (c : Config)
    (hresolve : resolve raw = .running c) (images : Images c) (reset : Reset) :
    WordDomain raw ∧ c.bitWidth = raw.bitWidth.toNat ∧
    c.width = (effectiveWidth raw).toNat ∧ c.latency = raw.latency.toNat ∧
    c.start = effectiveStart raw ∧ c.step = effectiveStep raw ∧
    (∀ port t, outputAt (generate c images) (portInputs reset) port t =
      publicSpec c images reset port t) ∧
    (∀ T, run (generate c images) (portInputs reset) T = specRun c images reset T) ∧
    (∀ w request, outputAt (generate c images) (portInputs reset) (waveformPort w)
      (request + c.latency) = some (sampleSpec c images reset w request)) ∧
    (∀ w request t,
      SincosFamily.originOf (outputAt (generate c images) (portInputs reset) (waveformPort w) t) =
        some request ↔ t = request + c.latency) ∧
    (∀ w t, ∃ token, outputAt (generate c images) (portInputs reset) (waveformPort w) t =
      some token) := by
  obtain ⟨hd, hb, hw, hl, hs, hi⟩ := resolve_running_fields raw c hresolve
  exact ⟨hd, hb, hw, hl, hs, hi, complete_contract c images reset⟩

/-- Empty raw width has the successful empty circuit contract, irrespective
of the other raw scalar values and the supplied history. -/
theorem resolve_empty_executable_contract (raw : RawConfig) (hz : raw.bitWidth = 0)
    (ins : PublicInputs) :
    resolve raw = .empty ∧
    (∀ port t, outputAt emptyCircuit ins port t = none) ∧
    (∀ T, run emptyCircuit ins T = []) ∧
    emptyCircuit.lookup.inputPorts = [] ∧ emptyCircuit.lookup.paths = [] ∧
    emptyCircuit.outputNames = [] := by
  exact ⟨resolve_empty_priority raw hz, empty_complete_contract ins⟩

end Casper.Blocks.LoOscFamily
