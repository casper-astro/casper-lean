import CasperLean.Core.Ports
import CasperLean.Blocks.WhiteGaussianNoiseModel
import CasperLean.Blocks.Tt800UprngContract
import CasperLean.Blocks.U2nContract
import CasperLean.Blocks.U2nWitnesses

namespace Casper.WhiteGaussianNoise

/-- Independent TT800 recurrence, not the generator's register execution. -/
def uniformSpecification (c : Config) (input : Nat → Input) (t : Nat) : Seed :=
  Casper.Blocks.Tt800Uprng.outputSpec c.initialSeed input t

def specificationSignal (c : Config) (input : Nat → Input) : Casper.U2n.Signal :=
  fun t => some (uniformSpecification c input t).toNat

/-- Public contract composed only from the two independently proved child
specifications. It calls neither this wrapper's execution nor either child's
machine runner or expression interpreter. All startup clocks are retained. -/
def specification (c : Config) (images : Images) (input : Nat → Input) (t : Nat) : Output :=
  Casper.U2n.specification (childConfig c) images (specificationSignal c input) t

/-- Closed register histories, with the TT800 independent recurrence driving
the child's source expressions. This does not execute a register state. -/
def referenceBanks (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    List (List (Option Nat)) :=
  Casper.U2n.registerBanks.map fun bank => List.ofFn fun i : Fin bank.2.1 =>
    if t ≤ i.val then some 0 else
      Casper.U2n.eval (childConfig c) images (specificationSignal c input)
        bank.2.2 (t - 1 - i.val)

def referenceState (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    Casper.Blocks.Tt800Uprng.State × List (List (Option Nat)) :=
  (Casper.Blocks.Tt800Uprng.referenceState c.initialSeed input t,
   referenceBanks c images input t)

theorem uniform_refinement (c : Config) (input : Nat → Input) (t : Nat) :
    uniformWord c input t = uniformSpecification c input t :=
  Casper.Blocks.Tt800Uprng.output_contract c.initialSeed input t

theorem uniform_signal_refinement (c : Config) (input : Nat → Input) :
    uniformSignal c input = specificationSignal c input := by
  funext t
  simp only [uniformSignal, specificationSignal, uniform_refinement]

theorem output_contract (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    output c images input t = specification c images input t := by
  unfold output specification
  rw [Casper.U2n.complete_contract, uniform_signal_refinement]

theorem normal_state_refinement (c : Config) (images : Images)
    (input : Nat → Input) (t : Nat) :
    Casper.U2n.machineState (childConfig c) images (uniformSignal c input) t =
      referenceBanks c images input t := by
  rw [uniform_signal_refinement]
  unfold Casper.U2n.machineState referenceBanks
  apply congrArg (fun f => Casper.U2n.registerBanks.map f)
  funext bank
  apply congrArg List.ofFn
  funext i
  exact Casper.U2n.register_history bank.2.1
    (Casper.U2n.eval (childConfig c) images (specificationSignal c input) bank.2.2) t i

theorem state_refinement (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    state c images input t = referenceState c images input t := by
  apply Prod.ext
  · exact Casper.Blocks.Tt800Uprng.state_refinement c.initialSeed input t
  · exact normal_state_refinement c images input t

theorem output_progress (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    ∃ a b, output c images input t = (some a, some b) :=
  Casper.U2n.output_progress (childConfig c) images (uniformSignal c input)
    (uniform_total c input) t

/-- Complete finite execution, every internal state at every clock, perpetual
two-word production, and exact trace length. No output, refinement, service,
nonzero runtime seed, or child-correctness hypothesis is assumed. -/
theorem complete_contract (c : Config) (images : Images) (input : Nat → Input)
    (horizon : Nat) :
    execute c images input horizon = (List.range horizon).map (specification c images input) ∧
    (∀ t, state c images input t = referenceState c images input t) ∧
    (∀ t, ∃ a b, output c images input t = (some a, some b)) ∧
    (execute c images input horizon).length = horizon := by
  refine ⟨?_, state_refinement c images input, output_progress c images input,
    execute_shape c images input horizon⟩
  unfold execute
  apply congrArg (fun f => (List.range horizon).map f)
  funext t
  exact output_contract c images input t

theorem output_metadata (c : Config) (images : Images) (input : Nat → Input)
    (t : Nat) (word : Casper.U2n.Word)
    (h : (output c images input t).1 = some word ∨
      (output c images input t).2 = some word) :
    word.width = c.logWidth + 8 ∧ word.binaryPoint = c.logBinaryPoint + 7 ∧
    word.signed = true ∧ word.raw < 2 ^ word.width :=
  Casper.U2n.public_words_fit (childConfig c) images (uniformSignal c input) t word h

def radialLookup (c : Config) (images : Images) (word : Nat) : Nat :=
  Casper.U2n.radialRaw c.logWidth images.radial (word / 2 ^ 21 % 2048)

def phaseLookup (images : Images) (word : Nat) : Nat :=
  Casper.U2n.sineRaw images.sine (word % 2048)

def cosineLookup (images : Images) (previous current : Nat) : Nat :=
  Casper.U2n.sineRaw images.sine (Casper.U2n.cosineAddress previous current)

/-- The two exact public words from the three actual contributing generator
events. Products are specified independently by integer signed decoding. -/
def productPair (c : Config) (images : Images) (radial phase low : Nat) :
    Casper.U2n.Word × Casper.U2n.Word :=
  (Casper.U2n.pack (childConfig c) (Casper.U2n.productWordSpec c.logWidth
    (radialLookup c images radial) (phaseLookup images phase)),
   Casper.U2n.pack (childConfig c) (Casper.U2n.productWordSpec c.logWidth
    (radialLookup c images radial) (cosineLookup images phase low)))

def presentPair (words : Casper.U2n.Word × Casper.U2n.Word) : Output :=
  (some words.1, some words.2)

/-- Exact filled source timing: the radial event is four clocks older than the
angular event, and cosine's low nine bits bypass one additional delay. -/
theorem filled_contract (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    output c images input (t+10) = presentPair (productPair c images
      (uniformWord c input t).toNat (uniformWord c input (t+4)).toNat
      (uniformWord c input (t+5)).toNat) := by
  unfold output
  rw [Casper.U2n.complete_contract]
  simp only [Casper.U2n.specification, Casper.U2n.filled_contract]
  rfl

theorem uniform_latency (c : Config) (input : Nat → Input) (t : Nat) :
    uniformWord c input (t+26) =
      Casper.Blocks.Tt800Uprng.temper
        (Casper.Blocks.Tt800Uprng.injectionSpec c.initialSeed input t) :=
  Casper.Blocks.Tt800Uprng.output_latency c.initialSeed input t

/-- The wrapper's fully filled values are defined at unbounded clock indices.
There is no single common random event hidden by equal payloads. -/
theorem injection_timing (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    output c images input (t+36) = presentPair (productPair c images
      (Casper.Blocks.Tt800Uprng.temper
        (Casper.Blocks.Tt800Uprng.injectionSpec c.initialSeed input t)).toNat
      (Casper.Blocks.Tt800Uprng.temper
        (Casper.Blocks.Tt800Uprng.injectionSpec c.initialSeed input (t+4))).toNat
      (Casper.Blocks.Tt800Uprng.temper
        (Casper.Blocks.Tt800Uprng.injectionSpec c.initialSeed input (t+5))).toNat) := by
  rw [show t+36 = (t+26)+10 by omega, filled_contract]
  rw [show t+26+4 = (t+4)+26 by omega,
    show t+26+5 = (t+5)+26 by omega]
  simp only [uniform_latency]

theorem product_pair_decode (c : Config) (images : Images) (r p q : Nat) :
    Casper.U2n.signedDecode (c.logWidth+8) (productPair c images r p q).1.raw =
      (radialLookup c images r : Int) * Casper.U2n.signed8 (phaseLookup images p) ∧
    Casper.U2n.signedDecode (c.logWidth+8) (productPair c images r p q).2.raw =
      (radialLookup c images r : Int) * Casper.U2n.signed8 (cosineLookup images p q) := by
  have hr : radialLookup c images r % 2 ^ c.logWidth = radialLookup c images r :=
    Nat.mod_eq_of_lt (Casper.U2n.radialRaw_lt _ _ _)
  constructor
  · change Casper.U2n.signedDecode (c.logWidth+8)
      (Casper.U2n.fullProduct c.logWidth (radialLookup c images r)
        (phaseLookup images p)) = _
    rw [Casper.U2n.fullProduct_decode, hr]
  · change Casper.U2n.signedDecode (c.logWidth+8)
      (Casper.U2n.fullProduct c.logWidth (radialLookup c images r)
        (cosineLookup images p q)) = _
    rw [Casper.U2n.fullProduct_decode, hr]

theorem product_pair_value (c : Config) (images : Images) (r p q : Nat) :
    Casper.U2n.fixedValue (c.logBinaryPoint+7)
      (Casper.U2n.signedDecode (c.logWidth+8) (productPair c images r p q).1.raw) =
      Casper.U2n.fixedValue c.logBinaryPoint (radialLookup c images r : Int) *
        Casper.U2n.fixedValue 7 (Casper.U2n.signed8 (phaseLookup images p)) ∧
    Casper.U2n.fixedValue (c.logBinaryPoint+7)
      (Casper.U2n.signedDecode (c.logWidth+8) (productPair c images r p q).2.raw) =
      Casper.U2n.fixedValue c.logBinaryPoint (radialLookup c images r : Int) *
        Casper.U2n.fixedValue 7 (Casper.U2n.signed8 (cosineLookup images p q)) := by
  have hr : radialLookup c images r % 2 ^ c.logWidth = radialLookup c images r :=
    Nat.mod_eq_of_lt (Casper.U2n.radialRaw_lt _ _ _)
  constructor
  · change Casper.U2n.fixedValue (c.logBinaryPoint+7)
      (Casper.U2n.signedDecode (c.logWidth+8)
        (Casper.U2n.fullProduct c.logWidth (radialLookup c images r)
          (phaseLookup images p))) = _
    rw [Casper.U2n.fullProduct_value, hr]
  · change Casper.U2n.fixedValue (c.logBinaryPoint+7)
      (Casper.U2n.signedDecode (c.logWidth+8)
        (Casper.U2n.fullProduct c.logWidth (radialLookup c images r)
          (cosineLookup images p q))) = _
    rw [Casper.U2n.fullProduct_value, hr]

theorem startup_zero (c : Config) (images : Images) (input : Nat → Input)
    (t : Nat) (ht : t < 10) :
    output c images input t =
      (some (Casper.U2n.pack (childConfig c) 0), some (Casper.U2n.pack (childConfig c) 0)) :=
  Casper.U2n.total_startup_zero (childConfig c) images (uniformSignal c input)
    (uniform_total c input) t ht

theorem uniform_initial_28 (c : Config) (input : Nat → Input) (t : Nat) (ht : t < 28) :
    uniformWord c input t = 0 :=
  Casper.Blocks.Tt800Uprng.output_initial_28 c.initialSeed input t ht

theorem prefix_consistent (c : Config) (images : Images) (a b : Nat → Input) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : output c images a t = output c images b t := by
  apply Casper.U2n.output_prefix
  intro k hk
  have he := Casper.Blocks.Tt800Uprng.output_prefix_consistent c.initialSeed a b k
    (fun n hn => h n (by omega))
  change some (uniformWord c a k).toNat = some (uniformWord c b k).toNat
  rw [show uniformWord c a k = uniformWord c b k from he]

theorem runtime_load (c : Config) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    (uniformState c input (t+1)).lfsr = (input t).seed ∧
    (uniformState c input (t+1)).seedEnable = true :=
  Casper.Blocks.Tt800Uprng.runtime_load c.initialSeed input t h

theorem reload_delivery (c : Config) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    uniformWord c input (t+28) = Casper.Blocks.Tt800Uprng.temper (input t).seed :=
  Casper.Blocks.Tt800Uprng.reload_delivery c.initialSeed input t h

/-- Each asserted load reaches the radial, older angular and cosine low-bit
roles at their respective output clocks, including arbitrarily held-high loads. -/
theorem runtime_seed_roles (c : Config) (input : Nat → Input) (t : Nat)
    (h : (input t).ld = true) :
    uniformWord c input ((t+38)-10) = Casper.Blocks.Tt800Uprng.temper (input t).seed ∧
    uniformWord c input ((t+34)-6) = Casper.Blocks.Tt800Uprng.temper (input t).seed ∧
    uniformWord c input ((t+33)-5) = Casper.Blocks.Tt800Uprng.temper (input t).seed := by
  simpa using And.intro (reload_delivery c input t h)
    (And.intro (reload_delivery c input t h) (reload_delivery c input t h))

theorem extender_reset_priority (c : Config) (input : Nat → Input) (t : Nat)
    (h : Casper.Blocks.Tt800Uprng.delayValue false
      (Casper.Blocks.Tt800Uprng.risingSpec input) 24 t = true) :
    (uniformState c input (t+1)).extension = false :=
  Casper.Blocks.Tt800Uprng.extender_reset_priority c.initialSeed input t h

/-- Operational tags first follow the actual TT800 pipeline and then each
source-wired u2n expression. The three old cosine occurrences are intentional
fan-out into two XOR inputs and the inverter, not three distinct new events. -/
def outputOrigins (t : Nat) : List (Option Nat) × List (Option Nat) :=
  ((Casper.U2n.origins Casper.U2n.n1 t).map (fun k =>
      (Casper.Blocks.Tt800Uprng.originRun k).u),
   (Casper.U2n.origins Casper.U2n.n2 t).map (fun k =>
      (Casper.Blocks.Tt800Uprng.originRun k).u))

theorem origin_refinement (t : Nat) :
    outputOrigins t =
      ((Casper.U2n.origins Casper.U2n.n1 t).map Casper.Blocks.Tt800Uprng.outputOrigin,
       (Casper.U2n.origins Casper.U2n.n2 t).map Casper.Blocks.Tt800Uprng.outputOrigin) := by
  simp only [outputOrigins, Casper.Blocks.Tt800Uprng.operational_origin_contract]

theorem source_event_identity (t : Nat) :
    outputOrigins (t+10) =
      ([(Casper.Blocks.Tt800Uprng.originRun t).u,
        (Casper.Blocks.Tt800Uprng.originRun (t+4)).u],
       [(Casper.Blocks.Tt800Uprng.originRun t).u,
        (Casper.Blocks.Tt800Uprng.originRun (t+4)).u,
        (Casper.Blocks.Tt800Uprng.originRun (t+4)).u,
        (Casper.Blocks.Tt800Uprng.originRun (t+4)).u,
        (Casper.Blocks.Tt800Uprng.originRun (t+5)).u]) := by
  simp only [outputOrigins, (Casper.U2n.event_identity t).1,
    (Casper.U2n.event_identity t).2, List.map_cons, List.map_nil]

theorem composition_event_identity (t : Nat) :
    outputOrigins (t+36) =
      ([some t, some (t+4)], [some t, some (t+4), some (t+4), some (t+4), some (t+5)]) := by
  rw [show t+36 = (t+26)+10 by omega, source_event_identity]
  rw [show t+26+4 = (t+4)+26 by omega,
    show t+26+5 = (t+5)+26 by omega]
  simp only [Casper.Blocks.Tt800Uprng.operational_origin_delivery]

def radialOrigin (t : Nat) : Option Nat := ((outputOrigins t).1[0]?).bind id
def angularOrigin (t : Nat) : Option Nat := ((outputOrigins t).1[1]?).bind id
def cosineLowOrigin (t : Nat) : Option Nat := ((outputOrigins t).2[4]?).bind id

/-- Every injection appears once in each applicable role at its exact offset. -/
theorem injection_role_delivery (n : Nat) :
    radialOrigin (n+36) = some n ∧ angularOrigin (n+32) = some n ∧
    cosineLowOrigin (n+31) = some n := by
  constructor
  · simp only [radialOrigin, composition_event_identity]
    rfl
  constructor
  · unfold angularOrigin
    rw [show n+32 = (n+22)+10 by omega, source_event_identity,
      show n+22+4 = n+26 by omega,
      Casper.Blocks.Tt800Uprng.operational_origin_delivery]
    rfl
  · unfold cosineLowOrigin
    rw [show n+31 = (n+21)+10 by omega, source_event_identity,
      show n+21+5 = n+26 by omega,
      Casper.Blocks.Tt800Uprng.operational_origin_delivery]
    rfl

theorem event_no_duplication (a b : Nat) :
    (a+36=b+36 ↔ a=b) ∧ (a+32=b+32 ↔ a=b) ∧ (a+31=b+31 ↔ a=b) := by omega

theorem event_order (a b : Nat) (h : a < b) :
    a+36 < b+36 ∧ a+32 < b+32 ∧ a+31 < b+31 := by omega

theorem reload_role_identity (t : Nat) :
    radialOrigin (t+38) = some (t+2) ∧ angularOrigin (t+34) = some (t+2) ∧
    cosineLowOrigin (t+33) = some (t+2) := by
  simpa [Nat.add_assoc] using injection_role_delivery (t+2)

theorem early_origins (t : Nat) (ht : t < 10) :
    radialOrigin t = none ∧ angularOrigin t = none ∧ cosineLowOrigin t = none := by
  interval_cases t <;> decide

theorem filled_role_origins (t : Nat) (ht : 10 ≤ t) :
    radialOrigin t = (Casper.Blocks.Tt800Uprng.originRun (t-10)).u ∧
    angularOrigin t = (Casper.Blocks.Tt800Uprng.originRun (t-6)).u ∧
    cosineLowOrigin t = (Casper.Blocks.Tt800Uprng.originRun (t-5)).u := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n+10 := ⟨t-10, by omega⟩
  simp [radialOrigin, angularOrigin, cosineLowOrigin, source_event_identity]

/-- Complete operational role identity, including clocks during fill. -/
theorem all_role_origins (t : Nat) :
    radialOrigin t = Casper.Blocks.Tt800Uprng.outputOrigin (t-10) ∧
    angularOrigin t = Casper.Blocks.Tt800Uprng.outputOrigin (t-6) ∧
    cosineLowOrigin t = Casper.Blocks.Tt800Uprng.outputOrigin (t-5) := by
  by_cases ht : t < 10
  · have he := early_origins t ht
    rw [he.1, he.2.1, he.2.2]
    exact ⟨(Casper.Blocks.Tt800Uprng.origin_startup _ (by omega)).symm,
      (Casper.Blocks.Tt800Uprng.origin_startup _ (by omega)).symm,
      (Casper.Blocks.Tt800Uprng.origin_startup _ (by omega)).symm⟩
  · simpa only [Casper.Blocks.Tt800Uprng.operational_origin_contract] using
      filled_role_origins t (by omega)

theorem delayed_origin_iff (d t n : Nat) :
    Casper.Blocks.Tt800Uprng.outputOrigin (t-d) = some n ↔ t = n+(d+26) := by
  constructor
  · intro h
    have ht : 26 ≤ t-d := by
      by_contra hn
      simp [Casper.Blocks.Tt800Uprng.outputOrigin, hn] at h
    have he : t-d-26 = n := by
      simpa only [Casper.Blocks.Tt800Uprng.outputOrigin, if_pos ht, Option.some.injEq] using h
    omega
  · intro h
    subst t
    rw [show n+(d+26)-d = n+26 by omega]
    exact Casper.Blocks.Tt800Uprng.origin_delivery n

/-- Exact occurrence times prove no loss and no duplicate occurrence at any
other clock, separately for every contributing role. -/
theorem role_occurrence (t n : Nat) :
    (radialOrigin t = some n ↔ t = n+36) ∧
    (angularOrigin t = some n ↔ t = n+32) ∧
    (cosineLowOrigin t = some n ↔ t = n+31) := by
  rw [(all_role_origins t).1, (all_role_origins t).2.1, (all_role_origins t).2.2]
  exact ⟨delayed_origin_iff 10 t n, delayed_origin_iff 6 t n, delayed_origin_iff 5 t n⟩

theorem operational_no_duplication (a b n : Nat) :
    (radialOrigin a = some n → radialOrigin b = some n → a=b) ∧
    (angularOrigin a = some n → angularOrigin b = some n → a=b) ∧
    (cosineLowOrigin a = some n → cosineLowOrigin b = some n → a=b) := by
  constructor
  · intro ha hb
    exact ((role_occurrence a n).1.mp ha).trans ((role_occurrence b n).1.mp hb).symm
  constructor
  · intro ha hb
    exact ((role_occurrence a n).2.1.mp ha).trans ((role_occurrence b n).2.1.mp hb).symm
  · intro ha hb
    exact ((role_occurrence a n).2.2.mp ha).trans ((role_occurrence b n).2.2.mp hb).symm

end Casper.WhiteGaussianNoise

namespace Casper.WhiteGaussianNoise
namespace Simulink
open Casper.Simulink

def inputs : Ports := Blocks.Tt800Uprng.Simulink.inputs
def outputs (c : Config) : Ports := U2n.Simulink.outputs (childConfig c)

def pins (x : Stream inputs) : Nat → Input := Blocks.Tt800Uprng.Simulink.pins x

def block (c : Config) (images : Images) : SimulinkBlock inputs (outputs c) :=
  ⟨fun x t => U2n.Simulink.frame (childConfig c) (((radialOrigin t).map (pulses x)).getD false)
    (output c images (pins x) t)⟩

theorem spec (c : Config) (images : Images) :
    Spec (block c images) (fun x t =>
      U2n.Simulink.frame (childConfig c) (shift 36 false (pulses x) t)
        (specification c images (pins x) t)) := by
  intro x
  funext t
  have he := congrArg (fun ys : List Output => ys[t]?)
    (complete_contract c images (pins x) (t + 1)).1
  simp [execute] at he
  have ht : radialOrigin t = if 36 ≤ t then some (t - 36) else none := by
    rw [(all_role_origins t).1]
    unfold Blocks.Tt800Uprng.outputOrigin
    repeat (first | split | rfl | omega)
  simp only [block, he, ht, shift]
  split <;> rfl

/-- Radial origin follows TT800 injection through both pipelines. -/
theorem sync (c : Config) (images : Images) : SyncContract (block c images) 36 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec c images x]
  funext t
  exact Bool.true_and _

end Simulink
end Casper.WhiteGaussianNoise
