import CasperLean.Core.Ports
import CasperLean.Blocks.DelayBramProgStructure
import CasperLean.Blocks.DelayBramProgHistory

namespace Casper.DelayBramProg

/-! Finite storage, public payload interpretation, and distinguishing witnesses. -/

/-- Complete observable and state contract for the actual drawn-graph interpreter.
All quantifiers are universal: no stable command, fixed payload, service condition,
or presumed child behavior is needed for this safety/state result. -/
theorem complete_contract (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) :
    circuitOutput (draw p) zero seed control data t =
      valueOf zero data (outputOrigin p seed control t) ∧
    (executeCircuit (draw p) zero seed control data t).address =
      addressAt p seed control t ∧
    (executeCircuit (draw p) zero seed control data t).first =
      (if t = 0 then seed.first else adjusted p (control (t - 1))) ∧
    (executeCircuit (draw p) zero seed control data t).second =
      limitAt p seed control t ∧
    (∀ a, (executeCircuit (draw p) zero seed control data t).memory a =
      valueOf zero data (lastVisit (addressAt p seed control) t a)) ∧
    (∀ j, (executeCircuit (draw p) zero seed control data t).pipeline j =
      if j < t then readSpec p zero seed control data (t - (j + 1)) else zero) := by
  simp only [executeCircuit_draw]
  exact ⟨circuit_contract p zero seed control data t,
    execute_address p zero seed control data t,
    execute_first p zero seed control data t,
    execute_second p zero seed control data t,
    execute_memory p zero seed control data t,
    execute_pipeline p zero seed control data t⟩

theorem public_output_count (g : Circuit) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (horizon : Nat) :
    (runCircuit g zero seed control data horizon).length = horizon := by
  simp [runCircuit]

def steadyDelay (p : Config) (c : Control) : Nat := adjusted p c + 1 + p.bramLatency

theorem steady_delay_bounds (p : Config) (c : Control) :
    p.bramLatency + 1 ≤ steadyDelay p c ∧ steadyDelay p c ≤ p.bramLatency + depth p := by
  have := adjusted_lt p c
  unfold steadyDelay
  omega

/-- Functional memories are finite circuit stores up to this observational relation:
only `depth` cells and `bramLatency` output registers can affect execution. -/
structure StorageEquivalent (p : Config) (s r : State α) : Prop where
  address : s.address = r.address
  first : s.first = r.first
  second : s.second = r.second
  memory : ∀ a, a < depth p → s.memory a = r.memory a
  pipeline : ∀ j, j < p.bramLatency → s.pipeline j = r.pipeline j

theorem step_finite_storage (p : Config) (c : Control) (x : α) (s r : State α)
    (h : StorageEquivalent p s r) :
    StorageEquivalent p (step p c x s) (step p c x r) := by
  constructor
  · simp only [step, h.address, h.second]
  · rfl
  · exact h.first
  · intro a ha
    simp only [step, h.address]
    split
    · rfl
    · exact h.memory a ha
  · intro j hj
    simp only [step, h.address]
    split
    · exact h.memory _ (Nat.mod_lt _ (depth_pos p))
    · exact h.pipeline _ (by omega)

theorem observe_finite_storage (p : Config) (s r : State α)
    (h : StorageEquivalent p s r) : observe p s = observe p r := by
  unfold observe
  split
  · rw [h.address]
    exact h.memory _ (Nat.mod_lt _ (depth_pos p))
  · exact h.pipeline _ (by omega)

/-- A public value has its exact input identity; any decoder or metadata projection
therefore sees exactly the original word. This includes bit vectors of arbitrary
width, signed/binary-point interpretations, and externally packed real/complex data. -/
theorem public_payload_exact (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t s : Nat)
    (h : outputOrigin p seed control t = some s) :
    circuitOutput (draw p) zero seed control data t = data s := by
  rw [circuit_contract]
  simp [contractOutput, h, valueOf]

/-- The two-clock subtractor supplies exactly the unsigned terminal in the RST.
The Constant must be able to represent the offset. The input itself can be wider. -/
theorem documented_terminal (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat) (d : Int)
    (fits : p.bramLatency + 1 < 2 ^ p.maxDelay) (command : control t = Control.ofInt d) :
    (executeCircuit (draw p) zero seed control data (t + 2)).second =
      ((d - ((p.bramLatency + 1 : Nat) : Int)) % (2 ^ p.maxDelay : Nat)).toNat := by
  rw [executeCircuit_draw, controls_two_cycles, command, adjusted_ofInt, constantValue_exact p fits]
  rfl

/-- The inherited input may exceed W bits. The upper endpoint L+D still
gives the requested delay since the terminal is then D-1. -/
theorem steady_delay_intended (p : Config) (d : Nat)
    (representable : p.bramLatency + 1 < depth p)
    (lower : p.bramLatency + 1 ≤ d) (upper : d ≤ p.bramLatency + depth p) :
    adjusted p (Control.ofInt d) = d - (p.bramLatency + 1) ∧
    steadyDelay p (Control.ofInt d) = d := by
  unfold steadyDelay
  rw [adjusted_ofInt, constantValue_exact p representable]
  have hn : (0 : Int) ≤ (d : Int) - ((p.bramLatency + 1 : Nat) : Int) := by omega
  have hb : (d : Int) - ((p.bramLatency + 1 : Nat) : Int) < (depth p : Int) := by omega
  rw [Int.emod_eq_of_lt hn hb]
  omega

/-- Below the minimum, the counter uses the wrapped terminal. The total
delay includes one extra traversal even for a zero command. -/
theorem steady_delay_underflow (p : Config) (d : Nat)
    (representable : p.bramLatency + 1 < depth p) (underflow : d ≤ p.bramLatency) :
    adjusted p (Control.ofInt d) = d + depth p - (p.bramLatency + 1) ∧
    steadyDelay p (Control.ofInt d) = d + 2 ^ p.maxDelay := by
  change _ ∧ steadyDelay p (Control.ofInt d) = d + depth p
  unfold steadyDelay
  rw [adjusted_ofInt, constantValue_exact p representable]
  have hn : (0 : Int) ≤ (d : Int) - ((p.bramLatency + 1 : Nat) : Int) + (depth p : Int) := by
    omega
  have hb : (d : Int) - ((p.bramLatency + 1 : Nat) : Int) + (depth p : Int) < (depth p : Int) := by
    omega
  rw [← Int.add_emod_right ((d : Int) - ((p.bramLatency + 1 : Nat) : Int)) (depth p : Int),
    Int.emod_eq_of_lt hn hb]
  omega

theorem requested_delay_iff (p : Config) (d : Nat) (fits : p.bramLatency + 1 < depth p) :
    steadyDelay p (Control.ofInt d) = d ↔
      p.bramLatency + 1 ≤ d ∧ d ≤ p.bramLatency + depth p := by
  constructor
  · intro h
    simpa only [h] using steady_delay_bounds p (Control.ofInt d)
  · exact fun h => (steady_delay_intended p d fits h.1 h.2).2

theorem documented_minimum (p : Config) (fits : p.bramLatency + 1 < depth p) :
    steadyDelay p (Control.ofInt (p.bramLatency + 1 : Nat)) = p.bramLatency + 1 ∧
    ∀ d : Nat, d < p.bramLatency + 1 →
      steadyDelay p (Control.ofInt d) = d + 2 ^ p.maxDelay ∧
      d < steadyDelay p (Control.ofInt d) := by
  refine ⟨(requested_delay_iff p _ fits).mpr ⟨(Nat.le_refl _), by omega⟩, ?_⟩
  intro d short
  exact ⟨(steady_delay_underflow p d fits (by omega)).2,
    Nat.lt_of_lt_of_le short (steady_delay_bounds p _).1⟩

/-- Local arithmetic for a bank that supplies an already offset command. -/
theorem bank_offset (p : Config) (n : Nat) (fits : p.bramLatency + 1 < depth p)
    (size : n < depth p) :
    adjusted p (Control.ofInt (n + (p.bramLatency + 1) : Nat)) = n ∧
    steadyDelay p (Control.ofInt (n + (p.bramLatency + 1) : Nat)) =
      n + (p.bramLatency + 1) := by
  simpa only [Nat.add_sub_cancel] using
    steady_delay_intended p (n + (p.bramLatency + 1)) fits (by omega) (by omega)

/-- Independent of the old phase, the first update with a settled terminal
places the counter in [0,h]. Subsequent steps traverse this ring. -/
theorem settled_address (p : Config) (seed : Seed) (control : Nat → Control)
    (start h : Nat) (stable : ∀ t, start ≤ t → adjusted p (control t) = h) (n : Nat) :
    addressAt p seed control (start + 3 + n) =
      (addressAt p seed control (start + 3) + n) % (h + 1) := by
  have bound : h < depth p := by
    rw [← stable start (Nat.le_refl _)]
    exact adjusted_lt _ _
  have next (t : Nat) (ht : start + 2 ≤ t) :
      addressAt p seed control (t + 1) =
        if h ≤ addressAt p seed control t then 0
        else addressAt p seed control t + 1 := by
    have ht' : limitAt p seed control t = h := by
      have he : t = (t - 2) + 2 := by omega
      rw [he, limitAt, stable _ (by omega)]
    rw [addressAt, ht']
    split
    · rfl
    · exact Nat.mod_eq_of_lt (by omega)
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    apply (Nat.mod_eq_of_lt _).symm
    rw [next (start + 2) (Nat.le_refl _)]
    split <;> omega
  | succ n ih =>
    rw [← Nat.add_assoc, next _ (by omega), ih, ← Nat.add_assoc,
      ← Nat.mod_add_mod _ (h + 1) 1]
    have := Nat.mod_lt (addressAt p seed control (start + 3) + n) (by omega : 0 < h + 1)
    split
    · rw [show (addressAt p seed control (start + 3) + n) % (h + 1) = h by omega,
        Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Arbitrary earlier commands and startup seeds. After two subtractor
clocks and one update, each new write returns on the very next traversal. -/
theorem settled_delivery (p : Config) (zero : α) (seed : Seed) (control : Nat → Control)
    (data : Nat → α) (start : Nat) (c : Control)
    (stable : ∀ t, start ≤ t → control t = c) (s : Nat) (active : start + 3 ≤ s) :
    outputOrigin p seed control (s + steadyDelay p c) = some s ∧
    circuitOutput (draw p) zero seed control data (s + steadyDelay p c) = data s := by
  let period := adjusted p c + 1
  let a := addressAt p seed control (start + 3)
  have cycle (t : Nat) (ht : start + 3 ≤ t) :
      addressAt p seed control t = (a + (t - (start + 3))) % period := by
    have eq := settled_address p seed control start (adjusted p c)
      (fun u hu => by rw [stable u hu]) (t - (start + 3))
    rw [Nat.add_sub_of_le ht] at eq
    exact eq
  have tag : outputOrigin p seed control (s + steadyDelay p c) = some s := by
    change outputOrigin p seed control (s + (period + p.bramLatency)) = some s
    rw [← Nat.add_assoc, outputOrigin_at_read, origin_iff_nextVisit]
    refine ⟨by unfold period; omega, ?_, ?_⟩
    · rw [cycle _ (by omega), cycle s active,
        show a + (s + period - (start + 3)) = a + (s - (start + 3)) + period by omega,
        Nat.add_mod_right]
    · intro u hsu hu
      rw [cycle u (by omega), cycle s active]
      exact residue_ne_between period _ _ (by omega) (by omega)
  exact ⟨tag, public_payload_exact p zero seed control data _ s tag⟩

/-- With zero seeds, delivery already holds for the write at clock two.
Both the event identity and the public data are determined. -/
theorem constant_command_delivery (p : Config) (zero : α) (data : Nat → α)
    (c : Control) (s : Nat) (hs : 2 ≤ s) :
    outputOrigin p ⟨0, 0⟩ (fun _ => c) (s + steadyDelay p c) = some s ∧
    circuitOutput (draw p) zero ⟨0, 0⟩ (fun _ => c) data (s + steadyDelay p c) = data s := by
  have h := constant_threshold_delivery p (fun _ => c) (adjusted p c) s (fun _ => rfl) hs
  have tag : outputOrigin p ⟨0, 0⟩ (fun _ => c) (s + steadyDelay p c) = some s := by
    simpa [steadyDelay, Nat.add_assoc] using h
  exact ⟨tag, public_payload_exact _ _ _ _ _ _ _ tag⟩

/-- CASPER-118 at the public output, including every W-bit natural command. -/
theorem documented_delivery (p : Config) (zero : α) (seed : Seed) (control : Nat → Control)
    (data : Nat → α) (start d : Nat) (fits : p.bramLatency + 1 < depth p)
    (upper : d ≤ p.bramLatency + depth p)
    (stable : ∀ t, start ≤ t → control t = Control.ofInt d)
    (s : Nat) (active : start + 3 ≤ s) :
    let delay := if d < p.bramLatency + 1 then d + 2 ^ p.maxDelay else d
    outputOrigin p seed control (s + delay) = some s ∧
    circuitOutput (draw p) zero seed control data (s + delay) = data s := by
  have h := settled_delivery p zero seed control data start (Control.ofInt d) stable s active
  dsimp only
  split
  · rwa [show _ = d + 2 ^ p.maxDelay from (steady_delay_underflow p d fits (by omega)).2] at h
  · rwa [(steady_delay_intended p d fits (by omega) upper).2] at h

theorem documented_examples :
    libraryDefaults = ⟨7, 4⟩ ∧ depth libraryDefaults = 128 ∧
    adjusted libraryDefaults (Control.ofInt 1) = 124 ∧
    steadyDelay libraryDefaults (Control.ofInt 1) = 129 ∧
    adjusted libraryDefaults (Control.ofInt 5) = 0 ∧
    steadyDelay libraryDefaults (Control.ofInt 5) = 5 := by decide

theorem saturated_delay_example :
    steadyDelay ⟨2, 7⟩ (Control.ofInt 0) = 9 := by decide

theorem public_decoding_exact (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (decode : α → β) (t s : Nat)
    (h : outputOrigin p seed control t = some s) :
    decode (circuitOutput (draw p) zero seed control data t) = decode (data s) := by
  rw [public_payload_exact p zero seed control data t s h]

theorem public_initialization (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (t : Nat)
    (h : t ≤ p.bramLatency) : circuitOutput (draw p) zero seed control data t = zero := by
  rw [circuit_contract]
  by_cases ht : t < p.bramLatency
  · simp [contractOutput, outputOrigin, ht, valueOf]
  · have he : t = p.bramLatency := by omega
    subst t
    simp [contractOutput, outputOrigin, origin, lastVisit, valueOf]

theorem public_delivery (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (s t : Nat)
    (h : NextVisit (addressAt p seed control) s t) :
    circuitOutput (draw p) zero seed control data (t + p.bramLatency) = data s := by
  apply public_payload_exact p zero seed control data (t + p.bramLatency) s
  rw [outputOrigin_at_read]
  exact (origin_iff_nextVisit _ t s).mpr h

theorem public_productive_witness (p : Config) (zero : α) (data : Nat → α) (s : Nat) :
    circuitOutput (draw p) zero ⟨0, 0⟩
      (fun _ => Control.ofInt (constantValue p)) data (s + 1 + p.bramLatency) = data s := by
  rw [circuit_contract, ← model_contract]
  exact productive_witness p zero data s

/-- Unknown startup control registers do not prevent useful operation: commanding
the represented offset drains them and forces address zero from sample three. -/
theorem productive_address_any_seed (p : Config) (seed : Seed) (t : Nat) :
    addressAt p seed (fun _ => Control.ofInt (constantValue p)) (t + 3) = 0 := by
  change (if limitAt p seed (fun _ => Control.ofInt (constantValue p)) (t + 2) ≤
      addressAt p seed (fun _ => Control.ofInt (constantValue p)) (t + 2) then 0
    else (addressAt p seed (fun _ => Control.ofInt (constantValue p)) (t + 2) + 1) % depth p) = 0
  simp [limitAt, adjusted_ofInt]

theorem public_productive_any_seed (p : Config) (zero : α) (seed : Seed)
    (data : Nat → α) (s : Nat) (hs : 3 ≤ s) :
    circuitOutput (draw p) zero seed (fun _ => Control.ofInt (constantValue p))
      data (s + 1 + p.bramLatency) = data s := by
  apply public_payload_exact p zero seed _ data _ s
  rw [outputOrigin_at_read]
  have ha := productive_address_any_seed p seed (s - 3)
  have hb := productive_address_any_seed p seed (s + 1 - 3)
  rw [Nat.sub_add_cancel hs] at ha
  rw [Nat.sub_add_cancel (show 3 ≤ s + 1 by omega)] at hb
  simp [origin, lastVisit, ha, hb]

theorem public_numerical_error_zero (p : Config) (zero : α) (seed : Seed)
    (control : Nat → Control) (data : Nat → α) (decode : α → Int) (t s : Nat)
    (h : outputOrigin p seed control t = some s) :
    decode (circuitOutput (draw p) zero seed control data t) - decode (data s) = 0 := by
  rw [public_decoding_exact p zero seed control data decode t s h]
  omega

def retuneConfig : Config := ⟨2, 1⟩
def retuneSeed : Seed := ⟨0, 0⟩

def reorderControl (t : Nat) : Control :=
  Control.ofInt (if t = 0 ∨ t = 3 then 3 else 2)

def strandControl (t : Nat) : Control :=
  Control.ofInt (if t = 0 then 3 else 2)

/-- Both counterexample commands are in the two-bit unsigned range and are at
least latency+1; loss/reordering is not caused by malformed control values. -/
theorem retune_commands_in_range (t : Nat) :
    (integerPart (reorderControl t) = 2 ∨ integerPart (reorderControl t) = 3) ∧
    (integerPart (strandControl t) = 2 ∨ integerPart (strandControl t) = 3) := by
  constructor
  · by_cases h : t = 0 ∨ t = 3 <;> simp [reorderControl, h, integerPart, Control.ofInt]
  · by_cases h : t = 0 <;> simp [strandControl, h, integerPart, Control.ofInt]

/-- Distinct event identities, regardless of whether the payloads happen to agree. -/
theorem retuning_reorders_events :
    outputOrigin retuneConfig retuneSeed reorderControl 6 = some 4 ∧
    outputOrigin retuneConfig retuneSeed reorderControl 7 = some 3 := by
  decide

theorem retuning_reorders_values (data : Nat → α) (zero : α) :
    circuitOutput (draw retuneConfig) zero retuneSeed reorderControl data 6 = data 4 ∧
    circuitOutput (draw retuneConfig) zero retuneSeed reorderControl data 7 = data 3 := by
  exact ⟨public_payload_exact _ _ _ _ _ _ _ retuning_reorders_events.1,
    public_payload_exact _ _ _ _ _ _ _ retuning_reorders_events.2⟩

theorem strand_address_three : addressAt retuneConfig retuneSeed strandControl 3 = 1 := by
  decide

theorem strand_addresses_after_four (n : Nat) :
    addressAt retuneConfig retuneSeed strandControl (n + 4) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hl : limitAt retuneConfig retuneSeed strandControl (n + 4) = 0 := by
      change adjusted retuneConfig (strandControl (n + 2)) = 0
      simp [strandControl, adjusted_ofInt,
        retuneConfig, constantValue, depth]
    change (if limitAt retuneConfig retuneSeed strandControl (n + 4) ≤
        addressAt retuneConfig retuneSeed strandControl (n + 4) then 0
      else (addressAt retuneConfig retuneSeed strandControl (n + 4) + 1) %
        depth retuneConfig) = 0
    simp [hl, ih]

/-- A legal command change can permanently strand an input, even though clocks
and writes continue forever. No unconditional no-loss theorem is valid. -/
theorem retuning_can_strand_forever (t : Nat) :
    outputOrigin retuneConfig retuneSeed strandControl t ≠ some 3 := by
  intro h
  have hb := output_origin_bound retuneConfig retuneSeed strandControl t 3 h
  have ht : ¬t < retuneConfig.bramLatency := by
    simp only [retuneConfig] at hb ⊢
    omega
  have ho : origin (addressAt retuneConfig retuneSeed strandControl)
      (t - retuneConfig.bramLatency) = some 3 := by
    simpa [outputOrigin, ht] using h
  have ha := origin_same_address _ _ _ ho
  have hge : 4 ≤ t - retuneConfig.bramLatency := by
    simp only [retuneConfig] at hb ⊢
    omega
  have hz := strand_addresses_after_four (t - retuneConfig.bramLatency - 4)
  rw [Nat.sub_add_cancel hge] at hz
  rw [strand_address_three, hz] at ha
  omega

theorem width_zero_boundary :
    depth ⟨0, 0⟩ = 1 ∧ constantValue ⟨0, 0⟩ = 0 ∧
    adjusted ⟨0, 0⟩ (Control.ofInt (-97)) = 0 := by decide

theorem saturated_constant_boundary :
    constantValue ⟨2, 7⟩ = 3 ∧ adjusted ⟨2, 7⟩ (Control.ofInt 3) = 0 := by decide

theorem signed_fractional_control_boundary :
    integerPart ⟨-1, 1⟩ = -1 ∧
    adjusted ⟨2, 1⟩ ⟨-1, 1⟩ = 1 ∧
    adjusted ⟨2, 1⟩ ⟨5, 1⟩ = 0 := by decide

/-- A zero requested delay is wrapped, not treated as a bypass. -/
theorem zero_command_not_bypass :
    adjusted retuneConfig (Control.ofInt 0) = 2 ∧
    outputOrigin retuneConfig retuneSeed (fun _ => Control.ofInt 0) 6 = some 2 := by decide

/-- Startup is visibly distinct from steady delay when the ring has >1 cell. -/
theorem startup_is_not_steady_delay :
    outputOrigin retuneConfig retuneSeed (fun _ => Control.ofInt 3) 2 = some 0 ∧
    outputOrigin retuneConfig retuneSeed (fun _ => Control.ofInt 3) 3 = some 1 ∧
    outputOrigin retuneConfig retuneSeed (fun _ => Control.ofInt 3) 5 = some 2 := by decide

/-- Full formula, including out-of-range offsets and signed dyadic inputs. -/
theorem steady_delay_exact (p : Config) (c : Control) :
    steadyDelay p c = ((c.numerator / (2 ^ c.fractionalBits : Nat) -
      (min (p.bramLatency + 1) (2 ^ p.maxDelay - 1) : Nat)) %
        (2 ^ p.maxDelay : Nat)).toNat + 1 + p.bramLatency := rfl

/-- Increasing the command can select an unwritten cell between real
returns. The inserted word is the initialized value, with no input tag. -/
def growControl (t : Nat) : Control := Control.ofInt (if t < 2 then 2 else 3)

theorem retuning_inserts_zero (zero : α) (data : Nat → α) :
    outputOrigin retuneConfig retuneSeed growControl 5 = some 3 ∧
    outputOrigin retuneConfig retuneSeed growControl 6 = none ∧
    circuitOutput (draw retuneConfig) zero retuneSeed growControl data 6 = zero ∧
    outputOrigin retuneConfig retuneSeed growControl 7 = some 4 := by
  rw [circuit_contract]
  exact ⟨by decide, by decide, rfl, by decide⟩

end Casper.DelayBramProg

namespace Casper.DelayBramProg
namespace Simulink
open Casper.Simulink

/-- A programmable delay has no fixed association between input and output clocks. -/
def inputs (ty : Casper.HW.Ty) (w bp : Nat) (signed : Bool) : Ports :=
  noSync (join (single ty) (single (if signed then signedTy w bp else unsignedTy w bp)))

def outputs (ty : Casper.HW.Ty) : Ports := noSync (single ty)

variable (ty : Casper.HW.Ty) (w bp : Nat) (signed : Bool)

def command (x : Stream (inputs ty w bp signed)) (t : Nat) : Control :=
  let bits := (x t).data (.inr ())
  ⟨if signed then bits.toInt else (bits.toNat : Int), bp⟩

variable (p : Config) (seed : Seed)

def block : SimulinkBlock (inputs ty w bp signed) (outputs ty) :=
  ⟨fun x t => ⟨fun _ => circuitOutput (draw p) 0 seed (command ty w bp signed x)
    (fun k => (x k).data (.inl ())) t, false⟩⟩

theorem spec : Spec (block ty w bp signed p seed) (fun x t =>
    ⟨fun _ => valueOf 0 (fun k => (x k).data (.inl ()))
      (outputOrigin p seed (command ty w bp signed x) t), false⟩) := by
  intro x
  funext t
  exact congrArg (fun y : BitVec ty.w => PortFrame.mk (p := outputs ty) (fun _ => y) false)
    (complete_contract p 0 seed (command ty w bp signed x)
      (fun k => (x k).data (.inl ())) t).1

end Simulink
end Casper.DelayBramProg
