import CasperLean.Blocks.PfbCoeffGenSource

/-!
# Resolved coefficient-generator clock semantics

This executable interpreter represents the canonical pinned Counter, Delay,
ROM, Reinterpret, Concat, and Register primitives. It is not `Netlist.run`.
A ROM is resolved finite-width words; the external MATLAB and vendor conversion
bridge is not an axiom or an implicit numerical-accuracy hypothesis.

The counter exposes its pre-edge state. Sync at tick t resets state t+1.
Data delay fill is explicit, sync fill is false, address delay fill is zero,
ROM register fill is zero, and the final coefficient register fill is zero.
The public coefficient output is present during startup; an optional event tag
below tracks causal input identity and is not a hardware valid port.
-/

namespace Casper.PfbCoeffGen.Runtime

/-- One represented register. -/
def register (initial : α) (input : Nat → α) : Nat → α
  | 0 => initial
  | t + 1 => input t

/-- Executable serial composition of registers, including the zero-stage case. -/
def delay (initial : α) : Nat → (Nat → α) → Nat → α
  | 0, input => input
  | stages + 1, input => register initial (delay initial stages input)

theorem delay_closed (initial : α) (stages : Nat) (input : Nat → α) (t : Nat) :
    delay initial stages input t = if t < stages then initial else input (t - stages) := by
  induction stages generalizing t with
  | zero => simp [delay]
  | succ stages ih =>
    cases t with
    | zero => simp [delay, register]
    | succ t => simpa [delay, register] using ih t

theorem delay_composition (initial : α) (a b : Nat) (input : Nat → α) (t : Nat) :
    delay initial a (delay initial b input) t = delay initial (a + b) input t := by
  induction a generalizing t with
  | zero => simp [delay]
  | succ a ih =>
    cases t with
    | zero => simp [delay, register, Nat.succ_add]
    | succ t => simpa [delay, register, Nat.succ_add] using ih t

/-- Counter transition is local modular state evolution. -/
def counter (depth : Nat) (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then 0 else (counter depth sync t + 1) % depth

/-- Independent history specification: origin of the current reset epoch.
Zero denotes initial power-on; a reset at t starts an epoch at t+1. -/
def resetOrigin (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then t + 1 else resetOrigin sync t

def addressSpec (depth : Nat) (sync : Nat → Bool) (t : Nat) : Nat :=
  (t - resetOrigin sync t) % depth

theorem reset_origin_le (sync : Nat → Bool) (t : Nat) : resetOrigin sync t ≤ t := by
  induction t with
  | zero => simp [resetOrigin]
  | succ t ih =>
    simp only [resetOrigin]
    split <;> omega

theorem counter_eq_last_reset (depth : Nat) (sync : Nat → Bool) (t : Nat) :
    counter depth sync t = addressSpec depth sync t := by
  induction t with
  | zero => simp [counter, addressSpec, resetOrigin]
  | succ t ih =>
    cases h : sync t with
    | true => simp [counter, addressSpec, resetOrigin, h]
    | false =>
      have hsub : t + 1 - resetOrigin sync t = (t - resetOrigin sync t) + 1 := by
        have := reset_origin_le sync t
        omega
      simp only [counter, h, Bool.false_eq_true, ↓reduceIte, ih, addressSpec,
        resetOrigin]
      rw [hsub]
      simp [Nat.add_mod]

theorem counter_in_range (c : Config) (sync : Nat → Bool) (t : Nat) :
    counter c.depth sync t < c.depth := by
  rw [counter_eq_last_reset]
  exact Nat.mod_lt _ c.depth_pos

theorem counter_reset_priority (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = true) : counter depth sync (t + 1) = 0 := by
  simp [counter, h]

theorem counter_increment (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = false) :
    counter depth sync (t + 1) = (counter depth sync t + 1) % depth := by
  simp [counter, h]

theorem no_reset_origin (t : Nat) : resetOrigin (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [resetOrigin] using ih

theorem free_running_counter (depth t : Nat) :
    counter depth (fun _ => false) t = t % depth := by
  simp [counter_eq_last_reset, addressSpec, no_reset_origin]

theorem consecutive_resets (depth : Nat) (sync : Nat → Bool) (t : Nat)
    (h0 : sync t = true) (h1 : sync (t + 1) = true) :
    counter depth sync (t + 1) = 0 ∧ counter depth sync (t + 2) = 0 := by
  constructor
  · exact counter_reset_priority depth sync t h0
  · exact counter_reset_priority depth sync (t + 1) h1

/-! ## Finite words, MSB-first concatenation, and exact inverse decoding -/

/-- Horner-equivalent positional concatenation: list head is most significant. -/
def packWords (width : Nat) : List (BitVec width) → Nat
  | [] => 0
  | word :: words => word.toNat * (2 ^ width) ^ words.length + packWords width words

/-- Decode the leading word and recurse on the lower words. -/
def unpackWords (width : Nat) : Nat → Nat → List (BitVec width)
  | 0, _ => []
  | count + 1, packed =>
      BitVec.ofNat width (packed / (2 ^ width) ^ count) ::
        unpackWords width count (packed % (2 ^ width) ^ count)

theorem packWords_bound (width : Nat) (words : List (BitVec width)) :
    packWords width words < (2 ^ width) ^ words.length := by
  induction words with
  | nil => simp [packWords]
  | cons word words ih =>
    simp only [packWords, List.length_cons]
    calc
      word.toNat * (2 ^ width) ^ words.length + packWords width words
          < word.toNat * (2 ^ width) ^ words.length + (2 ^ width) ^ words.length :=
            Nat.add_lt_add_left ih _
      _ = (word.toNat + 1) * (2 ^ width) ^ words.length := by
        simp [Nat.add_mul]
      _ ≤ (2 ^ width) * (2 ^ width) ^ words.length :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt word.isLt)
      _ = (2 ^ width) ^ (words.length + 1) := by
        simp [Nat.pow_succ, Nat.mul_comm]

theorem unpack_pack (width : Nat) (words : List (BitVec width)) :
    unpackWords width words.length (packWords width words) = words := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    have hp : 0 < (2 ^ width) ^ words.length := Nat.pow_pos (Nat.pow_pos (by decide))
    have hb := packWords_bound width words
    have hh :
        (word.toNat * (2 ^ width) ^ words.length + packWords width words) /
          (2 ^ width) ^ words.length = word.toNat := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb]
      simp
    have ht :
        (word.toNat * (2 ^ width) ^ words.length + packWords width words) %
          (2 ^ width) ^ words.length = packWords width words := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    simp only [List.length_cons, packWords, unpackWords]
    rw [hh, ht, ih]
    have hw : BitVec.ofNat width word.toNat = word := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hw]

theorem pack_zero_list (width : Nat) (indices : List Nat) :
    packWords width (indices.map (fun _ => (0 : BitVec width))) = 0 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.map_cons, packWords, ih]
    simp

abbrev ROM (c : Config) := Nat → Nat → BitVec c.width

def tapWords (c : Config) (rom : ROM c) (address : Nat) : List (BitVec c.width) :=
  (List.range c.taps).map (fun tap => rom tap address)

def packed (c : Config) (words : List (BitVec c.width)) : BitVec c.packedWidth :=
  BitVec.ofNat c.packedWidth (packWords c.width words)

theorem tapWords_length (c : Config) (rom : ROM c) (address : Nat) :
    (tapWords c rom address).length = c.taps := by simp [tapWords]

theorem packed_toNat (c : Config) (words : List (BitVec c.width))
    (h : words.length = c.taps) :
    (packed c words).toNat = packWords c.width words := by
  have hb := packWords_bound c.width words
  have hb' : packWords c.width words < 2 ^ c.packedWidth := by
    rw [Config.packedWidth, Nat.mul_comm c.taps c.width, Nat.pow_mul]
    simpa only [h] using hb
  simp [packed, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb']

theorem packed_output_decodes (c : Config) (rom : ROM c) (address : Nat) :
    unpackWords c.width c.taps (packed c (tapWords c rom address)).toNat =
      tapWords c rom address := by
  rw [packed_toNat c _ (tapWords_length c rom address)]
  simpa [tapWords_length] using unpack_pack c.width (tapWords c rom address)

/-- Exact fixed-point rational representation; no floating computation is used. -/
structure FixedValue where
  numerator : Int
  denominator : Nat
  deriving DecidableEq, Repr

def decodeWord (c : Config) (word : BitVec c.width) : FixedValue :=
  if c.debug then ⟨Int.ofNat word.toNat, 1⟩
  else ⟨if word.toNat < 2 ^ (c.width - 1) then Int.ofNat word.toNat
        else Int.ofNat word.toNat - Int.ofNat (2 ^ c.width),
        2 ^ (c.width - 1)⟩

theorem decode_debug (c : Config) (word : BitVec c.width) (h : c.debug = true) :
    decodeWord c word = ⟨Int.ofNat word.toNat, 1⟩ := by simp [decodeWord, h]

theorem decode_normal (c : Config) (word : BitVec c.width) (h : c.debug = false) :
    decodeWord c word =
      ⟨if word.toNat < 2 ^ (c.width - 1) then Int.ofNat word.toNat
       else Int.ofNat word.toNat - Int.ofNat (2 ^ c.width),
       2 ^ (c.width - 1)⟩ := by simp [decodeWord, h]

/-! ## Actual child composition and independently indexed public contract -/

def romOutput (c : Config) (rom : ROM c) (sync : Nat → Bool)
    (tap : Nat) : Nat → BitVec c.width :=
  delay 0 c.bram (fun t => rom tap (delay 0 c.fan (counter c.depth sync) t))

def coefficientOutput (c : Config) (rom : ROM c) (sync : Nat → Bool) :
    Nat → BitVec c.packedWidth :=
  register 0 (fun t => packed c ((List.range c.taps).map
    (fun tap => romOutput c rom sync tap t)))

/-- Independent word-level contract includes real startup values, not absence. -/
def wordSpec (c : Config) (rom : ROM c) (sync : Nat → Bool) (tap t : Nat) :
    BitVec c.width :=
  if t < c.bram + 1 then 0
  else rom tap (if t < c.latency then 0
    else addressSpec c.depth sync (t - c.latency))

def coefficientSpec (c : Config) (rom : ROM c) (sync : Nat → Bool) (t : Nat) :
    BitVec c.packedWidth :=
  packed c ((List.range c.taps).map (fun tap => wordSpec c rom sync tap t))

theorem rom_output_contract (c : Config) (rom : ROM c) (sync : Nat → Bool)
    (tap t : Nat) : romOutput c rom sync tap t = wordSpec c rom sync tap (t + 1) := by
  simp only [romOutput, delay_closed, wordSpec]
  by_cases hb : t < c.bram
  · have hb' : t + 1 < c.bram + 1 := by omega
    simp [hb, hb']
  · have hb' : ¬t + 1 < c.bram + 1 := by omega
    simp only [hb, hb', ↓reduceIte]
    by_cases hf : t - c.bram < c.fan
    · have hl : t + 1 < c.latency := by
        unfold Config.latency
        omega
      simp [hf, hl]
    · have hl : ¬t + 1 < c.latency := by
        unfold Config.latency
        omega
      simp only [hf, hl, ↓reduceIte, counter_eq_last_reset]
      have he : t - c.bram - c.fan = t + 1 - c.latency := by
        unfold Config.latency
        omega
      rw [he]

theorem coefficient_output_contract (c : Config) (rom : ROM c) (sync : Nat → Bool)
    (t : Nat) : coefficientOutput c rom sync t = coefficientSpec c rom sync t := by
  cases t with
  | zero =>
    simp only [coefficientOutput, register, coefficientSpec]
    have hw : (fun tap => wordSpec c rom sync tap 0) =
        (fun _ => (0 : BitVec c.width)) := by
      funext tap
      simp [wordSpec]
    rw [hw]
    unfold packed
    rw [pack_zero_list]
    rfl
  | succ t =>
    simp only [coefficientOutput, register, coefficientSpec]
    have hfun : (fun tap => romOutput c rom sync tap t) =
        (fun tap => wordSpec c rom sync tap (t + 1)) := by
      funext tap
      exact rom_output_contract c rom sync tap t
    rw [hfun]

structure Output (c : Config) (α : Type u) where
  dout : α
  syncOut : Bool
  coeff : BitVec c.packedWidth
  deriving Repr

def run (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) : Output c α :=
  ⟨delay initial c.latency din t, delay false c.latency sync t,
    coefficientOutput c rom sync t⟩

def publicSpec (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) : Output c α :=
  ⟨if t < c.latency then initial else din (t - c.latency),
   if t < c.latency then false else sync (t - c.latency),
   coefficientSpec c rom sync t⟩

/-- All configurations, all resolved words, all input/reset histories, all ticks.
No hypothesis assumes a child/output contract. -/
theorem run_eq_publicSpec (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    run c rom initial din sync t = publicSpec c rom initial din sync t := by
  simp only [run, publicSpec, delay_closed, coefficient_output_contract]

/-- Full-latency delivery identifies source time independently of payload equality. -/
theorem delivery (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    (run c rom initial din sync (t + c.latency)).dout = din t ∧
    (run c rom initial din sync (t + c.latency)).syncOut = sync t ∧
    (run c rom initial din sync (t + c.latency)).coeff =
      packed c (tapWords c rom (addressSpec c.depth sync t)) := by
  have hlat : ¬t + c.latency < c.latency := by omega
  have hrom : ¬t + c.latency < c.bram + 1 := by
    unfold Config.latency
    omega
  simp [run_eq_publicSpec, publicSpec, coefficientSpec, wordSpec,
    hlat, hrom, tapWords]

/-- Optional causal tag is auxiliary metadata; there is no valid port in CASPER. -/
def eventIdentity (c : Config) : Nat → Option Nat :=
  delay none c.latency (fun t => some t)

theorem event_identity_exact (c : Config) (t sourceTick : Nat) :
    eventIdentity c t = some sourceTick ↔ t = sourceTick + c.latency := by
  simp only [eventIdentity, delay_closed]
  by_cases h : t < c.latency
  · simp [h]
    omega
  · simp [h]
    omega

theorem event_delivery (c : Config) (t : Nat) :
    eventIdentity c (t + c.latency) = some t := by
  exact (event_identity_exact c _ _).2 rfl

theorem event_no_duplicate (c : Config) (t₁ t₂ sourceTick : Nat)
    (h₁ : eventIdentity c t₁ = some sourceTick)
    (h₂ : eventIdentity c t₂ = some sourceTick) : t₁ = t₂ := by
  rw [event_identity_exact] at h₁ h₂
  omega

theorem event_order (c : Config) (a b : Nat) (h : a < b) :
    a + c.latency < b + c.latency := by omega

theorem reset_aligned_next_tick (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) (h : sync t = true) :
    (run c rom initial din sync (t + 1 + c.latency)).coeff =
      packed c (tapWords c rom 0) := by
  have hd := (delivery c rom initial din sync (t + 1)).2.2
  rw [← counter_eq_last_reset, counter_reset_priority c.depth sync t h] at hd
  exact hd

theorem progress_every_phase (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (phase epoch : Nat) (hp : phase < c.depth) :
    (run c rom initial din (fun _ => false)
      (epoch * c.depth + phase + c.latency)).coeff =
      packed c (tapWords c rom phase) := by
  have hd := (delivery c rom initial din (fun _ => false) (epoch * c.depth + phase)).2.2
  rw [← counter_eq_last_reset, free_running_counter,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp] at hd
  exact hd

/-! ## Source-expression integration and finite-memory footprint -/

/-- Explicit external elaboration boundary: exact source expressions are supplied
 to an expression-to-word provider. No correctness property of that provider is
 assumed, and no ideal sinc-error claim follows from this definition. -/
def resolvedROM (c : Config) (convert : CoeffExpr → BitVec c.width) : ROM c :=
  fun tap address => convert (coefficientExpr c tap address)

theorem address_spec_in_range (c : Config) (sync : Nat → Bool) (t : Nat) :
    addressSpec c.depth sync t < c.depth :=
  Nat.mod_lt _ c.depth_pos

theorem runtime_address_in_range (c : Config) (sync : Nat → Bool) (t : Nat) :
    (if t < c.latency then 0 else addressSpec c.depth sync (t - c.latency)) <
      c.depth := by
  split
  · exact c.depth_pos
  · exact address_spec_in_range c sync _

/-- Values outside the finite generated taps and addresses cannot affect any
observable runtime sample, including startup and arbitrary sync histories. -/
theorem finite_memory_ext (c : Config) (rom₁ rom₂ : ROM c)
    (hrom : ∀ tap address, tap < c.taps → address < c.depth →
      rom₁ tap address = rom₂ tap address)
    (initial : α) (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    run c rom₁ initial din sync t = run c rom₂ initial din sync t := by
  have hc : coefficientSpec c rom₁ sync t = coefficientSpec c rom₂ sync t := by
    apply congrArg (packed c)
    apply List.map_congr_left
    intro tap hmem
    have htap : tap < c.taps := List.mem_range.mp hmem
    simp only [wordSpec]
    split
    · rfl
    · exact hrom tap _ htap (runtime_address_in_range c sync t)
  simp only [run_eq_publicSpec, publicSpec, hc]

/-- Executable ROM construction uses the actual generated helper list, then
converts each entry and performs bounded list lookup. The out-of-range fallback
is unobservable by `finite_memory_ext` and the address-range results. -/
def compiledROM (c : Config) (convert : CoeffExpr → BitVec c.width) : ROM c :=
  fun tap address => (((helperCoefficients c tap).map convert)[address]?).getD 0

theorem compiled_rom_length (c : Config) (convert : CoeffExpr → BitVec c.width)
    (tap : Nat) : ((helperCoefficients c tap).map convert).length = c.depth := by
  simp [helper_coefficients_length]

theorem compiled_rom_cell (c : Config) (convert : CoeffExpr → BitVec c.width)
    (tap address : Nat) (ha : address < c.depth) :
    compiledROM c convert tap address = convert (coefficientExpr c tap address) := by
  simp [compiledROM, helper_coefficients_independent_spec, ha]

def compiledRun (c : Config) (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) : Output c α :=
  run c (compiledROM c convert) initial din sync t

theorem compiled_run_eq_resolved (c : Config)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    compiledRun c convert initial din sync t =
      run c (resolvedROM c convert) initial din sync t := by
  apply finite_memory_ext c (compiledROM c convert) (resolvedROM c convert)
  intro tap address _htap haddress
  exact compiled_rom_cell c convert tap address haddress

/-- Principal end-to-end formal-model theorem: generated finite lists, cell
conversion, local modular counter, child pipelines and concatenation implement
the independently indexed public contract. -/
theorem compiled_run_eq_publicSpec (c : Config)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    compiledRun c convert initial din sync t =
      publicSpec c (resolvedROM c convert) initial din sync t := by
  rw [compiled_run_eq_resolved, run_eq_publicSpec]

/-- Integrated principal numerical statement: decoding the delivered bus returns
exactly the converted pinned-source expression for every tap at the independently
specified source phase. This is an exact finite-word theorem, not a theorem that
an unspecified vendor quantizer approximates the ideal real sinc coefficient. -/
theorem source_expression_delivery (c : Config)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    unpackWords c.width c.taps
      (run c (resolvedROM c convert) initial din sync (t + c.latency)).coeff.toNat =
      (List.range c.taps).map (fun tap =>
        convert (coefficientExpr c tap (addressSpec c.depth sync t))) := by
  rw [(delivery c (resolvedROM c convert) initial din sync t).2.2,
    packed_output_decodes]
  rfl

/-- Every decoded delivered tap from generated ROM lists is the converted
half-sample/window expression at its own global coefficient index. -/
theorem compiled_source_delivery (c : Config)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    unpackWords c.width c.taps
      (compiledRun c convert initial din sync (t + c.latency)).coeff.toNat =
      (List.range c.taps).map (fun tap =>
        convert (coefficientExpr c tap (addressSpec c.depth sync t))) := by
  rw [compiled_run_eq_resolved]
  exact source_expression_delivery c convert initial din sync t

/-- A legal productive formal-model witness exists for every positive tap and
word size, every phase/parallel exponent, either coefficient/memory mode, and
all nonnegative latency pairs. Constant nonzero input data is delivered, and
the generated coefficient bus decodes to one resolved word per tap. This
witness makes no additional assertion about the external vendor converter. -/
theorem productive_witness
    (addressBits streamBits tapsPred widthPred fan bram : Nat)
    (debug distributed : Bool) (sync : Nat → Bool) :
    let c := familyWitness addressBits streamBits tapsPred widthPred fan bram
      debug distributed
    let convert : CoeffExpr → BitVec c.width := fun _ => BitVec.ofNat c.width 1
    c.Valid ∧
    (compiledRun c convert (0 : Nat) (fun _ => 1) sync c.latency).dout = 1 ∧
    unpackWords c.width c.taps
      (compiledRun c convert (0 : Nat) (fun _ => 1) sync c.latency).coeff.toNat =
      (List.range c.taps).map (fun _ => BitVec.ofNat c.width 1) := by
  dsimp only
  let c := familyWitness addressBits streamBits tapsPred widthPred fan bram
    debug distributed
  let convert : CoeffExpr → BitVec c.width := fun _ => BitVec.ofNat c.width 1
  have hdata := (delivery c (resolvedROM c convert) (0 : Nat)
    (fun _ => 1) sync 0).1
  have hcoeff := compiled_source_delivery c convert (0 : Nat)
    (fun _ => 1) sync 0
  refine ⟨family_witness_valid addressBits streamBits tapsPred widthPred fan bram
    debug distributed, ?_, ?_⟩
  · simpa only [compiled_run_eq_resolved, Nat.zero_add] using hdata
  · simpa only [Nat.zero_add] using hcoeff

/-! ## Distinguishing, productive witnesses -/

def debugDefaults : Config := { maskDefaults with debug := true }

def debugROM : ROM debugDefaults :=
  fun tap address => BitVec.ofNat 8 (tap * 4 + address + 1)

theorem debug_default_packing :
    (packed debugDefaults (tapWords debugDefaults debugROM 0)).toNat = 0x0105090d ∧
    (packed debugDefaults (tapWords debugDefaults debugROM 1)).toNat = 0x02060a0e ∧
    (packed debugDefaults (tapWords debugDefaults debugROM 2)).toNat = 0x03070b0f ∧
    (packed debugDefaults (tapWords debugDefaults debugROM 3)).toNat = 0x04080c10 := by decide

theorem default_startup_and_first_event :
    (coefficientOutput debugDefaults debugROM (fun _ => false) 2).toNat = 0 ∧
    (coefficientOutput debugDefaults debugROM (fun _ => false) 3).toNat = 0x0105090d ∧
    (coefficientOutput debugDefaults debugROM (fun _ => false) 4).toNat = 0x0105090d ∧
    eventIdentity debugDefaults 3 = none ∧ eventIdentity debugDefaults 4 = some 0 := by decide

def syncAtTwo (t : Nat) : Bool := t == 2

theorem sync_old_phase_counterexample :
    (run debugDefaults debugROM 0 (fun t => t) syncAtTwo 6).syncOut = true ∧
    (run debugDefaults debugROM 0 (fun t => t) syncAtTwo 6).coeff.toNat = 0x03070b0f ∧
    (run debugDefaults debugROM 0 (fun t => t) syncAtTwo 7).coeff.toNat = 0x0105090d := by decide

theorem normal_negative_word_witness :
    decodeWord maskDefaults (BitVec.ofNat 8 255) = ⟨-1, 128⟩ ∧
    decodeWord debugDefaults (BitVec.ofNat 8 255) = ⟨255, 1⟩ := by decide

end Casper.PfbCoeffGen.Runtime
