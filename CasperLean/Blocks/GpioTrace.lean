import Std

/-!
Resolved numerical and stream semantics for the GPIO simulation chains.

The pinned mask creates Gateway In for `in`, and Convert followed by Gateway
Out for `out`.  It does not set all vendor primitive parameters.  This module
therefore makes rounding, overflow and pipeline latency explicit resolutions.
Its domain is exact real dyadic samples, not MATLAB expression evaluation,
floating-point NaN/Inf, complex samples, pad voltages or physical clock edges.
`none` denotes modeled absence; neither public chain has a validity pin.
-/

namespace Casper.Blocks.Gpio.Trace

inductive Arithmetic where
  | boolean | unsigned | signed
  deriving DecidableEq

inductive Direction where
  | input | output
  deriving DecidableEq

inductive Rounding where
  | floor | ceiling | towardZero
  | nearestEven | nearestOdd | nearestAway | nearestZero
  | nearestUp | nearestDown
  deriving DecidableEq

inductive Overflow where
  | wrap | saturate
  deriving DecidableEq

structure Format where
  arithmetic : Arithmetic
  width : Nat
  binaryPoint : Int
  deriving DecidableEq

structure Resolution where
  rounding : Rounding
  overflow : Overflow
  latency : Nat
  deriving DecidableEq

/-- An exact value `code * 2^(-binaryPoint)`, with arbitrary integer binary point. -/
structure Dyadic where
  code : Int
  binaryPoint : Int
  deriving DecidableEq

/-- The raw signed width is checked before any conversion to `Nat`. -/
def resolveFormat (a : Arithmetic) (rawWidth binaryPoint : Int) : Option Format :=
  match a with
  | .boolean => some ⟨.boolean, 1, 0⟩
  | .unsigned =>
      if rawWidth > 0 then some ⟨.unsigned, rawWidth.toNat, binaryPoint⟩ else none
  | .signed =>
      if rawWidth > 0 then some ⟨.signed, rawWidth.toNat, binaryPoint⟩ else none

def effectiveWidth (f : Format) : Nat :=
  if f.arithmetic = .boolean then 1 else f.width

def effectivePoint (f : Format) : Int :=
  if f.arithmetic = .boolean then 0 else f.binaryPoint

def modulus (f : Format) : Int := 2 ^ effectiveWidth f

def lowCode (f : Format) : Int :=
  if f.arithmetic = .signed then -(2 ^ (f.width - 1)) else 0

def highCode (f : Format) : Int :=
  match f.arithmetic with
  | .boolean => 1
  | .unsigned => 2 ^ f.width - 1
  | .signed => 2 ^ (f.width - 1) - 1

def clamp (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x

def roundDivision (mode : Rounding) (x d : Int) : Int :=
  let q := x / d
  let r := x % d
  match mode with
  | .floor => q
  | .ceiling => if r = 0 then q else q + 1
  | .towardZero => if x < 0 ∧ r ≠ 0 then q + 1 else q
  | .nearestEven =>
      if 2 * r < d then q else if d < 2 * r then q + 1
      else if q % 2 = 0 then q else q + 1
  | .nearestOdd =>
      if 2 * r < d then q else if d < 2 * r then q + 1
      else if q % 2 = 0 then q + 1 else q
  | .nearestAway =>
      if 2 * r < d then q else if d < 2 * r then q + 1
      else if x < 0 then q else q + 1
  | .nearestZero =>
      if 2 * r < d then q else if d < 2 * r then q + 1
      else if x < 0 then q + 1 else q
  | .nearestUp => if 2 * r < d then q else q + 1
  | .nearestDown => if d < 2 * r then q + 1 else q

/-- Arithmetic rescaling; a negative shift is division by a positive power of two. -/
def rescale (mode : Rounding) (targetPoint : Int) (x : Dyadic) : Int :=
  if x.binaryPoint ≤ targetPoint then
    x.code * 2 ^ (targetPoint - x.binaryPoint).toNat
  else roundDivision mode x.code (2 ^ (x.binaryPoint - targetPoint).toNat)

def limitCode (f : Format) (r : Resolution) (x : Int) : Int :=
  match r.overflow with
  | .wrap => x
  | .saturate => clamp (lowCode f) (highCode f) x

def decode (f : Format) (bits : Int) : Int :=
  if f.arithmetic = .signed ∧ 2 ^ (f.width - 1) ≤ bits then
    bits - modulus f
  else bits

structure Packet where
  event : Nat
  bits : Int
  value : Int
  width : Nat
  binaryPoint : Int
  arithmetic : Arithmetic
  deriving DecidableEq

def pack (f : Format) (event : Nat) (bits : Int) : Packet :=
  ⟨event, bits, decode f bits, effectiveWidth f, effectivePoint f, f.arithmetic⟩

def convert (f : Format) (r : Resolution) (event : Nat) (x : Dyadic) : Packet :=
  if f.arithmetic = .boolean then
    pack f event (if x.code = 0 then 0 else 1)
  else
    pack f event (limitCode f r (rescale r.rounding f.binaryPoint x) % modulus f)

def gatewayIn (f : Format) (r : Resolution) (event : Nat) (x : Dyadic) : Packet :=
  convert f r event x

def gatewayOut (x : Packet) : Packet := x

/-- The two source-generated chains, with the external primitive resolution exposed. -/
def evaluate (d : Direction) (f : Format) (r : Resolution)
    (event : Nat) (x : Dyadic) : Packet :=
  match d with
  | .input => gatewayIn f r event x
  | .output => gatewayOut (convert f r event x)

/- The public numerical reference uses a lower quotient plus a one-bit increment.
   It does not call convert, gatewayIn, gatewayOut, evaluate, rescale or roundDivision. -/
def increment (mode : Rounding) (x d : Int) : Bool :=
  let q := x / d
  let rem := x % d
  match mode with
  | .floor => false
  | .ceiling => decide (rem ≠ 0)
  | .towardZero => decide (x < 0 ∧ rem ≠ 0)
  | .nearestEven => decide (d < 2 * rem ∨ (d = 2 * rem ∧ q % 2 ≠ 0))
  | .nearestOdd => decide (d < 2 * rem ∨ (d = 2 * rem ∧ q % 2 = 0))
  | .nearestAway => decide (d < 2 * rem ∨ (d = 2 * rem ∧ 0 ≤ x))
  | .nearestZero => decide (d < 2 * rem ∨ (d = 2 * rem ∧ x < 0))
  | .nearestUp => decide (d ≤ 2 * rem)
  | .nearestDown => decide (d < 2 * rem)

def referenceScale (mode : Rounding) (targetPoint : Int) (x : Dyadic) : Int :=
  if targetPoint < x.binaryPoint then
    let divisor := (2 : Int) ^ (x.binaryPoint - targetPoint).toNat
    x.code / divisor + if increment mode x.code divisor then 1 else 0
  else (2 : Int) ^ (targetPoint - x.binaryPoint).toNat * x.code

def referenceCode (f : Format) (r : Resolution) (x : Dyadic) : Int :=
  let q := referenceScale r.rounding f.binaryPoint x
  if r.overflow = .saturate then max (lowCode f) (min (highCode f) q) else q

def numericalSpec (f : Format) (r : Resolution) (event : Nat) (x : Dyadic) : Packet :=
  let bits := if f.arithmetic = .boolean then (if x.code = 0 then 0 else 1)
              else referenceCode f r x % (2 ^ effectiveWidth f)
  { event := event
    bits := bits
    value := if f.arithmetic = .signed ∧ 2 ^ (f.width - 1) ≤ bits then
               bits - 2 ^ effectiveWidth f else bits
    width := effectiveWidth f
    binaryPoint := effectivePoint f
    arithmetic := f.arithmetic }

theorem resolve_boolean (w b : Int) :
    resolveFormat .boolean w b = some ⟨.boolean, 1, 0⟩ := rfl

theorem resolve_nonpositive (a : Arithmetic) (w b : Int)
    (ha : a ≠ .boolean) (hw : w ≤ 0) : resolveFormat a w b = none := by
  cases a <;> simp_all [resolveFormat]

theorem resolve_positive (a : Arithmetic) (w b : Int)
    (ha : a ≠ .boolean) (hw : 0 < w) :
    resolveFormat a w b = some ⟨a, w.toNat, b⟩ := by
  cases a <;> simp_all [resolveFormat]

theorem format_resolution_partition (a : Arithmetic) (w b : Int) :
    (∃ f, resolveFormat a w b = some f) ↔ a = .boolean ∨ 0 < w := by
  cases a <;> by_cases hw : 0 < w <;> simp [resolveFormat, hw]

theorem same_point_exact (mode : Rounding) (code point : Int) :
    rescale mode point ⟨code, point⟩ = code := by
  simp [rescale]

theorem floor_rescale_down (code sourcePoint targetPoint : Int)
    (h : targetPoint < sourcePoint) :
    rescale .floor targetPoint ⟨code, sourcePoint⟩ =
      code / 2 ^ (sourcePoint - targetPoint).toNat := by
  simp [rescale, roundDivision, show ¬sourcePoint ≤ targetPoint by omega]

theorem roundDivision_contract (mode : Rounding) (x d : Int) :
    roundDivision mode x d = x / d + if increment mode x d then 1 else 0 := by
  cases mode <;> simp only [roundDivision, increment, decide_eq_true_eq]
  all_goals repeat first | (simp_all; done) | omega | split

theorem rescale_contract (mode : Rounding) (b : Int) (x : Dyadic) :
    rescale mode b x = referenceScale mode b x := by
  unfold rescale referenceScale
  by_cases h : x.binaryPoint ≤ b
  · simp [h, show ¬b < x.binaryPoint by omega, Int.mul_comm]
  · simp [h, show b < x.binaryPoint by omega, roundDivision_contract]

theorem clamp_contract (lo hi x : Int) (h : lo ≤ hi) :
    clamp lo hi x = max lo (min hi x) := by
  by_cases hl : x < lo
  · simp [clamp, hl, Int.min_eq_right (show x ≤ hi by omega),
      Int.max_eq_left (show x ≤ lo by omega)]
  · by_cases hh : hi < x
    · simp [clamp, hl, hh, Int.min_eq_left (show hi ≤ x by omega), Int.max_eq_right h]
    · simp [clamp, hl, hh, Int.min_eq_right (show x ≤ hi by omega),
        Int.max_eq_right (show lo ≤ x by omega)]

theorem format_bounds (f : Format) : lowCode f ≤ highCode f := by
  have hp : (0 : Int) < 2 ^ f.width := Int.pow_pos (by decide)
  have hp' : (0 : Int) < 2 ^ (f.width - 1) := Int.pow_pos (by decide)
  cases h : f.arithmetic <;> simp [lowCode, highCode, h] <;> omega

theorem conversion_contract (f : Format) (r : Resolution) (event : Nat) (x : Dyadic) :
    convert f r event x = numericalSpec f r event x := by
  unfold convert numericalSpec
  by_cases hb : f.arithmetic = .boolean
  · simp [hb, pack, decode, modulus]
  · simp only [hb, ↓reduceIte]
    have hc : limitCode f r (rescale r.rounding f.binaryPoint x) = referenceCode f r x := by
      cases ho : r.overflow <;>
        simp [limitCode, referenceCode, ho, rescale_contract, clamp_contract,
          format_bounds]
    simp [hc, pack, decode, modulus]

theorem evaluation_contract (d : Direction) (f : Format) (r : Resolution)
    (event : Nat) (x : Dyadic) : evaluate d f r event x = numericalSpec f r event x := by
  cases d <;> simpa [evaluate, gatewayIn, gatewayOut] using conversion_contract f r event x

theorem packet_identity (d : Direction) (f : Format) (r : Resolution)
    (event : Nat) (x : Dyadic) : (evaluate d f r event x).event = event := by
  rw [evaluation_contract]
  rfl

theorem packet_metadata (d : Direction) (f : Format) (r : Resolution)
    (event : Nat) (x : Dyadic) :
    (evaluate d f r event x).width = effectiveWidth f ∧
    (evaluate d f r event x).binaryPoint = effectivePoint f ∧
    (evaluate d f r event x).arithmetic = f.arithmetic := by
  rw [evaluation_contract]
  exact ⟨rfl, rfl, rfl⟩

theorem packet_bits_range (d : Direction) (f : Format) (r : Resolution)
    (event : Nat) (x : Dyadic) :
    0 ≤ (evaluate d f r event x).bits ∧
    (evaluate d f r event x).bits < 2 ^ effectiveWidth f := by
  rw [evaluation_contract]
  by_cases hb : f.arithmetic = .boolean
  · by_cases hx : x.code = 0 <;> simp [numericalSpec, hb, hx, effectiveWidth]
  · simp only [numericalSpec, hb, ↓reduceIte]
    have hp : (0 : Int) < 2 ^ effectiveWidth f := Int.pow_pos (by decide)
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

/-- The state at a clock contains the previous samples in increasing register age. -/
abbrev State := Nat → Option Packet

def initial : State := fun _ => none

def step (s : State) (current : Option Packet) : State
  | 0 => current
  | k + 1 => s k

def run (samples : Nat → Option Packet) : Nat → State
  | 0 => initial
  | t + 1 => step (run samples t) (samples t)

def samples (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) : Option Packet :=
  (input t).map (evaluate d f r t)

def observe (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) : Option Packet :=
  if r.latency = 0 then samples d f r input t
  else run (samples d f r input) t (r.latency - 1)

/-- Independent public contract: the contributing source event is exactly `t-latency`. -/
def streamSpec (f : Format) (r : Resolution) (input : Nat → Option Dyadic)
    (t : Nat) : Option Packet :=
  if r.latency ≤ t then (input (t - r.latency)).map (numericalSpec f r (t - r.latency))
  else none

theorem state_initial (samples : Nat → Option Packet) (slot : Nat) :
    run samples 0 slot = none := rfl

theorem state_head (samples : Nat → Option Packet) (t : Nat) :
    run samples (t + 1) 0 = samples t := rfl

theorem state_shift (samples : Nat → Option Packet) (t slot : Nat) :
    run samples (t + 1) (slot + 1) = run samples t slot := rfl

theorem state_contract (samples : Nat → Option Packet) (t slot : Nat) :
    run samples t slot = if slot < t then samples (t - 1 - slot) else none := by
  induction t generalizing slot with
  | zero => simp [run, initial]
  | succ t ih =>
      cases slot with
      | zero => simp [run, step]
      | succ slot =>
          rw [state_shift, ih]
          have hidx : t - (slot + 1) = t - 1 - slot := by omega
          simp [hidx]

theorem trace_contract (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) :
    observe d f r input t = streamSpec f r input t := by
  unfold observe streamSpec
  have hev : ∀ k, evaluate d f r k = numericalSpec f r k :=
    fun k => funext (evaluation_contract d f r k)
  by_cases hz : r.latency = 0
  · simp [hz, samples, hev]
  · simp only [hz, ↓reduceIte]
    rw [state_contract]
    have hp : r.latency - 1 < t ↔ r.latency ≤ t := by omega
    have hi : t - 1 - (r.latency - 1) = t - r.latency := by omega
    simp [hp, hi, samples, hev]

theorem startup (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) (h : t < r.latency) :
    observe d f r input t = none := by
  rw [trace_contract]
  simp [streamSpec, show ¬r.latency ≤ t by omega]

theorem delivery (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) :
    observe d f r input (t + r.latency) = (input t).map (numericalSpec f r t) := by
  rw [trace_contract]
  simp [streamSpec]

theorem zero_latency (d : Direction) (f : Format) (rounding : Rounding)
    (overflow : Overflow) (input : Nat → Option Dyadic) (t : Nat) :
    observe d f ⟨rounding, overflow, 0⟩ input t =
      (input t).map (numericalSpec f ⟨rounding, overflow, 0⟩ t) := by
  exact delivery d f ⟨rounding, overflow, 0⟩ input t

theorem presence (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) :
    (observe d f r input (t + r.latency)).isSome = (input t).isSome := by
  rw [delivery]
  cases input t <;> rfl

theorem production (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) (x : Dyadic) (h : input t = some x) :
    observe d f r input (t + r.latency) = some (numericalSpec f r t x) := by
  rw [delivery, h]
  rfl

theorem output_event (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t : Nat) (p : Packet)
    (h : observe d f r input t = some p) : p.event + r.latency = t := by
  rw [trace_contract] at h
  unfold streamSpec at h
  split at h
  · rename_i ht
    cases hi : input (t - r.latency) with
    | none => simp [hi] at h
    | some x =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        rw [← h]
        change t - r.latency + r.latency = t
        omega
  · contradiction

theorem no_duplication (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t u : Nat) (p q : Packet)
    (hp : observe d f r input t = some p)
    (hq : observe d f r input u = some q) (hid : p.event = q.event) : t = u := by
  have ht := output_event d f r input t p hp
  have hu := output_event d f r input u q hq
  omega

theorem event_order (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (t u : Nat) (p q : Packet)
    (hp : observe d f r input t = some p)
    (hq : observe d f r input u = some q) : p.event < q.event ↔ t < u := by
  have ht := output_event d f r input t p hp
  have hu := output_event d f r input u q hq
  omega

theorem prefix_consistency (d : Direction) (f : Format) (r : Resolution)
    (left right : Nat → Option Dyadic) (n t : Nat)
    (h : ∀ k, k < n → left k = right k) (ht : t < n + r.latency) :
    observe d f r left t = observe d f r right t := by
  rw [trace_contract, trace_contract]
  unfold streamSpec
  split
  · rename_i hl
    rw [h (t - r.latency) (by omega)]
  · rfl

theorem drain (d : Direction) (f : Format) (r : Resolution)
    (input : Nat → Option Dyadic) (n : Nat) (h : ∀ k, n ≤ k → input k = none)
    (t : Nat) (ht : n + r.latency ≤ t) : observe d f r input t = none := by
  rw [trace_contract]
  simp [streamSpec, show r.latency ≤ t by omega, h (t - r.latency) (by omega)]

theorem productive_witness (d : Direction) (f : Format) (r : Resolution)
    (x : Dyadic) (t : Nat) :
    observe d f r (fun _ => some x) (t + r.latency) = some (numericalSpec f r t x) := by
  exact production d f r (fun _ => some x) t x rfl

theorem positive_width_productive (a : Arithmetic) (w b : Int)
    (ha : a ≠ .boolean) (hw : 0 < w) :
    ∃ f, resolveFormat a w b = some f ∧
      ∀ (d : Direction) (r : Resolution) (x : Dyadic) (t : Nat),
        observe d f r (fun _ => some x) (t + r.latency) =
          some (numericalSpec f r t x) := by
  exact ⟨⟨a, w.toNat, b⟩, resolve_positive a w b ha hw,
    fun d r x t => productive_witness d _ r x t⟩

theorem equal_payload_distinct_events (d : Direction) (f : Format) (r : Resolution)
    (x : Dyadic) (t u : Nat) (hne : t ≠ u) :
    numericalSpec f r t x ≠ numericalSpec f r u x := by
  intro h
  have he := congrArg Packet.event h
  exact hne he

theorem negative_floor_witness : rescale .floor 0 ⟨-3, 1⟩ = -2 := by decide

theorem nearest_even_witness :
    rescale .nearestEven 0 ⟨5, 1⟩ = 2 ∧
    rescale .nearestEven 0 ⟨7, 1⟩ = 4 := by decide

theorem negative_tie_modes_witness :
    roundDivision .floor (-5) 2 = -3 ∧
    roundDivision .ceiling (-5) 2 = -2 ∧
    roundDivision .towardZero (-5) 2 = -2 ∧
    roundDivision .nearestEven (-5) 2 = -2 ∧
    roundDivision .nearestOdd (-5) 2 = -3 ∧
    roundDivision .nearestAway (-5) 2 = -3 ∧
    roundDivision .nearestZero (-5) 2 = -2 ∧
    roundDivision .nearestUp (-5) 2 = -2 ∧
    roundDivision .nearestDown (-5) 2 = -3 := by decide

theorem boolean_witness :
    (convert ⟨.boolean, 27, -4⟩ ⟨.floor, .wrap, 0⟩ 0 ⟨-5, 3⟩).bits = 1 := by decide

theorem signed_wrap_witness :
    (convert ⟨.signed, 8, 0⟩ ⟨.floor, .wrap, 0⟩ 0 ⟨255, 0⟩).value = -1 := by decide

theorem signed_saturation_witness :
    (convert ⟨.signed, 8, 0⟩ ⟨.floor, .saturate, 0⟩ 0 ⟨255, 0⟩).value = 127 := by decide

theorem unsigned_overflow_witness :
    (convert ⟨.unsigned, 8, 0⟩ ⟨.floor, .wrap, 0⟩ 0 ⟨-1, 0⟩).value = 255 ∧
    (convert ⟨.unsigned, 8, 0⟩ ⟨.floor, .saturate, 0⟩ 0 ⟨-1, 0⟩).value = 0 := by decide

theorem one_bit_signed_witness :
    (convert ⟨.signed, 1, 0⟩ ⟨.floor, .wrap, 0⟩ 0 ⟨1, 0⟩).value = -1 := by decide

theorem one_cycle_witness (d : Direction) (f : Format) (x : Dyadic) :
    observe d f ⟨.floor, .wrap, 1⟩ (fun _ => some x) 0 = none ∧
    observe d f ⟨.floor, .wrap, 1⟩ (fun _ => some x) 1 =
      some (numericalSpec f ⟨.floor, .wrap, 1⟩ 0 x) := by
  constructor
  · exact startup d f ⟨.floor, .wrap, 1⟩ (fun _ => some x) 0 (by decide)
  · exact production d f ⟨.floor, .wrap, 1⟩ (fun _ => some x) 0 x rfl

end Casper.Blocks.Gpio.Trace
