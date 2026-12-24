import CasperLean.Blocks.SoftwareRegisterWords

/-!
Executable, clock-indexed register interpreter for the resolved software-register
drawing.  These are register recurrences, not `Casper.HW.Netlist.run` or recursive
`eval`.  The public specification below uses direct input-history indexing.
-/
namespace Casper.SoftwareRegister

universe u v

/-- State immediately before clock `t`; stage zero is the newest register. -/
def registerState {α : Type u} (initial : α) (input : Nat → α) : Nat → Nat → α
  | 0, _ => initial
  | t + 1, 0 => input t
  | t + 1, j + 1 => registerState initial input t j

/-- A zero latency bypass, or the last of `d` unconditional clock registers. -/
def delay {α : Type u} (d : Nat) (initial : α) (input : Nat → α) (t : Nat) : α :=
  match d with
  | 0 => input t
  | j + 1 => registerState initial input t j

theorem registerState_history {α : Type u} (initial : α) (input : Nat → α)
    (t j : Nat) :
    registerState initial input t j =
      if j < t then input (t - (j + 1)) else initial := by
  induction t generalizing j with
  | zero => simp [registerState]
  | succ t ih =>
    cases j with
    | zero => simp [registerState]
    | succ j =>
      rw [registerState, ih]
      by_cases h : j < t
      · have h' : j + 1 < t + 1 := by omega
        have hindex : t - (j + 1) = t + 1 - (j + 1 + 1) := by omega
        rw [ite_eq_left h, ite_eq_left h']
        exact congrArg input hindex
      · have h' : ¬ j + 1 < t + 1 := by omega
        simp [h, h']

/-- The independently indexed history contract for every delay and history. -/
theorem delay_history {α : Type u} (d : Nat) (initial : α) (input : Nat → α)
    (t : Nat) :
    delay d initial input t = if d ≤ t then input (t - d) else initial := by
  cases d with
  | zero => simp [delay]
  | succ j =>
    rw [delay, registerState_history]
    by_cases h : j < t
    · have h' : j + 1 ≤ t := by omega
      simp [h, h']
    · have h' : ¬ j + 1 ≤ t := by omega
      simp [h, h']

theorem delay_map {α : Type u} {β : Type v} (f : α → β) (d : Nat)
    (initial : α) (input : Nat → α) (t : Nat) :
    delay d (f initial) (fun k => f (input k)) t =
      f (delay d initial input t) := by
  simp only [delay_history]
  split <;> rfl

theorem delay_composition {α : Type u} (d e : Nat) (initial : α)
    (input : Nat → α) (t : Nat) :
    delay d initial (delay e initial input) t = delay (d + e) initial input t := by
  simp only [delay_history]
  by_cases hd : d ≤ t
  · by_cases he : e ≤ t - d
    · have hsum : d + e ≤ t := by omega
      have hindex : t - d - e = t - (d + e) := by omega
      simp [hd, he, hsum, hindex]
    · have hsum : ¬ d + e ≤ t := by omega
      simp [hd, he, hsum]
  · have hsum : ¬ d + e ≤ t := by omega
    simp [hd, hsum]

theorem delay_delivery {α : Type u} (d : Nat) (initial : α)
    (input : Nat → α) (t : Nat) :
    delay d initial input (t + d) = input t := by
  simp [delay_history]

theorem delay_startup {α : Type u} (d : Nat) (initial : α)
    (input : Nat → α) (t : Nat) (h : t < d) :
    delay d initial input t = initial := by
  simp [delay_history, show ¬ d ≤ t by omega]

theorem delay_prefix {α : Type u} (d : Nat) (initial : α)
    (input other : Nat → α) (n : Nat) (h : ∀ t, t < n → input t = other t)
    (t : Nat) (ht : t < n) :
    delay d initial input t = delay d initial other t := by
  simp only [delay_history]
  split
  · apply h
    omega
  · rfl

theorem registerState_initial {α : Type u} (initial : α) (input : Nat → α)
    (j : Nat) : registerState initial input 0 j = initial := rfl

theorem registerState_load {α : Type u} (initial : α) (input : Nat → α)
    (t : Nat) : registerState initial input (t + 1) 0 = input t := rfl

theorem registerState_shift {α : Type u} (initial : α) (input : Nat → α)
    (t j : Nat) :
    registerState initial input (t + 1) (j + 1) = registerState initial input t j := rfl

def stageVector {α : Type u} (d : Nat) (initial : α) (input : Nat → α)
    (t : Nat) : List α := (List.range d).map (registerState initial input t)

theorem stageVector_shape {α : Type u} (d : Nat) (initial : α)
    (input : Nat → α) (t : Nat) : (stageVector d initial input t).length = d := by
  simp [stageVector]

/-- The origin is a ghost clock identity, not a hardware valid or reset pin. -/
structure Packet (α : Type u) where
  origin : Option Nat
  value : α
  deriving DecidableEq

abbrev Signal (α : Type u) := Nat → Option (Packet α)

def initialPacket {α : Type u} (value : α) : Option (Packet α) :=
  some ⟨none, value⟩

def tagInput {α : Type u} (input : Nat → Option α) : Signal α :=
  fun t => (input t).map (fun value => ⟨some t, value⟩)

def mapPacket {α : Type u} {β : Type v} (f : α → β)
    (packet : Option (Packet α)) : Option (Packet β) :=
  packet.map (fun p => ⟨p.origin, f p.value⟩)

theorem mapPacket_initial {α : Type u} {β : Type v} (f : α → β) (x : α) :
    mapPacket f (initialPacket x) = initialPacket (f x) := rfl

theorem mapPacket_comp {α β γ : Type} (f : α → β) (g : β → γ)
    (p : Option (Packet α)) :
    mapPacket g (mapPacket f p) = mapPacket (fun x => g (f x)) p := by
  cases p <;> rfl

theorem mapPacket_preserves_origin {α : Type u} {β : Type v} (f : α → β)
    (p : Option (Packet α)) :
    (mapPacket f p).map Packet.origin = p.map Packet.origin := by
  cases p <;> rfl

structure ToOutput where
  gateway : Option (Packet Bits)
  simulation : Option (Packet Frame)
  deriving DecidableEq

def encodeWord (frame : Frame) : Bits := pad32 (pack frame)
def specificationWord (frame : Frame) : Bits := pad32 (packSpec frame)

/-- Reinterpret/concatenate, the user delay, then the stored one-cycle cast. -/
def runToPipelineAt (c : Config) (input : Nat → Option Frame) (t : Nat) : ToOutput :=
  let packed : Signal Bits := fun k => mapPacket pack (tagInput input k)
  let initial := initialPacket (pack (zeroFrame c.fields))
  let delayed := delay c.ioDelay initial packed
  { gateway := delay 1 (initialPacket (pad32 (pack (zeroFrame c.fields))))
      (fun k => mapPacket pad32 (delayed k)) t
    simulation := if c.simPort then
      delay (c.ioDelay + 1) (initialPacket (zeroFrame c.fields)) (tagInput input) t
      else none }

/-- Successful zero-field configurations expose no field interface.  The raw
vendor cleanup order for disconnected gateways is a separate source boundary. -/
def runToAt (c : Config) (input : Nat → Option Frame) (t : Nat) : ToOutput :=
  if c.fields = [] then ⟨none, none⟩ else runToPipelineAt c input t

/-- Closed input-history specification: no register interpreter is called. -/
def toSpecificationAt (c : Config) (input : Nat → Option Frame) (t : Nat) : ToOutput :=
  if c.fields = [] then ⟨none, none⟩ else
  let source := if c.ioDelay + 1 ≤ t then tagInput input (t - (c.ioDelay + 1))
    else initialPacket (zeroFrame c.fields)
  { gateway := mapPacket specificationWord source
    simulation := if c.simPort then source else none }

def runTo (c : Config) (input : Nat → Option Frame) (n : Nat) : List ToOutput :=
  (List.range n).map (runToAt c input)

def toSpecification (c : Config) (input : Nat → Option Frame) (n : Nat) : List ToOutput :=
  (List.range n).map (toSpecificationAt c input)

/-- Gateway input is already a resolved unsigned 32-bit word. -/
def runFromSignalAt (c : Config) (input : Signal Bits) (t : Nat) :
    Option (Packet Frame) :=
  if c.fields = [] then none else
  mapPacket (unpack c.fields)
    (delay c.ioDelay (initialPacket (zeroBits 32)) input t)

def fromSpecificationAt (c : Config) (input : Signal Bits) (t : Nat) :
    Option (Packet Frame) :=
  if c.fields = [] then none else
  mapPacket (unpackSpec c.fields)
    (if c.ioDelay ≤ t then input (t - c.ioDelay)
     else initialPacket (zeroBits 32))

def runFromGatewayAt (c : Config) (input : Nat → Option Bits) (t : Nat) :
    Option (Packet Frame) := runFromSignalAt c (tagInput input) t

private def trimChars (cs : List Char) : List Char :=
  ((cs.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def parseDigitsAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
      if '0' ≤ c ∧ c ≤ '9' then
        parseDigitsAux cs (acc * 10 + (c.toNat - '0'.toNat))
      else none

private def parseNatChars (cs : List Char) : Option Nat :=
  match trimChars cs with
  | [] => none
  | d :: ds =>
      if '0' ≤ d ∧ d ≤ '9' then parseDigitsAux ds (d.toNat - '0'.toNat)
      else none

private def splitComma : List Char → List (List Char)
  | [] => [[]]
  | ',' :: cs => [] :: splitComma cs
  | c :: cs =>
      match splitComma cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

/-- Resolved unsigned decimal register value. The stock dec2hex(n) and
two-argument dec2hex(n, minDigits) masks resolve to n via kernel-reducible
character parsing. Other MATLAB expressions must first be evaluated by the
host, as in gen_block_file.m. Unresolved values do not fabricate zero. -/
def resolvedInit (raw : String) : Option Nat :=
  let cs := trimChars raw.toList
  match cs with
  | 'd' :: 'e' :: 'c' :: '2' :: 'h' :: 'e' :: 'x' :: '(' :: rest =>
      match rest.reverse with
      | ')' :: revInner =>
          match splitComma revInner.reverse with
          | [arg] => parseNatChars arg
          | [arg, width] =>
              match parseNatChars arg, parseNatChars width with
              | some n, some _ => some n
              | _, _ => none
          | _ => none
      | _ => none
  | _ => parseNatChars cs

def initFrame (c : Config) : Option Frame :=
  (resolvedInit c.initVal).bind fun n =>
    if n < 2^32 then some (unpack c.fields ((List.range 32).map n.testBit)) else none

theorem initFrame_shaped (c : Config) (f : Frame) (h : initFrame c = some f)
    (hc : totalWidth c.fields ≤ 32) : Shaped c.fields f := by
  obtain ⟨n, _, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · cases he
    exact unpack_shaped _ _ (by simpa using hc)
  · contradiction

def initSignal (c : Config) : Option (Packet Bits) :=
  (initFrame c).bind fun f => initialPacket (encodeWord f)

/-- Simulation inputs are the already resolved outputs of the RWV converters.
The source's always-unsigned converter selection is recorded in the plan;
raw floating-point conversion and vendor rounding remain outside this domain. -/
def fromSimulationSignal (c : Config) (input : Nat → Option Frame) : Signal Bits :=
  fun t => if c.simPort then mapPacket encodeWord (tagInput input t)
    else initSignal c

def runFromSimulationAt (c : Config) (input : Nat → Option Frame) (t : Nat) :
    Option (Packet Frame) := runFromSignalAt c (fromSimulationSignal c input) t

def runFrom (c : Config) (input : Signal Bits) (n : Nat) : List (Option (Packet Frame)) :=
  (List.range n).map (runFromSignalAt c input)

def fromSpecification (c : Config) (input : Signal Bits) (n : Nat) :
    List (Option (Packet Frame)) := (List.range n).map (fromSpecificationAt c input)

end Casper.SoftwareRegister
