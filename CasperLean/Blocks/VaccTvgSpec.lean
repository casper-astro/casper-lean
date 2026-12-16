import CasperLean.Blocks.VaccTvgModel

/-! Independent public contract: scalar mathematical counter recurrences,
clock delays and timestamped value choices. No definition in this namespace
calls run, step, observe, selectFront, counterPacket, pulseStep or counterStep.
-/
namespace Casper.VaccTvg.Specification

def lag1 (z : α) (f : Nat → α) : Nat → α
  | 0 => z
  | t + 1 => f t

def lag2 (z : α) (f : Nat → α) : Nat → α
  | 0 => z
  | 1 => z
  | t + 2 => f t

def lag4 (z : α) (f : Nat → α) : Nat → α := lag2 z (lag2 z f)
def lag6 (z : α) (f : Nat → α) : Nat → α := lag2 z (lag4 z f)

def runSignal (input : Nat → Input) : Nat → Bool :=
  lag1 false (fun t => bit (input t) 0)

def quota (input : Nat → Input) : Nat → Registers :=
  lag2 {} (fun t => (input t).registers)

structure Counts where
  group : Nat
  pulse : Nat
  total : Nat
  previousParity : Bool
  deriving DecidableEq, Repr

def restarted (input : Nat → Input) (t : Nat) : Bool :=
  runSignal input t && !lag1 false (runSignal input) t

def parityEvent (c : Counts) : Bool := c.pulse.testBit 0 != c.previousParity
def available (input : Nat → Input) (t : Nat) (c : Counts) : Bool :=
  c.total ≤ (quota input t).total.toNat

/-- Integer recurrences for emitted parity events, including reset-created edges.
These count events; they are not idealized requested-pulse quotas. -/
def counts (input : Nat → Input) : Nat → Counts
  | 0 => ⟨1, 0, 1, false⟩
  | t + 1 =>
    let c := counts input t
    { group := if restarted input t || (c.group == (quota input t).period.toNat)
        then 1 else (c.group + 1) % modulus
      pulse := if restarted input t || (c.group == (quota input t).period.toNat)
        then 0 else if runSignal input t && (c.pulse < (quota input t).perGroup.toNat) &&
          available input t c then (c.pulse + 1) % modulus else c.pulse
      total := if restarted input t then 1
        else if parityEvent c && available input t c then (c.total + 1) % modulus
        else c.total
      previousParity := c.pulse.testBit 0 }

def generatedValid (input : Nat → Input) (t : Nat) : Bool :=
  parityEvent (counts input t) && available input t (counts input t)

def selectedSync (input : Nat → Input) (t : Nat) : Bool :=
  if bit (input t) 2 then
    bit (input t) 5 && !lag1 false (fun n => bit (input n) 5) t
  else (input t).sync

def selectedValid (input : Nat → Input) (t : Nat) : Bool :=
  if bit (input t) 2 then generatedValid input t else (input t).valid

def selectedData (cfg : Config) (input : Nat → Input) (t : Nat) : Payload :=
  if bit (input t) 1 then
    ⟨embedWord cfg.format (input t).registers.writeData, .processor t⟩
  else ⟨embedInput cfg.format (input t).dataCode, .external t⟩

def selected (cfg : Config) (input : Nat → Input) (t : Nat) : Packet :=
  ⟨selectedSync input t, selectedData cfg input t, selectedValid input t, some t⟩

/-- Number of selected valid clocks since the latest selected sync. The reset
clock is excluded even when it is valid. There is no bound on operation length. -/
def eventsSinceSync (sync valid : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then 0 else eventsSinceSync sync valid t + if valid t then 1 else 0

def counterPosition (cfg : Config) (input : Nat → Input) (t : Nat) : Nat :=
  eventsSinceSync (lag2 false (selectedSync input))
    (lag2 false (selectedValid input)) t % cfg.length

def vectorPosition (cfg : Config) (input : Nat → Input) (t : Nat) : Nat :=
  eventsSinceSync (lag4 false (selectedSync input))
    (lag4 false (selectedValid input)) t % cfg.length

def counterData (cfg : Config) (input : Nat → Input) (t : Nat) : Payload :=
  if lag2 false (fun n => bit (input n) 4) t then
    ⟨(counterPosition cfg input t : Int) * pow2 (wordShift cfg.format),
      .counter t (counterPosition cfg input t)⟩
  else lag2 emptyPayload (selectedData cfg input) t

def compared (cfg : Config) (input : Nat → Input) : Nat → Bool :=
  lag1 false (fun t => vectorPosition cfg input t == (input t).registers.location.toNat)

def counterSelected (cfg : Config) (input : Nat → Input) (t : Nat) : Packet :=
  { lag2 emptyPacket (selected cfg input) t with data := counterData cfg input t }

def replacementValue (cfg : Config) (input : Nat → Input) (t : Nat) : Payload :=
  ⟨embedWord cfg.format (input t).registers.vectorValue, .vector t⟩

/-- Full public result, retaining independent event identity even on replacement
and invalid cycles. Selection instants are deliberately different. -/
def result (cfg : Config) (input : Nat → Input) (t : Nat) : Packet :=
  { sync := lag6 false (selectedSync input) t
    valid := lag6 false (selectedValid input) t
    event := lag6 none (fun n => some n) t
    data := if bit (input t) 3 && compared cfg input t then
      lag2 emptyPayload (replacementValue cfg input) t
    else lag4 emptyPayload (counterData cfg input) t }

end Casper.VaccTvg.Specification
