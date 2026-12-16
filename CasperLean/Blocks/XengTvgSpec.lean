import CasperLean.Blocks.XengTvg

/-!
Independent public clock-index specification for the resolved xeng_tvg family.
The specification uses clock subtraction and unbounded event counts. It does not
invoke the executable delay, counter, edge detector, mux, or circuit interpreter.
-/

namespace Casper.Blocks.XengTvg.Specification

/-- Mathematical look-back, with an explicit prehistory value. -/
def past (latency : Nat) (initial : α) (signal : Stream α) (clock : Nat) : α :=
  if latency ≤ clock then signal (clock - latency) else initial

/-- Number of enabled events since the last reset, before this clock.
Reset removes the prior epoch even if enable is asserted at the same clock. -/
def epochs (reset enable : Stream Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else epochs reset enable t + if enable t then 1 else 0

def useGenerator (input : Stream (Input f)) (t : Nat) : Bool :=
  past 2 false (fun k => decide ((input k).selector ≠ 0)) t

/-- Absolute clock formula for the always-running sync counter, including s=0. -/
def syncValue (c : Config) (t : Nat) : Nat :=
  (2 ^ c.syncPeriod + 2 ^ (c.syncPeriod + 1) - 2 + t) % 2 ^ (c.syncPeriod + 1)

def syncBit (c : Config) (t : Nat) : Bool :=
  decide (syncValue c t / 2 ^ c.syncPeriod % 2 = 1)

def syncPulse (c : Config) (t : Nat) : Bool :=
  syncBit c t ^^ past 1 false (syncBit c) t

def syncSelected (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Bool :=
  if useGenerator input t then syncPulse c t else (input t).sync

def validSelected (input : Stream (Input f)) (t : Nat) : Bool :=
  if useGenerator input t then true else (input t).valid

/-- Number of completed clocks after the latest selected sync, or since startup. -/
def elapsed (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Nat :=
  epochs (syncSelected c input) (fun _ => true) t

def integrationValue (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Nat :=
  elapsed c input t % 2 ^ (c.xIntBits + 1)

def integrationBit (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Bool :=
  decide (integrationValue c input t / 2 ^ c.xIntBits % 2 = 1)

def antennaPulse (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Bool :=
  integrationBit c input t ^^ past 1 false (integrationBit c input) t

/-- Unbounded identity of the enabled antenna event within its reset epoch. -/
def phase (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Nat :=
  epochs (past 1 false (syncSelected c input)) (antennaPulse c input) t

def upValue (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Nat :=
  phase c input t % 16

def rowValue (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Nat :=
  phase c input t % 8

def downValue (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Nat :=
  (15 + 15 * phase c input t) % 16

/-- Independent stored-integer decoding and common-format scaling. -/
def inputNumerator (f : Format) (bits : BitVec f.width) : Int :=
  (if f.signed && decide (2 ^ (f.width - 1) ≤ bits.toNat)
    then Int.ofNat bits.toNat - Int.ofNat (2 ^ f.width)
    else Int.ofNat bits.toNat) *
      Int.ofNat (2 ^ (Int.ofNat f.binPt.toNat - f.binPt).toNat)

def codeNumerator (f : Format) (code : Nat) : Int :=
  Int.ofNat code * Int.ofNat (2 ^ f.binPt.toNat)

def passPacket (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Packet :=
  ⟨inputNumerator c.dataFormat (input t).data, .input t⟩

/-- Positional weights, independent of the executable concat nesting. -/
def ramp (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Packet :=
  ⟨codeNumerator c.dataFormat (4112 * upValue c input t + 257 * downValue c input t),
    .ramp t⟩

def fixed (c : Config) : Packet :=
  ⟨codeNumerator c.dataFormat (4096 * c.constantNibble.val + 2638), .constant⟩

/- The table packet is stated separately from the selector case partition. -/
def tablePacketAt (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Packet :=
  ⟨codeNumerator c.dataFormat
      (((input t).registers ⟨phase c input t % 8, Nat.mod_lt _ (by decide)⟩).toNat % 65536),
    .table t (phase c input t % 8)⟩

/-- All selector codes, including modeled absent data for unused codes. -/
def choice (selector : Nat) (pass ramp fixed table : Packet) : Option Packet :=
  if selector = 0 then some pass
  else if selector = 1 then some ramp
  else if selector = 2 then some fixed
  else if selector = 3 then some table
  else none

/-- The two initial data clocks and the exact mode-dependent source clock. -/
def data (c : Config) (input : Stream (Input c.dataFormat)) : Nat → Option Packet
  | 0 => some ⟨0, .startup⟩
  | 1 => some ⟨0, .startup⟩
  | k + 2 => choice (input k).selector
      (past 1 ⟨0, .startup⟩ (passPacket c input) k)
      (ramp c input k) (fixed c) (tablePacketAt c input k)

def output (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : Output :=
  ⟨past 3 false (syncSelected c input) t,
    data c input t,
    past 3 false (validSelected input) t⟩

/-- Public statement of the source counters, delayed controls, and outputs. -/
def state (c : Config) (input : Stream (Input c.dataFormat)) (t : Nat) : CircuitState :=
  ⟨syncValue c t, integrationValue c input t,
    upValue c input t, rowValue c input t, downValue c input t,
    past 1 0 (fun k => (input k).selector) t, useGenerator input t,
    past 1 false (integrationBit c input) t,
    past 1 false (syncBit c) t,
    output c input t⟩

theorem past_zero (initial : α) (signal : Stream α) (t : Nat) :
    past 0 initial signal t = signal t := by simp [past]

theorem epochs_zero (reset enable : Stream Bool) : epochs reset enable 0 = 0 := rfl

theorem epochs_reset (reset enable : Stream Bool) (t : Nat) (h : reset t = true) :
    epochs reset enable (t + 1) = 0 := by simp [epochs, h]

theorem epochs_advance (reset enable : Stream Bool) (t : Nat)
    (hr : reset t = false) (he : enable t = true) :
    epochs reset enable (t + 1) = epochs reset enable t + 1 := by
  simp [epochs, hr, he]

theorem epochs_hold (reset enable : Stream Bool) (t : Nat)
    (hr : reset t = false) (he : enable t = false) :
    epochs reset enable (t + 1) = epochs reset enable t := by
  simp [epochs, hr, he]

end Casper.Blocks.XengTvg.Specification
