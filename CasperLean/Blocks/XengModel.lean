import CasperLean.Blocks.XengConfig
import CasperLean.Blocks.XengSource
import CasperLean.Blocks.XengMetadata

/-! The represented xeng circuit composes the accepted child interpreters.
The feedback source is evaluated independently along the delayed antenna path;
XengContract proves it is exactly the last baseline's first output, closing the
cycle rather than taking an unexplained feedback history as an input. -/
namespace Casper.Xeng

abbrev AntennaWord (c : Config) := BitVec ((c.bits + c.bits) + (c.bits + c.bits))
abbrev AccumulatorWord (c : Config) :=
  BitVec (DualPolCmac.quadWidth (DualPolCmac.chainWordWidth (AutoTap.childConfig (autoConfig c))))

structure Input (c : Config) where
  ant : AntennaWord c
  sync : Bool
  windowValid : Bool
  mcnt : HW.TV

/-- Seven actual cascade channels. Optional sync is the accepted baseline
interpreter's typed-word convention; the composed engine proves it is present. -/
structure TapBus (c : Config) where
  delayed : AntennaWord c
  nonDelayed : AntennaWord c
  endData : AntennaWord c
  acc : AccumulatorWord c
  valid : Bool
  reset : Bool
  sync : Option HW.TV

structure Startup (c : Config) where
  auto : AutoTap.Startup (autoConfig c) ((c.bits + c.bits) + (c.bits + c.bits))
  baseline : (j : Nat) → CasperLean.BaselineTap.Startup (baselineConfig c j)
  windowRise : Bool
  windowFall : Bool

def zeroStartup (c : Config) : Startup c :=
  { auto := AutoTap.zeroStartup (autoConfig c) _
    baseline := fun j =>
      ⟨⟨0, 0, 0, 0, false⟩, DualPolCmac.zeroStartup (CasperLean.BaselineTap.childConfig (baselineConfig c j))⟩
    windowRise := false, windowFall := false }

def forwardAntenna (c : Config) (initial : AntennaWord c)
    (input : Nat → AntennaWord c) : Nat → AntennaWord c
  | 0 => initial
  | t + 1 => CasperLean.BaselineTap.Delay.word (decide (c.useBramDelay ≠ 0))
      c.accLen c.bramLatency.toNat _ input t

def specifiedForward (c : Config) (initial : AntennaWord c)
    (input : Nat → AntennaWord c) : Nat → AntennaWord c
  | 0 => initial
  | t + 1 => if t < c.accLen then 0 else input (t - c.accLen)

def antennaPath (c : Config) (initial : Startup c) (input : Nat → Input c) :
    Nat → Nat → AntennaWord c
  | 0 => fun t => (input t).ant
  | j + 1 => forwardAntenna c (initial.baseline j).registers.delayed (antennaPath c initial input j)

def antennaHistory (c : Config) (initial : Startup c) (input : Nat → Input c) :
    Nat → Nat → AntennaWord c
  | 0 => fun t => (input t).ant
  | j + 1 => specifiedForward c (initial.baseline j).registers.delayed (antennaHistory c initial input j)

def autoInput (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    AutoTap.Input (autoConfig c) ((c.bits + c.bits) + (c.bits + c.bits)) :=
  ⟨(input t).ant, (input t).ant, antennaPath c initial input (baselineCount c) t,
    0, false, (input t).sync⟩

def specifiedAutoInput (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) :
    AutoTap.Input (autoConfig c) ((c.bits + c.bits) + (c.bits + c.bits)) :=
  ⟨(input t).ant, (input t).ant, antennaHistory c initial input (baselineCount c) t,
    0, false, (input t).sync⟩

def fromAuto (c : Config)
    (out : AutoTap.Output (autoConfig c) ((c.bits + c.bits) + (c.bits + c.bits))) : TapBus c :=
  ⟨out.aDelOut, out.aNdelOut, out.aEndOut, out.accOut.setWidth _, out.validOut,
    out.rstOut, some (SampleAndHold.bit out.syncOut)⟩

def baselineInput (c : Config) (j : Nat) (bus : TapBus c) : CasperLean.BaselineTap.Input (baselineConfig c j) :=
  ⟨bus.delayed, bus.nonDelayed, bus.endData, bus.acc, bus.valid, bus.reset, bus.sync⟩

def fromBaseline (c : Config) (j : Nat)
    (out : CasperLean.BaselineTap.Output (baselineConfig c j)) : TapBus c :=
  ⟨out.aDelOut, out.aNdelOut, out.aEndOut, out.accOut.setWidth _, out.validOut, out.rstOut, out.syncOut⟩

def tapTrace (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Nat → TapBus c
  | 0 => fun t => fromAuto c (AutoTap.wiredExecute (autoConfig c) initial.auto (autoInput c initial input) t)
  | j + 1 => fun t => fromBaseline c j (CasperLean.BaselineTap.execute (baselineConfig c j)
      (initial.baseline j) (fun k => baselineInput c j (tapTrace c initial input j k)) t)

/-- An independent staged history contract: the antenna history, reset-epoch
selection, exact CMAC sum specification and chronological loop specification
are used; no engine or tap execution occurs in this definition. -/
def tapSpecification (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → Nat → TapBus c
  | 0 => fun t => fromAuto c (AutoTap.specification (autoConfig c) initial.auto
      (specifiedAutoInput c initial input) t)
  | j + 1 => fun t => fromBaseline c j (CasperLean.BaselineTap.specification (baselineConfig c j)
      (initial.baseline j) (fun k => baselineInput c j (tapSpecification c initial input j k)) t)

def finalTap (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → TapBus c :=
  tapTrace c initial input (baselineCount c)

def specifiedFinalTap (c : Config) (initial : Startup c) (input : Nat → Input c) : Nat → TapBus c :=
  tapSpecification c initial input (baselineCount c)

def busSync {c : Config} (bus : TapBus c) : Bool := (bus.sync.map SampleAndHold.low).getD false

def windowTrace (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Bool :=
  (WindowDelay.run (windowLag c) initial.windowRise initial.windowFall (fun k => (input k).windowValid) t).q

def windowSpecification (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Bool :=
  WindowDelay.contractOutput (windowLag c)
    (WindowDelay.risingEvents initial.windowRise (fun k => (input k).windowValid))
    (WindowDelay.fallingEvents initial.windowFall (fun k => (input k).windowValid)) t

/-- Slice the actual packed accumulator bus at the descrambler's own stride.
This deliberately retains the source mismatch at non-power accumulation sizes. -/
def generalInput (c : Config) (tap : Nat → TapBus c) (window : Nat → Bool) (t : Nat) :
    CasperLean.Blocks.XengDescramble.Input (CasperLean.Blocks.XengDescramble.Circuit.Payload (generalConfig c)) :=
  ⟨fun k => (tap t).acc.extractLsb'
      ((7 - k.val) * CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c))
      (CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c)),
    (tap t).valid, busSync (tap t), window t⟩

def fourInput (c : Config) (tap : Nat → TapBus c) (window : Nat → Bool) (t : Nat) :
    Blocks.XengDescramble4Ant.Input (fourConfig c) :=
  ⟨fun k => (tap t).acc.extractLsb' ((7 - k.val) * (fourConfig c).laneBits) (fourConfig c).laneBits,
    (tap t).valid, busSync (tap t), window t⟩

def generalInputs (c : Config) (initial : Startup c) (input : Nat → Input c) :=
  generalInput c (finalTap c initial input) (windowTrace c initial input)
def fourInputs (c : Config) (initial : Startup c) (input : Nat → Input c) :=
  fourInput c (finalTap c initial input) (windowTrace c initial input)
def specifiedGeneralInputs (c : Config) (initial : Startup c) (input : Nat → Input c) :=
  generalInput c (specifiedFinalTap c initial input) (windowSpecification c initial input)
def specifiedFourInputs (c : Config) (initial : Startup c) (input : Nat → Input c) :=
  fourInput c (specifiedFinalTap c initial input) (windowSpecification c initial input)

abbrev CorrelationOutput (c : Config) :=
  Sum (Blocks.XengDescramble4Ant.Output (fourConfig c))
    (CasperLean.Blocks.XengDescramble.Circuit.Output (generalConfig c))

def correlation (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : CorrelationOutput c :=
  if antennas c = 4 then .inl (Blocks.XengDescramble4Ant.execute (fourConfig c) (fourInputs c initial input) t)
  else .inr (CasperLean.Blocks.XengDescramble.Circuit.run (generalConfig c) (generalInputs c initial input) t).output

def correlationSync {c : Config} : CorrelationOutput c → Bool
  | .inl out => out.syncOut
  | .inr out => out.sync

def correlationValid {c : Config} : CorrelationOutput c → Bool
  | .inl out => out.validOut
  | .inr out => out.valid

def metadataControls (c : Config) (initial : Startup c) (input : Nat → Input c) : Metadata.Controls :=
  ⟨fun t => (input t).sync,
    fun t => busSync (finalTap c initial input t),
    fun t => correlationSync (correlation c initial input t)⟩

structure Output (c : Config) where
  acc : CorrelationOutput c
  mcnt : Option HW.TV

def Output.valid {c : Config} (out : Output c) : Bool := correlationValid out.acc
def Output.sync {c : Config} (out : Output c) : Bool := correlationSync out.acc

def execute (c : Config) (initial : Startup c) (input : Nat → Input c) (t : Nat) : Output c :=
  ⟨correlation c initial input t,
    Metadata.execute (holdConfig c) (metadataControls c initial input) (fun k => (input k).mcnt) t⟩

def run (c : Config) (initial : Startup c) (input : Nat → Input c) (length : Nat) : List (Output c) :=
  (List.range length).map (execute c initial input)

def sourceParameters (c : Config) : Source.Parameters :=
  ⟨c.rawAnts, antennas c, c.bits, c.accLen, c.addLatency, c.multLatency,
    c.bramLatency, c.useBramDelay, c.multTypes, c.demux.factor⟩

def sourceGraph (c : Config) : Source.SourceGraph :=
  Source.generatedGraph (sourceParameters c) (if antennas c = 4 then .fourAnt else .general)

theorem run_length (c : Config) (initial : Startup c) (input : Nat → Input c) (length : Nat) :
    (run c initial input length).length = length := by simp [run]

theorem raw_slice_general (c : Config) (tap : Nat → TapBus c) (window : Nat → Bool) (t : Nat) (k : Fin 8) :
    (generalInput c tap window t).acc k = (tap t).acc.extractLsb'
      ((7 - k.val) * CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c))
      (CasperLean.Blocks.XengDescramble.inputWidth (generalConfig c)) := rfl

theorem raw_slice_four (c : Config) (tap : Nat → TapBus c) (window : Nat → Bool) (t : Nat) (k : Fin 8) :
    (fourInput c tap window t).acc k =
      (tap t).acc.extractLsb' ((7 - k.val) * (fourConfig c).laneBits) (fourConfig c).laneBits := rfl

end Casper.Xeng
