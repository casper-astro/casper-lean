import CasperLean.Blocks.DelayBramProg
import CasperLean.Blocks.DelayBramProgDpModel
import CasperLean.Blocks.BarrelSwitcherModel

/-!
Executable hierarchical interpretation of the populated named-port drawing.
Each child is an accepted register/memory interpreter. `run` executes the barrel
on the outputs of the selected memory bank; `controlRun` executes every parent
control register. This is a finite-prefix hierarchical interpreter, not
Netlist.run, recursive eval, MATLAB execution, or a vendor simulation.

The SP adder uses widened addition. The single-lane branch bypasses the
barrel entirely at the public interface. The inactive child interpreters
are total mathematical extensions only.
-/
namespace Casper.DelayWidebandProg


structure RuntimeConfig where
  n : Nat
  ramBits : Nat
  bramLatency : Nat
  singlePort : Bool
  async : Bool
  deriving DecidableEq

def lanes (c : RuntimeConfig) : Nat := 2 ^ c.n

def depth (c : RuntimeConfig) : Nat := 2 ^ c.ramBits

/-- The mask width is the exponent of the rounded frame count. DP needs
one more bit for the inclusive quotient and the carry into the next frame. -/
def addressBits (c : RuntimeConfig) : Nat := c.ramBits + (if c.singlePort then 0 else 1)

def addressDepth (c : RuntimeConfig) : Nat := 2 ^ addressBits c

def offset (c : RuntimeConfig) : Nat := (c.bramLatency + 1) * lanes c

def cap (c : RuntimeConfig) : Nat := depth c * lanes c - offset c - 1

def selectorLatency (c : RuntimeConfig) : Nat :=
  if c.singlePort then c.bramLatency + 2 else c.bramLatency + 1

def syncLatency (c : RuntimeConfig) : Nat :=
  c.bramLatency + 1

def spConfig (c : RuntimeConfig) : Casper.DelayBramProg.Config := ⟨c.ramBits, c.bramLatency⟩

def dpConfig (c : RuntimeConfig) : CasperLean.DelayBramProgDp.Config := ⟨c.ramBits, c.bramLatency, c.async⟩

def barrelConfig (c : RuntimeConfig) : Casper.Blocks.BarrelSwitcher.Config := ⟨c.n, c.async, c.n⟩

/-- Source-shaped populated domain; definitions remain total on mathematical
extensions, without claiming that those extensions are drawable vendor blocks. -/
def SourceLegal (c : RuntimeConfig) : Prop :=
  c.n ≤ 52 ∧ c.n + c.ramBits ≤ 53 ∧ 0 < c.ramBits ∧
  0 < c.bramLatency ∧ c.bramLatency < 2^53 ∧
  (c.singlePort = true → c.async = false ∧ c.bramLatency + 1 < depth c)

structure Input (α : Type) where
  delay : Nat
  load : Bool
  sync : Bool
  enable : Bool
  data : Nat → α

/-- Ghost origin is independent of payload equality and is not a hardware port. -/
structure Sample (α : Type) where
  origin : Option (Nat × Nat)
  value : α
  deriving DecidableEq

def initialSample (zero : α) : Sample α := ⟨none, zero⟩

def inputSample (xs : Nat → Input α) (t lane : Nat) : Sample α :=
  ⟨some (t, lane), (xs t).data lane⟩

structure ControlState where
  delayReg : Nat
  adder : Nat
  selectorPipe : Nat → Nat
  syncPipe : Nat → Bool
  enablePipe : Nat → Bool

structure Seed (α : Type) where
  control : ControlState
  sp : Nat → Casper.DelayBramProg.Seed
  barrel : Casper.Blocks.BarrelSwitcher.State (Option (Sample α))

def effective (c : RuntimeConfig) (s : ControlState) : Nat :=
  if c.singlePort then s.adder else s.delayReg

def quotient (c : RuntimeConfig) (s : ControlState) : Nat :=
  (effective c s / lanes c) % addressDepth c

def remainder (c : RuntimeConfig) (s : ControlState) : Nat :=
  effective c s % lanes c

/-- Literal threshold 2^n-1-lane; Convert is combinational. -/
def carryBit (c : RuntimeConfig) (s : ControlState) (lane : Nat) : Bool :=
  decide (0 < lane ∧ lanes c - 1 - lane < remainder c s)

def laneAddress (c : RuntimeConfig) (s : ControlState) (lane : Nat) : Nat :=
  if lane = 0 then quotient c s
  else (quotient c s + if carryBit c s lane then 1 else 0) % addressDepth c

def shift {β : Type} (sample : β) (registers : Nat → β) (i : Nat) : β :=
  if i = 0 then sample else registers (i - 1)

def tap {β : Type} (latency : Nat) (registers : Nat → β) (sample : β) : β :=
  if latency = 0 then sample else registers (latency - 1)

/-- The zero-latency comparator and mux operate on the same registered word. -/
def controlStep (c : RuntimeConfig) (s : ControlState) (x : Input α) : ControlState where
  delayReg := if x.load then x.delay else s.delayReg
  adder := (if s.delayReg ≤ cap c then s.delayReg else cap c) + offset c
  selectorPipe := if !c.async || x.enable then shift (remainder c s) s.selectorPipe else s.selectorPipe
  syncPipe := shift x.sync s.syncPipe
  enablePipe := if !c.async || x.enable then shift x.enable s.enablePipe else s.enablePipe

def controlRun (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) : Nat → ControlState
  | 0 => seed
  | t + 1 => controlStep c (controlRun c seed xs t) (xs t)

def spControl (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane t : Nat) : Casper.DelayBramProg.Control :=
  Casper.DelayBramProg.Control.ofInt (laneAddress c (controlRun c seed.control xs t) lane)

def dpInput (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane t : Nat) : CasperLean.DelayBramProgDp.Input (Sample α) :=
  ⟨inputSample xs t lane, laneAddress c (controlRun c seed.control xs t) lane,
    (xs t).enable⟩

def spRun (c : RuntimeConfig) (zero : α) (seed : Seed α) (xs : Nat → Input α)
    (lane t : Nat) : Casper.DelayBramProg.State (Sample α) :=
  Casper.DelayBramProg.execute (spConfig c) (initialSample zero) (seed.sp lane)
    (spControl c seed xs lane) (fun k => inputSample xs k lane) t

def dpRun (c : RuntimeConfig) (zero : α) (seed : Seed α) (xs : Nat → Input α)
    (lane t : Nat) : CasperLean.DelayBramProgDp.State (dpConfig c) (Sample α) :=
  CasperLean.DelayBramProgDp.run (dpConfig c) (initialSample zero) (dpInput c seed xs lane) t

/-- Only the selected memory implementation contributes to execution. -/
def bankOutput (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t lane : Nat) : Option (Sample α) :=
  if c.singlePort then some (Casper.DelayBramProg.observe (spConfig c) (spRun c zero seed xs lane t))
  else (CasperLean.DelayBramProgDp.output (dpConfig c) (dpRun c zero seed xs lane t)).map CasperLean.DelayBramProgDp.Cell.data

/-- Parent reverses lane order both into and out of barrel_switcher. -/
def reverseLane (c : RuntimeConfig) (lane : Nat) : Nat := lanes c - 1 - lane

def barrelInput (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) : Casper.Blocks.BarrelSwitcher.Input (Option (Sample α)) where
  sel := tap (selectorLatency c) (controlRun c seed.control xs t).selectorPipe
    (remainder c (controlRun c seed.control xs t))
  sync := tap (syncLatency c) (controlRun c seed.control xs t).syncPipe (xs t).sync
  en := (xs t).enable && tap (syncLatency c) (controlRun c seed.control xs t).enablePipe (xs t).enable
  data := fun lane => bankOutput c zero seed xs t (reverseLane c lane)

/-- The final stage of the hierarchical executable circuit. Upstream states are
computed by `controlRun`, `spRun` or `dpRun` on the same finite input prefix. -/
def run (c : RuntimeConfig) (zero : α) (seed : Seed α) (xs : Nat → Input α)
    (t : Nat) : Casper.Blocks.BarrelSwitcher.State (Option (Sample α)) :=
  Casper.Blocks.BarrelSwitcher.run (barrelConfig c) seed.barrel (barrelInput c zero seed xs) t

structure Output (α : Type) where
  sync : Bool
  valid : Option Bool
  data : Nat → Option (Sample α)

def observe (c : RuntimeConfig) (s : Casper.Blocks.BarrelSwitcher.State (Option (Sample α))) : Output α where
  sync := (Casper.Blocks.BarrelSwitcher.output (barrelConfig c) s).syncOut
  valid := (Casper.Blocks.BarrelSwitcher.output (barrelConfig c) s).dvalid
  data := fun lane => (Casper.Blocks.BarrelSwitcher.output (barrelConfig c) s).data (reverseLane c lane)

def outputAt (c : RuntimeConfig) (zero : α) (seed : Seed α) (xs : Nat → Input α)
    (t : Nat) : Output α :=
  if c.n = 0 then
    let x := barrelInput c zero seed xs t
    ⟨x.sync, if c.async then some x.en else none, bankOutput c zero seed xs t⟩
  else observe c (run c zero seed xs t)

theorem control_load_priority (c : RuntimeConfig) (s : ControlState) (x : Input α) :
    (controlStep c s x).delayReg = (if x.load then x.delay else s.delayReg) ∧
    (controlStep c s x).adder = min s.delayReg (cap c) + offset c := by
  simp [controlStep, Nat.min_def]

theorem control_registers_exact (c : RuntimeConfig) (s : ControlState) (x : Input α) :
    controlStep c s x =
      ⟨if x.load then x.delay else s.delayReg,
       (if s.delayReg ≤ cap c then s.delayReg else cap c) + offset c,
       if !c.async || x.enable then shift (effective c s % lanes c) s.selectorPipe else s.selectorPipe,
       shift x.sync s.syncPipe,
       if !c.async || x.enable then shift x.enable s.enablePipe else s.enablePipe⟩ := rfl

theorem control_hold (c : RuntimeConfig) (s : ControlState) (x : Input α)
    (h : x.load = false) : (controlStep c s x).delayReg = s.delayReg := by
  simp [controlStep, h]

theorem run_succ (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) :
    run c zero seed xs (t + 1) = Casper.Blocks.BarrelSwitcher.step (barrelConfig c)
      (run c zero seed xs t) (barrelInput c zero seed xs t) := rfl

theorem reverseLane_bound (c : RuntimeConfig) (lane : Nat) :
    reverseLane c lane < lanes c := by
  have h : 0 < lanes c := Nat.pow_pos (by decide)
  unfold reverseLane
  omega

theorem dimensions_exact (c : RuntimeConfig) :
    lanes c = 2^c.n ∧ depth c = 2^c.ramBits ∧
    offset c = (c.bramLatency+1) * 2^c.n ∧
    cap c = 2^c.ramBits * 2^c.n - (c.bramLatency+1) * 2^c.n - 1 ∧
    spConfig c = ⟨c.ramBits,c.bramLatency⟩ ∧
    dpConfig c = ⟨c.ramBits,c.bramLatency,c.async⟩ ∧
    barrelConfig c = ⟨c.n,c.async,c.n⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem load_strobe (c : RuntimeConfig) (s : ControlState) (xs : Nat → Input α) (t : Nat) :
    (controlRun c s xs (t+1)).delayReg =
      if (xs t).load then (xs t).delay else (controlRun c s xs t).delayReg := rfl

end Casper.DelayWidebandProg
