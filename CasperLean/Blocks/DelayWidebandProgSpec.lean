import CasperLean.Blocks.DelayWidebandProgModel
import CasperLean.Blocks.BarrelSwitcherSpec

/-!
Independent input-history contract. The parent register value is selected by a
backwards search for the last load. Pipelines are indexed lookups, and RAM
values come from the accepted children's latest-writer/last-visit contracts.
No definition in this file executes a parent or child state transition.
-/
namespace Casper.DelayWidebandProg

/-- Most recent load strictly before the observation edge. -/
def lastLoad (xs : Nat → Input α) : Nat → Option Nat
  | 0 => none
  | t + 1 => if (xs t).load then some t else lastLoad xs t

def registerSpec (seed : ControlState) (xs : Nat → Input α) (t : Nat) : Nat :=
  match lastLoad xs t with
  | none => seed.delayReg
  | some k => (xs k).delay

def adderSpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) : Nat :=
  if t = 0 then seed.adder
  else min (registerSpec seed xs (t - 1)) (cap c) + offset c

def effectiveSpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) : Nat :=
  if c.singlePort then adderSpec c seed xs t else min (registerSpec seed xs t) (cap c)

def quotientSpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) : Nat :=
  (effectiveSpec c seed xs t / lanes c) % depth c

def remainderSpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) : Nat :=
  effectiveSpec c seed xs t % lanes c

def carrySpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t lane : Nat) : Bool :=
  decide (0 < lane ∧ lanes c - 1 - lane < remainderSpec c seed xs t)

def addressSpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t lane : Nat) : Nat :=
  if lane = 0 then quotientSpec c seed xs t
  else (quotientSpec c seed xs t + if carrySpec c seed xs t lane then 1 else 0) % depth c

/-- A pipeline register at index i contains exactly the input from i+1 clocks
ago, or the corresponding explicit startup register. -/
def pipelineSpec {β : Type} (initial : Nat → β) (history : Nat → β)
    (t i : Nat) : β :=
  if i < t then history (t - (i + 1)) else initial (i - t)

def delayed {β : Type} (latency : Nat) (initial : Nat → β)
    (history : Nat → β) (t : Nat) : β :=
  if latency ≤ t then history (t - latency) else initial (latency - t - 1)

/-- Backwards lookup by accepted edges. Stalls consume no history slots. -/
def enabledHistory {β : Type} (c : RuntimeConfig) (xs : Nat → Input α)
    (initial history : Nat → β) : Nat → Nat → β
  | 0, i => initial i
  | t+1, i =>
    if !c.async || (xs t).enable then
      if i = 0 then history t else enabledHistory c xs initial history t (i-1)
    else enabledHistory c xs initial history t i

def Continuous (c : RuntimeConfig) (xs : Nat → Input α) : Prop :=
  ∀ t, (!c.async || (xs t).enable) = true

def controlSpec (c : RuntimeConfig) (seed : ControlState)
    (xs : Nat → Input α) (t : Nat) : ControlState where
  delayReg := registerSpec seed xs t
  adder := adderSpec c seed xs t
  selectorPipe := enabledHistory c xs seed.selectorPipe (remainderSpec c seed xs) t
  syncPipe := pipelineSpec seed.syncPipe (fun k => (xs k).sync) t
  enablePipe := enabledHistory c xs seed.enablePipe (fun k => (xs k).enable) t

def spControlSpec (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane t : Nat) : Casper.DelayBramProg.Control :=
  Casper.DelayBramProg.Control.ofInt (addressSpec c seed.control xs t lane)

def dpInputSpec (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane t : Nat) : CasperLean.DelayBramProgDp.Input (Sample α) :=
  ⟨inputSample xs t lane, addressSpec c seed.control xs t lane, (xs t).enable⟩

def bankSpec (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t lane : Nat) : Option (Sample α) :=
  if c.singlePort then
    some (Casper.DelayBramProg.contractOutput (spConfig c) (initialSample zero) (seed.sp lane)
      (spControlSpec c seed xs lane) (fun k => inputSample xs k lane) t)
  else CasperLean.DelayBramProgDp.publicContract (dpConfig c) (initialSample zero)
    (dpInputSpec c seed xs lane) t

def barrelInputSpec (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) : Casper.Blocks.BarrelSwitcher.Input (Option (Sample α)) where
  sel := enabledHistory c xs seed.control.selectorPipe (remainderSpec c seed.control xs) t
    (selectorLatency c - 1)
  sync := delayed (syncLatency c) seed.control.syncPipe (fun k => (xs k).sync) t
  en := (xs t).enable && enabledHistory c xs seed.control.enablePipe
    (fun k => (xs k).enable) t (syncLatency c - 1)
  data := fun lane => bankSpec c zero seed xs t (reverseLane c lane)

/-- Closed public contract, including startup and each distinct input event. -/
def contract (c : RuntimeConfig) (zero : α) (seed : Seed α)
    (xs : Nat → Input α) (t : Nat) : Output α where
  sync := (Casper.Blocks.BarrelSwitcher.spec (barrelConfig c) seed.barrel
    (barrelInputSpec c zero seed xs) t).syncOut
  valid := (Casper.Blocks.BarrelSwitcher.spec (barrelConfig c) seed.barrel
    (barrelInputSpec c zero seed xs) t).dvalid
  data := fun lane => (Casper.Blocks.BarrelSwitcher.spec (barrelConfig c) seed.barrel
    (barrelInputSpec c zero seed xs) t).data (reverseLane c lane)

/-- Input-only service relation: a single-port read revisits its event's address
next; a dual-port read sees its event as the most recent writer. -/
def BankService (c : RuntimeConfig) (seed : Seed α) (xs : Nat → Input α)
    (lane event readTime : Nat) : Prop :=
  if c.singlePort then
    Casper.DelayBramProg.origin (Casper.DelayBramProg.addressAt (spConfig c)
      (seed.sp lane) (spControlSpec c seed xs lane)) readTime = some event
  else Continuous c xs ∧ CasperLean.DelayBramProgDp.LatestAt (dpConfig c) (dpInputSpec c seed xs lane)
    readTime (CasperLean.DelayBramProgDp.readAddress (dpConfig c)
      (dpInputSpec c seed xs lane) readTime) event

theorem registerSpec_succ (seed : ControlState) (xs : Nat → Input α) (t : Nat) :
    registerSpec seed xs (t + 1) = if (xs t).load then (xs t).delay else registerSpec seed xs t := by
  cases h : (xs t).load <;> simp [registerSpec, lastLoad, h]

theorem pipelineSpec_zero {β : Type} (initial : Nat → β) (history : Nat → β) :
    pipelineSpec initial history 0 = initial := by
  funext i
  simp [pipelineSpec]

end Casper.DelayWidebandProg
