import CasperLean.Blocks.Cmult4bitBrCircuit

/- Finite register banks, source-routed ROM/adder execution, and their stream bridge.
   `none` means that no external input event has reached a register. It is not a
   physical valid signal, voltage, or a claim about AddSub power-up contents. -/
namespace Casper.Cmult4bitBr

abbrev Packet (α : Type) := Option (Nat × α)
abbrev History := Nat → Sample
abbrev DelayState (length : Nat) (α : Type) := Fin length → Packet α

def initialDelay (length : Nat) : DelayState length α := fun _ => none

def shiftDelay {length : Nat} (state : DelayState length α) (input : Packet α) :
    DelayState length α := fun slot =>
  if h : slot.val = 0 then input else state ⟨slot.val - 1, by omega⟩

def observeDelay (length : Nat) (state : DelayState length α) (input : Packet α) :
    Packet α :=
  if h : length = 0 then input else state ⟨length - 1, by omega⟩

def delayState (length : Nat) (input : Nat → Packet α) : Nat → DelayState length α
  | 0 => initialDelay length
  | t + 1 => shiftDelay (delayState length input t) (input t)

def delay (length : Nat) (input : Nat → Packet α) (t : Nat) : Packet α :=
  if length ≤ t then input (t - length) else none

theorem delayState_closed (length : Nat) (input : Nat → Packet α)
    (t : Nat) (slot : Fin length) :
    delayState length input t slot =
      if slot.val < t then input (t - 1 - slot.val) else none := by
  induction t generalizing slot with
  | zero => simp [delayState, initialDelay]
  | succ t ih =>
    simp only [delayState, shiftDelay]
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [ih]
      have hcond : slot.val - 1 < t ↔ slot.val < t + 1 := by omega
      have htime : t - 1 - (slot.val - 1) = t + 1 - 1 - slot.val := by omega
      simp only [hcond, htime]

theorem observeDelay_delayState (length : Nat) (input : Nat → Packet α) (t : Nat) :
    observeDelay length (delayState length input t) (input t) = delay length input t := by
  unfold observeDelay
  split
  · rename_i h
    subst length
    simp [delay]
  · rename_i h
    rw [delayState_closed]
    have hcond : length - 1 < t ↔ length ≤ t := by omega
    have htime : t - 1 - (length - 1) = t - length := by omega
    simp only [hcond, htime, delay]

theorem delay_zero (input : Nat → Packet α) (t : Nat) : delay 0 input t = input t := by
  simp [delay]

theorem delay_delivery (length : Nat) (input : Nat → Packet α) (s : Nat) :
    delay length input (s + length) = input s := by simp [delay]

theorem delay_startup (length : Nat) (input : Nat → Packet α) (t : Nat)
    (h : t < length) : delay length input t = none := by simp [delay, Nat.not_le.mpr h]

def combinePackets (o : Component) (left right : Packet Int) : Packet Int :=
  match left, right with
  | some (e, x), some (f, y) =>
      if e = f then some (e, applySum o x y) else none
  | _, _ => none

def pairPackets (real imag : Packet Int) : Packet ComplexWord :=
  match real, imag with
  | some (e, x), some (f, y) => if e = f then some (e, ⟨x, y⟩) else none
  | _, _ => none

theorem combinePackets_same (o : Component) (e : Nat) (x y : Int) :
    combinePackets o (some (e, x)) (some (e, y)) = some (e, applySum o x y) := by
  simp [combinePackets]

theorem pairPackets_same (e : Nat) (x y : Int) :
    pairPackets (some (e, x)) (some (e, y)) = some (e, ⟨x, y⟩) := by
  simp [pairPackets]

def romStream (c : Config) (input : History) (t : Nat) (lane : Lane) : Packet Int :=
  delay c.multLatency (fun s => some (s, romValue lane (input s))) t

def adderInput (c : Config) (input : History) (t : Nat) (o : Component) : Packet Int :=
  combinePackets o (romStream c input t (sumInput o 1))
    (romStream c input t (sumInput o 2))

def adderStream (c : Config) (input : History) (t : Nat) (o : Component) : Packet Int :=
  delay c.addLatency (fun s => adderInput c input s o) t

/-- Executes the actual source wiring through four ROM banks and two adder banks. -/
def execute (c : Config) (input : History) (t : Nat) : Packet ComplexWord :=
  pairPackets (adderStream c input t (publicDriver .real))
    (adderStream c input t (publicDriver .imag))

/-- Independent public contract: signed complex multiplication at the contributing event. -/
def specification (c : Config) (input : History) (t : Nat) : Packet ComplexWord :=
  if latency c ≤ t then some (t - latency c, specValue (input (t - latency c))) else none

structure CircuitState (c : Config) where
  rom : Lane → DelayState c.multLatency Int
  add : Component → DelayState c.addLatency Int

theorem circuitState_ext {c : Config} (left right : CircuitState c)
    (hrom : left.rom = right.rom) (hadd : left.add = right.add) : left = right := by
  cases left
  cases right
  simp only at hrom hadd
  cases hrom
  cases hadd
  rfl

def initialState (c : Config) : CircuitState c :=
  ⟨fun _ => initialDelay c.multLatency, fun _ => initialDelay c.addLatency⟩

def stateRomOutput (c : Config) (state : CircuitState c) (x : Sample) (event : Nat)
    (lane : Lane) : Packet Int :=
  observeDelay c.multLatency (state.rom lane) (some (event, romValue lane x))

def stateAdderInput (c : Config) (state : CircuitState c) (x : Sample) (event : Nat)
    (o : Component) : Packet Int :=
  combinePackets o (stateRomOutput c state x event (sumInput o 1))
    (stateRomOutput c state x event (sumInput o 2))

def stateSumOutput (c : Config) (state : CircuitState c) (x : Sample) (event : Nat)
    (o : Component) : Packet Int :=
  observeDelay c.addLatency (state.add o) (stateAdderInput c state x event o)

def observeState (c : Config) (state : CircuitState c) (x : Sample) (event : Nat) :
    Packet ComplexWord :=
  pairPackets (stateSumOutput c state x event (publicDriver .real))
    (stateSumOutput c state x event (publicDriver .imag))

/-- Simultaneous state update: both adders consume the pre-update ROM outputs. -/
def stepState (c : Config) (state : CircuitState c) (x : Sample) (event : Nat) :
    CircuitState c :=
  ⟨fun lane => shiftDelay (state.rom lane) (some (event, romValue lane x)),
   fun o => shiftDelay (state.add o) (stateAdderInput c state x event o)⟩

def runState (c : Config) (input : History) : Nat → CircuitState c
  | 0 => initialState c
  | t + 1 => stepState c (runState c input t) (input t) t

/-- Actual finite register-bank execution, observed before the next simultaneous update. -/
def runOutput (c : Config) (input : History) (t : Nat) : Packet ComplexWord :=
  observeState c (runState c input t) (input t) t

def stateAt (c : Config) (input : History) (t : Nat) : CircuitState c :=
  ⟨fun lane => delayState c.multLatency (fun s => some (s, romValue lane (input s))) t,
   fun o => delayState c.addLatency (fun s => adderInput c input s o) t⟩

theorem stateAt_initial (c : Config) (input : History) : stateAt c input 0 = initialState c := rfl

theorem stateRomOutput_at (c : Config) (input : History) (t : Nat) (lane : Lane) :
    stateRomOutput c (stateAt c input t) (input t) t lane = romStream c input t lane := by
  exact observeDelay_delayState c.multLatency _ t

theorem stateAdderInput_at (c : Config) (input : History) (t : Nat) (o : Component) :
    stateAdderInput c (stateAt c input t) (input t) t o = adderInput c input t o := by
  simp only [stateAdderInput, adderInput, stateRomOutput_at]

theorem stateSumOutput_at (c : Config) (input : History) (t : Nat) (o : Component) :
    stateSumOutput c (stateAt c input t) (input t) t o = adderStream c input t o := by
  simp only [stateSumOutput, stateAdderInput_at]
  exact observeDelay_delayState c.addLatency _ t

theorem stateAt_step (c : Config) (input : History) (t : Nat) :
    stepState c (stateAt c input t) (input t) t = stateAt c input (t + 1) := by
  apply circuitState_ext
  · rfl
  · funext o
    change shiftDelay (delayState c.addLatency (fun s => adderInput c input s o) t)
        (stateAdderInput c (stateAt c input t) (input t) t o) =
      delayState c.addLatency (fun s => adderInput c input s o) (t + 1)
    rw [stateAdderInput_at]
    rfl

theorem runState_eq_stateAt (c : Config) (input : History) (t : Nat) :
    runState c input t = stateAt c input t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runState, ih, stateAt_step]

theorem runOutput_eq_execute (c : Config) (input : History) (t : Nat) :
    runOutput c input t = execute c input t := by
  simp only [runOutput, runState_eq_stateAt, observeState, stateSumOutput_at, execute]

theorem rom_state_closed (c : Config) (input : History) (t : Nat)
    (lane : Lane) (slot : Fin c.multLatency) :
    (runState c input t).rom lane slot =
      if slot.val < t then
        some (t - 1 - slot.val, romValue lane (input (t - 1 - slot.val))) else none := by
  rw [runState_eq_stateAt]
  exact delayState_closed c.multLatency _ t slot

theorem adder_state_closed (c : Config) (input : History) (t : Nat)
    (o : Component) (slot : Fin c.addLatency) :
    (runState c input t).add o slot =
      if slot.val < t then adderInput c input (t - 1 - slot.val) o else none := by
  rw [runState_eq_stateAt]
  exact delayState_closed c.addLatency _ t slot

theorem initial_registers (c : Config) :
    (∀ lane slot, (initialState c).rom lane slot = none) ∧
    (∀ o slot, (initialState c).add o slot = none) := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Only the ROM's explicitly specified fill is rendered as numeric zero. -/
def romNumericView (p : Packet Int) : Int := (p.map Prod.snd).getD 0

theorem rom_initial_numeric_zero (c : Config) (lane : Lane) (slot : Fin c.multLatency) :
    romNumericView ((initialState c).rom lane slot) = 0 := rfl

end Casper.Cmult4bitBr
