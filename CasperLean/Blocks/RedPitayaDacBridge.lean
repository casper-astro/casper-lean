import CasperLean.Blocks.RedPitayaDacContract
import CasperLean.Blocks.RedPitayaDacHardwareContract

/-!
Composition of the executable twelve-node gateway graph and the represented
RTL/FIFO system.  The adapter preserves every gateway bit and both controls;
no FIFO-behavior hypothesis or desired-output equality is supplied by a caller.
The RTL model's explicit CDC and ODDR correspondence boundaries still apply.
-/
namespace CasperLean.RedPitayaDac

def hardwareWidth : Mode → Hardware.Width
  | .bits10 => .bits10
  | .bits14 => .bits14

theorem hardware_width_matches (m : Mode) : (hardwareWidth m).bits = bits m := by
  cases m <;> rfl

theorem hardware_half_positive (m : Mode) : 0 < (hardwareWidth m).half := by
  cases m <;> decide

/-- Split every gateway word into its sign bit and all lower bits. The result
does not change sign, saturation, rounding, or event identity. -/
def hardwareSample (m : Mode) (word : BitVec (bits m)) :
    Hardware.Sample (hardwareWidth m) :=
  { sign := decide ((hardwareWidth m).half ≤ word.toNat)
    low := ⟨word.toNat % (hardwareWidth m).half,
      Nat.mod_lt _ (hardware_half_positive m)⟩ }

theorem hardware_sample_raw_exact (m : Mode) (word : BitVec (bits m)) :
    Hardware.rawValue (hardwareSample m word) = word.toNat := by
  cases m with
  | bits10 =>
      change BitVec 10 at word
      have hb : word.toNat < 1024 := word.isLt
      change (if decide (512 ≤ word.toNat) then 512 else 0) + word.toNat % 512 = word.toNat
      by_cases h : 512 ≤ word.toNat <;> simp [h] <;> omega
  | bits14 =>
      change BitVec 14 at word
      have hb : word.toNat < 16384 := word.isLt
      change (if decide (8192 ≤ word.toNat) then 8192 else 0) + word.toNat % 8192 = word.toNat
      by_cases h : 8192 ≤ word.toNat <;> simp [h] <;> omega

/-- Signed decoding agrees across the SLX/RTL type boundary for every bit
pattern, including the negative full-scale and wrapping discontinuities. -/
theorem hardware_sample_signed_exact (m : Mode) (word : BitVec (bits m)) :
    Hardware.signedValue (hardwareSample m word) = signedDecode m word := by
  cases m with
  | bits10 =>
      change BitVec 10 at word
      have hb : word.toNat < 1024 := word.isLt
      change (if decide (512 ≤ word.toNat) then ((word.toNat % 512 : Nat) : Int) - 512
        else ((word.toNat % 512 : Nat) : Int)) =
        (if word.toNat < 512 then (word.toNat : Int) else (word.toNat : Int) - 1024)
      by_cases h : 512 ≤ word.toNat <;> simp [h] <;> omega
  | bits14 =>
      change BitVec 14 at word
      have hb : word.toNat < 16384 := word.isLt
      change (if decide (8192 ≤ word.toNat) then ((word.toNat % 8192 : Nat) : Int) - 8192
        else ((word.toNat % 8192 : Nat) : Int)) =
        (if word.toNat < 8192 then (word.toNat : Int) else (word.toNat : Int) - 16384)
      by_cases h : 8192 ≤ word.toNat <;> simp [h] <;> omega

/-- Independent arithmetic formula for the full conversion chain: truncate,
signed modular wrap, then reversed offset-binary encoding in the RTL. -/
theorem gateway_hardware_encoding (m : Mode) (x : Sample) :
    ((Hardware.convert (hardwareSample m (convert m x))).toNat : Int) =
      (2 : Int) ^ (bits m - 1) - 1 - signedSpec m x := by
  rw [Hardware.conversion_signed_exact, hardware_sample_signed_exact,
    signed_conversion_exact]
  cases m <;> rfl

/-- Infrastructure controls are separate from the two public gateway controls. -/
structure HardwareControls where
  dspTick : Bool
  adcTick : Bool
  dacReset2 : Bool
  dspReset : Bool
  deriving DecidableEq, Repr

def hardwareInput (m : Mode) (c : HardwareControls) (g : GatewayResult m) :
    Hardware.Input (hardwareWidth m) :=
  { dspTick := c.dspTick
    adcTick := c.adcTick
    dacReset := g.reset
    dacReset2 := c.dacReset2
    dspReset := c.dspReset
    valid := g.valid
    i := hardwareSample m g.dataI
    q := hardwareSample m g.dataQ }

theorem hardware_input_controls (m : Mode) (c : HardwareControls) (g : GatewayResult m) :
    (hardwareInput m c g).dspTick = c.dspTick ∧
    (hardwareInput m c g).adcTick = c.adcTick ∧
    (hardwareInput m c g).valid = g.valid ∧
    Hardware.reset (hardwareInput m c g) = (g.reset || c.dacReset2 || c.dspReset) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem hardware_input_words (m : Mode) (c : HardwareControls) (g : GatewayResult m) :
    Hardware.rawValue (hardwareInput m c g).i = g.dataI.toNat ∧
    Hardware.rawValue (hardwareInput m c g).q = g.dataQ.toNat := by
  exact ⟨hardware_sample_raw_exact m g.dataI, hardware_sample_raw_exact m g.dataQ⟩

/-- Actual composition: execute the source-shaped gateway interpreter, then
feed its result into the internally implemented RTL/512-entry FIFO system. -/
def runFamilyStep (m : Mode) (t : Nat) (s : Hardware.SystemState)
    (c : HardwareControls) (i : Inputs) : Option Hardware.SystemState :=
  match runGateway m i with
  | none => none
  | some g => some (Hardware.systemStep t s (hardwareInput m c g))

/-- Independent state postcondition: the numerical gateway specification is
followed by the hardware contract's explicit register/queue equations. Neither
postcondition executes the gateway graph or the hardware transition function. -/
def FamilyContract (m : Mode) (t : Nat) (s : Hardware.SystemState)
    (c : HardwareControls) (i : Inputs) (next : Hardware.SystemState) : Prop :=
  Hardware.SystemContract t s (hardwareInput m c (gatewaySpec m i)) next

theorem runFamilyStep_contract (m : Mode) (t : Nat) (s : Hardware.SystemState)
    (c : HardwareControls) (i : Inputs) :
    ∃ next, runFamilyStep m t s c i = some next ∧ FamilyContract m t s c i next := by
  refine ⟨Hardware.systemStep t s (hardwareInput m c (gatewaySpec m i)), ?_, ?_⟩
  · simp [runFamilyStep, runGateway_contract]
  · exact Hardware.system_step_contract t s (hardwareInput m c (gatewaySpec m i))

def adaptedHistory (m : Mode) (controls : Nat → HardwareControls) (inputs : Nat → Inputs)
    (t : Nat) : Hardware.Input (hardwareWidth m) :=
  hardwareInput m (controls t) (gatewaySpec m (inputs t))

/-- Every prefix runs the actual gateway graph at each event, including events
with either clock absent, simultaneous clocks, invalid inputs, and reset. -/
def runFamily (m : Mode) (controls : Nat → HardwareControls) (inputs : Nat → Inputs) :
    Nat → Option Hardware.SystemState
  | 0 => some Hardware.initialSystem
  | n + 1 =>
      match runFamily m controls inputs n with
      | none => none
      | some s => runFamilyStep m n s (controls n) (inputs n)

/-- Arbitrarily long actual-interpreter execution equals the internally
composed hardware execution under the proved gateway values. All hardware
invariants, origin theorems and service guarantees apply through this equality. -/
theorem runFamily_hardware_equivalence (m : Mode) (controls : Nat → HardwareControls)
    (inputs : Nat → Inputs) (n : Nat) :
    runFamily m controls inputs n =
      some (Hardware.systemRun (adaptedHistory m controls inputs) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [runFamily, ih, runFamilyStep, runGateway_contract, Hardware.systemRun,
        adaptedHistory]

theorem family_history_total (m : Mode) (controls : Nat → HardwareControls)
    (inputs : Nat → Inputs) (n : Nat) :
    ∃ s, runFamily m controls inputs n = some s :=
  ⟨_, runFamily_hardware_equivalence m controls inputs n⟩

/-- Exact ODDR input bundles after the actual gateway graph. These bundles
retain the hardware contract's external vendor edge/default boundary. -/
def runFamilyPins (m : Mode) (s : Hardware.SystemState) (c : HardwareControls) (i : Inputs) :
    Option (Hardware.PhysicalPins (hardwareWidth m)) :=
  (runGateway m i).map (fun g => Hardware.physicalPins s.registers (hardwareInput m c g)
    (Hardware.observe s.queue))

theorem family_pin_bridge (m : Mode) (s : Hardware.SystemState)
    (c : HardwareControls) (i : Inputs) :
    runFamilyPins m s c i = some (Hardware.physicalPins s.registers
      (hardwareInput m c (gatewaySpec m i)) (Hardware.observe s.queue)) := by
  simp [runFamilyPins, runGateway_contract]

end CasperLean.RedPitayaDac
