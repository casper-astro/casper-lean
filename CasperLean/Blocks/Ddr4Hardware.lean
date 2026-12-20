import Std

/-!
The two-valued, resolved local wiring of the pinned DDR4 wrapper. Vendor FIFO,
MIG and CDC output pins are observations, not correctness assumptions. There is
no ideal memory substituted for a vendor instance. The independent predicates
below describe command admission and all user-visible boundary wiring.
-/
namespace Casper.Blocks.Ddr4.Hardware

inductive InitError where
  | missingPlatformBitwidth
  | missingWidth
  | widthMismatch
  deriving DecidableEq

structure TopPlan where
  dataWidth : Int
  migWidth : Int
  dqsWidth : Int
  addressWidth : Nat
  bank : Nat
  wrapperDataWidth : Nat
  wrapperAddressWidth : Nat
  txDepth : Nat
  rxDepth : Nat
  deriving DecidableEq

def plan (w m : Int) : TopPlan :=
  ⟨w, m, m / 8, 30, 0, 512, 32, 256, 256⟩

/-- Successful initialization assigns these constants after both exact checks. -/
def fixedPlan : TopPlan := plan 512 64

/-- Exact numerical results at the host decoding boundary. A finite decimal,
hexadecimal, or binary integer can use any positive denominator representing its
exact value. Invalid syntax is separate from a missing dictionary key. Zero
denominators are rejected. This is not a Python, Decimal, or YAML parser. -/
inductive ParsedWidth where
  | invalid
  | number (numerator : Int) (denominator : Nat)
  deriving DecidableEq

def ExactWidth : ParsedWidth → Int → Prop
  | .invalid, _ => False
  | .number numerator denominator, expected =>
    0 < denominator ∧ numerator = expected * (denominator : Int)

def matchesWidth : ParsedWidth → Int → Bool
  | .invalid, _ => false
  | .number numerator denominator, expected =>
    decide (0 < denominator ∧ numerator = expected * (denominator : Int))

def parsedInteger (value : Int) : ParsedWidth := .number value 1

theorem parsed_width_match_exact (value : ParsedWidth) (expected : Int) :
    matchesWidth value expected = true ↔ ExactWidth value expected := by
  cases value <;> simp [matchesWidth, ExactWidth]

theorem parsed_integer_match (value expected : Int) :
    matchesWidth (parsedInteger value) expected = true ↔ value = expected := by
  simp [parsedInteger, matchesWidth]

theorem equivalent_fraction_matches (expected : Int) (denominator : Nat)
    (h : 0 < denominator) :
    matchesWidth (.number (expected * (denominator : Int)) denominator) expected = true := by
  simp [matchesWidth, h]

/-- Any nonzero exact offset is rejected, however large the denominator. -/
theorem nonzero_fraction_offset_rejected (expected offset : Int) (denominator : Nat)
    (h : offset ≠ 0) :
    matchesWidth (.number (expected * (denominator : Int) + offset) denominator) expected = false := by
  have he : expected * (denominator : Int) + offset ≠ expected * (denominator : Int) := by omega
  simp [matchesWidth, he]

def resolveParsedConfig (platformWidth blockWidth : Option ParsedWidth) : Except InitError TopPlan :=
  match platformWidth with
  | none => .error .missingPlatformBitwidth
  | some m => match blockWidth with
    | none => .error .missingWidth
    | some w =>
      if matchesWidth w 512 && matchesWidth m 64 then .ok fixedPlan
      else .error .widthMismatch

theorem parsed_initialize_contract (w m : ParsedWidth) :
    resolveParsedConfig (some m) (some w) = .ok fixedPlan ↔
      ExactWidth w 512 ∧ ExactWidth m 64 := by
  simp [resolveParsedConfig, Bool.and_eq_true, parsed_width_match_exact]

theorem parsed_result_exact (w m : ParsedWidth) (p : TopPlan) :
    resolveParsedConfig (some m) (some w) = .ok p ↔
      ExactWidth w 512 ∧ ExactWidth m 64 ∧ p = fixedPlan := by
  simp only [resolveParsedConfig]
  split
  · rename_i h
    have hm : matchesWidth w 512 = true ∧ matchesWidth m 64 = true := by
      simpa only [Bool.and_eq_true] using h
    have hw := (parsed_width_match_exact w 512).1 hm.1
    have hg := (parsed_width_match_exact m 64).1 hm.2
    constructor
    · intro hp
      exact ⟨hw, hg, (Except.ok.inj hp).symm⟩
    · rintro ⟨_, _, hp⟩
      subst p
      rfl
  · rename_i h
    constructor
    · intro he
      cases he
    · rintro ⟨hw, hm, _⟩
      have hg : (matchesWidth w 512 && matchesWidth m 64) = true := by
        simp [(parsed_width_match_exact w 512).2 hw, (parsed_width_match_exact m 64).2 hm]
      exact False.elim (h hg)

theorem parsed_rejection_exact (w m : ParsedWidth) :
    resolveParsedConfig (some m) (some w) = .error .widthMismatch ↔
      ¬ (ExactWidth w 512 ∧ ExactWidth m 64) := by
  simp [resolveParsedConfig, Bool.and_eq_true, parsed_width_match_exact]

theorem scaled_parsed_generation (userScale migScale : Nat)
    (hu : 0 < userScale) (hm : 0 < migScale) :
    resolveParsedConfig (some (.number (64 * (migScale : Int)) migScale))
      (some (.number (512 * (userScale : Int)) userScale)) = .ok fixedPlan := by
  apply (parsed_initialize_contract _ _).2
  exact ⟨⟨hu, rfl⟩, ⟨hm, rfl⟩⟩

theorem near_user_width_rejected (offset : Int) (denominator : Nat)
    (h : offset ≠ 0) (mig : ParsedWidth) :
    resolveParsedConfig (some mig)
      (some (.number (512 * (denominator : Int) + offset) denominator)) =
      .error .widthMismatch := by
  simp [resolveParsedConfig, nonzero_fraction_offset_rejected 512 offset denominator h]

/-- Integral compatibility entry point, after exact decoding without truncation. -/
def resolveConfig (platformWidth blockWidth : Option Int) : Except InitError TopPlan :=
  match platformWidth with
  | none => .error .missingPlatformBitwidth
  | some m => match blockWidth with
    | none => .error .missingWidth
    | some w => if w = 512 ∧ m = 64 then .ok fixedPlan else .error .widthMismatch

def WidthAllowed (w m : Int) : Prop := w = 512 ∧ m = 64

theorem integer_parser_bridge (platformWidth blockWidth : Option Int) :
    resolveParsedConfig (platformWidth.map parsedInteger) (blockWidth.map parsedInteger) =
      resolveConfig platformWidth blockWidth := by
  cases platformWidth <;> cases blockWidth <;>
    simp [resolveParsedConfig, resolveConfig, parsedInteger, matchesWidth, Bool.and_eq_true]

theorem initialize_contract (w m : Int) :
    resolveConfig (some m) (some w) = .ok (plan w m) ↔ WidthAllowed w m := by
  by_cases h : w = 512 ∧ m = 64
  · rcases h with ⟨rfl, rfl⟩
    simp [resolveConfig, WidthAllowed, fixedPlan]
  · simp [resolveConfig, WidthAllowed, h]

theorem lookup_priority (w : Option Int) :
    resolveConfig none w = .error .missingPlatformBitwidth := rfl

theorem missing_width (m : Int) :
    resolveConfig (some m) none = .error .missingWidth := rfl

theorem parsed_lookup_priority (w : Option ParsedWidth) :
    resolveParsedConfig none w = .error .missingPlatformBitwidth := rfl

theorem parsed_missing_width (m : ParsedWidth) :
    resolveParsedConfig (some m) none = .error .missingWidth := rfl

theorem rejected_width (w m : Int) (h : ¬ WidthAllowed w m) :
    resolveConfig (some m) (some w) = .error .widthMismatch := by
  simpa [resolveConfig, WidthAllowed] using h

theorem fixed_width_partition (w m : Int) :
    WidthAllowed w m ∨ w ≠ 512 ∨ m ≠ 64 := by
  by_cases hw : w = 512
  · by_cases hm : m = 64
    · exact Or.inl ⟨hw, hm⟩
    · exact Or.inr (Or.inr hm)
  · exact Or.inr (Or.inl hw)

theorem platform64_exact_width (w : Int) : WidthAllowed w 64 ↔ w = 512 := by
  simp [WidthAllowed]

theorem accepted_plan_exact (platformWidth blockWidth : Option Int) (p : TopPlan) :
    resolveConfig platformWidth blockWidth = .ok p ↔
      platformWidth = some 64 ∧ blockWidth = some 512 ∧ p = fixedPlan := by
  cases platformWidth with
  | none => simp [resolveConfig]
  | some m =>
    cases blockWidth with
    | none => simp [resolveConfig]
    | some w =>
      by_cases h : w = 512 ∧ m = 64
      · rcases h with ⟨rfl, rfl⟩
        simp [resolveConfig, eq_comm]
      · simp only [resolveConfig, h, ite_false]
        constructor
        · intro he
          cases he
        · intro he
          exact False.elim (h ⟨Option.some.inj he.2.1, Option.some.inj he.1⟩)

theorem default_generation : resolveConfig (some 64) (some 512) = .ok (plan 512 64) := rfl
theorem width513_rejected : resolveConfig (some 64) (some 513) = .error .widthMismatch := rfl
theorem width520_fails : resolveConfig (some 64) (some 520) = .error .widthMismatch := rfl
theorem zero_width_rejected : resolveConfig (some 0) (some 0) = .error .widthMismatch := rfl
theorem negative_width_rejected : resolveConfig (some (-1)) (some (-1)) = .error .widthMismatch := rfl

/-- Compatibility of the fixed generated data/mask/physical widths, not synthesis. -/
def FixedInterfaceCompatible (p : TopPlan) : Prop :=
  p.dataWidth = 512 ∧ p.migWidth = 64 ∧ p.dqsWidth = 8

theorem fixed_interface_iff (w m : Int) :
    FixedInterfaceCompatible (plan w m) ↔ w = 512 ∧ m = 64 := by
  simp [FixedInterfaceCompatible, plan]
  omega

theorem accepted_interface_compatible (platformWidth blockWidth : Option Int) (p : TopPlan)
    (h : resolveConfig platformWidth blockWidth = .ok p) : FixedInterfaceCompatible p := by
  have hp := ((accepted_plan_exact platformWidth blockWidth p).1 h).2.2
  subst p
  exact ⟨rfl, rfl, rfl⟩

theorem parsed_interface_compatible (w m : ParsedWidth) (p : TopPlan)
    (h : resolveParsedConfig (some m) (some w) = .ok p) : FixedInterfaceCompatible p := by
  have hp := ((parsed_result_exact w m p).1 h).2.2
  subst p
  exact ⟨rfl, rfl, rfl⟩

structure Command where
  data : BitVec 512
  address : BitVec 32
  command : BitVec 3
  mask : BitVec 64
  deriving DecidableEq

structure UserInput where
  packet : Command
  valid : Bool
  readReady : Bool
  sysReset : Bool
  deriving DecidableEq

structure VendorObservation where
  txReady : Bool
  head : Command
  headValid : Bool
  uiReset : Bool
  calibrated : Bool
  appReady : Bool
  writeReady : Bool
  returnedData : BitVec 512
  returnedValid : Bool
  returnedLast : Bool
  receiveReady : Bool
  receiveProgFull : Bool := false
  /-- Local UI credit counter (wrapper default RX_FIFO_DEPTH=256). -/
  readsPending : Nat := 0
  outputData : BitVec 512
  outputValid : Bool
  synchronizedReceiveReady : Bool
  deriving DecidableEq

structure Control where
  uiReady : Bool
  acceptWrite : Bool
  acceptRead : Bool
  pop : Bool
  appEnable : Bool
  writeEnable : Bool
  writeEnd : Bool
  address : BitVec 32
  deriving DecidableEq

def uiReady (v : VendorObservation) : Bool := !v.uiReset && v.calibrated
def rxCanAccept (v : VendorObservation) : Bool := v.receiveReady && !v.receiveProgFull && decide (v.readsPending < 64)
def writeGate (v : VendorObservation) : Bool :=
  uiReady v && v.headValid && (v.head.command == 0) && v.appReady && v.writeReady
def readGate (v : VendorObservation) : Bool :=
  uiReady v && v.headValid && (v.head.command == 1) && v.appReady && rxCanAccept v
def acceptGate (v : VendorObservation) : Bool := writeGate v || readGate v
def shiftedAddress (a : BitVec 32) : BitVec 32 := a <<< 3

/-- A staged executable transcription of all local continuous assignments. -/
def executeControl (v : VendorObservation) : Control :=
  ⟨uiReady v, writeGate v, readGate v, acceptGate v, acceptGate v,
   writeGate v, writeGate v, shiftedAddress v.head.address⟩

def WriteAllowed (v : VendorObservation) : Prop :=
  v.uiReset = false ∧ v.calibrated = true ∧ v.headValid = true ∧
  v.head.command = 0 ∧ v.appReady = true ∧ v.writeReady = true

def ReadAllowed (v : VendorObservation) : Prop :=
  v.uiReset = false ∧ v.calibrated = true ∧ v.headValid = true ∧
  v.head.command = 1 ∧ v.appReady = true ∧
  v.receiveReady = true ∧ v.receiveProgFull = false ∧ v.readsPending < 64

def IssueAllowed (v : VendorObservation) : Prop := WriteAllowed v ∨ ReadAllowed v

theorem write_gate_contract (v : VendorObservation) : writeGate v = true ↔ WriteAllowed v := by
  simp [writeGate, uiReady, WriteAllowed, and_assoc]

theorem read_gate_contract (v : VendorObservation) : readGate v = true ↔ ReadAllowed v := by
  simp [readGate, uiReady, rxCanAccept, ReadAllowed, and_assoc]

theorem issue_gate_contract (v : VendorObservation) : acceptGate v = true ↔ IssueAllowed v := by
  simp [acceptGate, IssueAllowed, write_gate_contract, read_gate_contract]

theorem command_modes (c : BitVec 3) : c = 0 ∨ c = 1 ∨ (c ≠ 0 ∧ c ≠ 1) := by
  by_cases h : c = 0
  · exact Or.inl h
  · by_cases j : c = 1
    · exact Or.inr (Or.inl j)
    · exact Or.inr (Or.inr ⟨h, j⟩)

theorem mutually_exclusive (v : VendorObservation) : ¬ (WriteAllowed v ∧ ReadAllowed v) := by
  intro h
  have z := h.1.2.2.2.1
  have o := h.2.2.2.2.1
  have bad : (0 : BitVec 3) = 1 := z.symm.trans o
  exact (by decide : (0 : BitVec 3) ≠ 1) bad

theorem reset_blocks (v : VendorObservation) (h : v.uiReset = true) :
    (executeControl v).pop = false ∧ (executeControl v).writeEnable = false := by
  simp [executeControl, acceptGate, writeGate, readGate, uiReady, h]

theorem uncalibrated_blocks (v : VendorObservation) (h : v.calibrated = false) :
    (executeControl v).pop = false := by
  simp [executeControl, acceptGate, writeGate, readGate, uiReady, h]

theorem invalid_head_blocks (v : VendorObservation) (h : v.headValid = false) :
    (executeControl v).pop = false := by
  simp [executeControl, acceptGate, writeGate, readGate, h]

theorem command_stall_blocks (v : VendorObservation) (h : v.appReady = false) :
    (executeControl v).pop = false := by
  simp [executeControl, acceptGate, writeGate, readGate, h]

theorem unsupported_command_blocks (v : VendorObservation)
    (h0 : v.head.command ≠ 0) (h1 : v.head.command ≠ 1) :
    (executeControl v).pop = false := by
  change v.head.command ≠ BitVec.ofNat 3 0 at h0
  change v.head.command ≠ BitVec.ofNat 3 1 at h1
  simp [executeControl, acceptGate, writeGate, readGate, h0, h1]

theorem read_ignores_write_ready (v : VendorObservation) (b : Bool) :
    readGate {v with writeReady := b} = readGate v := rfl

theorem read_blocked_when_rx_not_ready (v : VendorObservation) (h : v.receiveReady = false) :
    readGate v = false ∧
    (v.head.command = 1 → (executeControl v).pop = false ∧ (executeControl v).appEnable = false) := by
  refine ⟨by simp [readGate, rxCanAccept, h], ?_⟩
  intro hcmd
  change v.head.command = BitVec.ofNat 3 1 at hcmd
  have hnotw : writeGate v = false := by simp [writeGate, hcmd]
  simp [executeControl, acceptGate, readGate, rxCanAccept, h, hnotw]

theorem read_blocked_when_rx_prog_full (v : VendorObservation) (h : v.receiveProgFull = true) :
    readGate v = false ∧
    (v.head.command = 1 → (executeControl v).pop = false ∧ (executeControl v).appEnable = false) := by
  refine ⟨by simp [readGate, rxCanAccept, h], ?_⟩
  intro hcmd
  change v.head.command = BitVec.ofNat 3 1 at hcmd
  have hnotw : writeGate v = false := by simp [writeGate, hcmd]
  simp [executeControl, acceptGate, readGate, rxCanAccept, h, hnotw]

theorem write_independent_of_rx_backpressure (v : VendorObservation) (r pf : Bool) :
    writeGate {v with receiveReady := r, receiveProgFull := pf} = writeGate v ∧
    (v.head.command = 0 →
      executeControl {v with receiveReady := r, receiveProgFull := pf} = executeControl v) := by
  refine ⟨rfl, ?_⟩
  intro hcmd
  change v.head.command = BitVec.ofNat 3 0 at hcmd
  have hr1 : readGate {v with receiveReady := r, receiveProgFull := pf} = false := by
    simp [readGate, hcmd]
  have hr2 : readGate v = false := by
    simp [readGate, hcmd]
  simp [executeControl, acceptGate, uiReady, writeGate, hr1, hr2]

theorem write_strobes_and_pop (v : VendorObservation) :
    (executeControl v).writeEnable = (executeControl v).writeEnd ∧
    (executeControl v).appEnable = (executeControl v).pop := by
  exact ⟨rfl, rfl⟩

theorem address_numerical_contract (a : BitVec 32) :
    (shiftedAddress a).toNat = (a.toNat * 8) % 2 ^ 32 := by
  simp [shiftedAddress, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem address_low_three_zero (a : BitVec 32) :
    (shiftedAddress a).toNat % 8 = 0 := by
  rw [address_numerical_contract]
  omega

theorem address_one : shiftedAddress 1 = 8 := by decide
theorem address_alias : shiftedAddress (BitVec.ofNat 32 (2^29)) = shiftedAddress 0 := by decide

/-- Unsigned 30-bit generated address connected to the default 32-bit wrapper. -/
def extendUserAddress (a : BitVec 30) : BitVec 32 := BitVec.ofNat 32 a.toNat

theorem extended_address_formula (a : BitVec 30) :
    (shiftedAddress (extendUserAddress a)).toNat = (a.toNat * 8) % 2^32 := by
  rw [address_numerical_contract]
  have ha := a.isLt
  have hb : a.toNat < 2^32 := by omega
  simp [extendUserAddress, Nat.mod_eq_of_lt hb]

theorem generated_address_alias :
    shiftedAddress (extendUserAddress (BitVec.ofNat 30 (2^29))) =
    shiftedAddress (extendUserAddress 0) := by decide

/-- Every 27-bit 64-byte burst user_addr (`< 2^27`, covering the entire 8 GiB 30-bit MIG
column-address space and the 4 GiB `< 2^26` RFSoC 4x2 physical DRAM) maps injectively
into `< 2^30` without wraparound or aliasing. -/
theorem valid_burst_address_injective (a b : BitVec 30)
    (ha : a.toNat < 2^27) (hb : b.toNat < 2^27) :
    (shiftedAddress (extendUserAddress a)).toNat = a.toNat * 8 ∧
    (shiftedAddress (extendUserAddress a)).toNat < 2^30 ∧
    (shiftedAddress (extendUserAddress a) = shiftedAddress (extendUserAddress b) → a = b) := by
  have ha32 : a.toNat * 8 < 2^32 := by omega
  have hb32 : b.toNat * 8 < 2^32 := by omega
  have haeq : (shiftedAddress (extendUserAddress a)).toNat = a.toNat * 8 := by
    rw [extended_address_formula, Nat.mod_eq_of_lt ha32]
  have hbeq : (shiftedAddress (extendUserAddress b)).toNat = b.toNat * 8 := by
    rw [extended_address_formula, Nat.mod_eq_of_lt hb32]
  refine ⟨haeq, by omega, ?_⟩
  intro heq
  have hnat : (shiftedAddress (extendUserAddress a)).toNat =
      (shiftedAddress (extendUserAddress b)).toNat := congrArg BitVec.toNat heq
  rw [haeq, hbeq] at hnat
  exact BitVec.eq_of_toNat_eq (by omega)

structure FixedConnections where
  migReset : Bool
  migHighPriority : Bool
  txLast : Bool
  txStrobe : BitVec 64
  txUser : Bool
  txInjectDouble : Bool
  txInjectSingle : Bool
  rxDestination : Bool
  rxId : Bool
  rxKeep : BitVec 64
  rxStrobe : BitVec 64
  rxUser : Bool
  rxInjectDouble : Bool
  rxInjectSingle : Bool
  cdcInput : Bool
  cdcSourceClock : Bool
  deriving DecidableEq

def fixedConnections (u : UserInput) (v : VendorObservation) : FixedConnections :=
  ⟨u.sysReset, false, false, 0, false, false, false,
   false, false, 0, 0, false, false, false, v.receiveReady, false⟩

theorem fixed_wiring_contract (u : UserInput) (v : VendorObservation) :
    (fixedConnections u v).migReset = u.sysReset ∧
    (fixedConnections u v).migHighPriority = false ∧
    (fixedConnections u v).txLast = false ∧
    (fixedConnections u v).txStrobe = 0 ∧
    (fixedConnections u v).txUser = false ∧
    (fixedConnections u v).txInjectDouble = false ∧
    (fixedConnections u v).txInjectSingle = false ∧
    (fixedConnections u v).rxDestination = false ∧
    (fixedConnections u v).rxId = false ∧
    (fixedConnections u v).rxKeep = 0 ∧
    (fixedConnections u v).rxStrobe = 0 ∧
    (fixedConnections u v).rxUser = false ∧
    (fixedConnections u v).rxInjectDouble = false ∧
    (fixedConnections u v).rxInjectSingle = false ∧
    (fixedConnections u v).cdcInput = v.receiveReady ∧
    (fixedConnections u v).cdcSourceClock = false := by
  simp [fixedConnections]

structure Wires where
  control : Control
  txPacket : Command
  txValid : Bool
  txResetN : Bool
  migCommand : BitVec 3
  migWriteData : BitVec 512
  migWriteMask : BitVec 64
  rxData : BitVec 512
  rxValid : Bool
  rxLast : Bool
  rxResetN : Bool
  rxConsume : Bool
  outData : BitVec 512
  outValid : Bool
  outCommandReady : Bool
  outFifoReady : Bool
  deriving DecidableEq

def execute (u : UserInput) (v : VendorObservation) : Wires :=
  ⟨executeControl v, u.packet, u.valid, !u.sysReset,
   v.head.command, v.head.data, v.head.mask,
   v.returnedData, v.returnedValid, v.returnedLast, !v.uiReset, u.readReady,
   v.outputData, v.outputValid, v.txReady, v.synchronizedReceiveReady⟩

/-- Public contract independent of the executable gate and wiring definitions. -/
def Contract (u : UserInput) (v : VendorObservation) (o : Wires) : Prop :=
  (o.control.uiReady = true ↔ v.uiReset = false ∧ v.calibrated = true) ∧
  (o.control.acceptWrite = true ↔ WriteAllowed v) ∧
  (o.control.acceptRead = true ↔ ReadAllowed v) ∧
  (o.control.pop = true ↔ IssueAllowed v) ∧
  o.control.appEnable = o.control.pop ∧
  o.control.writeEnable = o.control.acceptWrite ∧
  o.control.writeEnd = o.control.acceptWrite ∧
  o.control.address.toNat = (v.head.address.toNat * 8) % 2^32 ∧
  o.txPacket = u.packet ∧ o.txValid = u.valid ∧ o.txResetN = !u.sysReset ∧
  o.migCommand = v.head.command ∧ o.migWriteData = v.head.data ∧
  o.migWriteMask = v.head.mask ∧ o.rxData = v.returnedData ∧
  o.rxValid = v.returnedValid ∧ o.rxLast = v.returnedLast ∧
  o.rxResetN = !v.uiReset ∧ o.rxConsume = u.readReady ∧
  o.outData = v.outputData ∧ o.outValid = v.outputValid ∧
  o.outCommandReady = v.txReady ∧ o.outFifoReady = v.synchronizedReceiveReady

theorem hardware_contract (u : UserInput) (v : VendorObservation) :
    Contract u v (execute u v) := by
  simp [Contract, execute, executeControl, write_gate_contract,
    read_gate_contract, issue_gate_contract, address_numerical_contract, uiReady]

/-- All binary vendor observations are allowed: no child-correctness premise. -/
def run (us : Nat → UserInput) (vs : Nat → VendorObservation) (t : Nat) : Wires :=
  execute (us t) (vs t)

theorem trace_contract (us : Nat → UserInput) (vs : Nat → VendorObservation) (t : Nat) :
    Contract (us t) (vs t) (run us vs t) := hardware_contract _ _

theorem prefix_consistency (us us' : Nat → UserInput) (vs vs' : Nat → VendorObservation)
    (n : Nat) (hu : ∀ t, t < n → us t = us' t) (hv : ∀ t, t < n → vs t = vs' t) :
    ∀ t, t < n → run us vs t = run us' vs' t := by
  intro t ht
  simp [run, hu t ht, hv t ht]

inductive Kind where
  | write
  | read
  deriving DecidableEq

structure IssueEvent where
  tick : Nat
  packet : Command
  kind : Kind
  deriving DecidableEq

def issueAt (vs : Nat → VendorObservation) (t : Nat) : Option IssueEvent :=
  if acceptGate (vs t) then
    some ⟨t, (vs t).head, if writeGate (vs t) then .write else .read⟩
  else none

/-- Complete issue presence at each UI observation; not FIFO-to-memory delivery. -/
theorem issue_presence (vs : Nat → VendorObservation) (t : Nat) :
    (issueAt vs t).isSome = true ↔ IssueAllowed (vs t) := by
  simp only [issueAt]
  split <;> simp_all [← issue_gate_contract]

theorem issue_identity (vs : Nat → VendorObservation) (t : Nat) (e : IssueEvent)
    (h : issueAt vs t = some e) : e.tick = t ∧ e.packet = (vs t).head := by
  unfold issueAt at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

theorem issue_no_duplicate_tick (vs : Nat → VendorObservation) (i j : Nat) (e : IssueEvent)
    (hi : issueAt vs i = some e) (hj : issueAt vs j = some e) : i = j := by
  exact (issue_identity vs i e hi).1.symm.trans (issue_identity vs j e hj).1

theorem issue_kind_contract (vs : Nat → VendorObservation) (t : Nat) (e : IssueEvent)
    (h : issueAt vs t = some e) :
    (e.kind = .write ∧ WriteAllowed (vs t)) ∨
    (e.kind = .read ∧ ReadAllowed (vs t)) := by
  unfold issueAt at h
  split at h
  next ha =>
    have allowed := (issue_gate_contract (vs t)).mp ha
    by_cases hw : writeGate (vs t) = true
    · simp only [hw, ite_eq_left] at h
      cases h
      exact Or.inl ⟨rfl, (write_gate_contract (vs t)).mp hw⟩
    · simp only [hw] at h
      cases h
      rcases allowed with left | right
      · exact False.elim (hw ((write_gate_contract (vs t)).mpr left))
      · exact Or.inr ⟨rfl, right⟩
  next => cases h

theorem issue_order (vs : Nat → VendorObservation) (i j : Nat) (a b : IssueEvent)
    (hi : issueAt vs i = some a) (hj : issueAt vs j = some b) (hij : i < j) :
    a.tick < b.tick := by
  rw [(issue_identity vs i a hi).1, (issue_identity vs j b hj).1]
  exact hij

theorem service_progress (vs : Nat → VendorObservation) (t : Nat)
    (h : WriteAllowed (vs t) ∨ ReadAllowed (vs t)) :
    ∃ e, issueAt vs t = some e ∧ e.tick = t ∧ e.packet = (vs t).head := by
  have ha := (issue_gate_contract (vs t)).mpr h
  refine ⟨⟨t, (vs t).head, if writeGate (vs t) then .write else .read⟩, ?_, rfl, rfl⟩
  simp [issueAt, ha]

theorem indefinite_unsupported_stall (vs : Nat → VendorObservation)
    (h : ∀ t, (vs t).head.command ≠ 0 ∧ (vs t).head.command ≠ 1) :
    ∀ t, issueAt vs t = none := by
  intro t
  have hp := unsupported_command_blocks (vs t) (h t).1 (h t).2
  simpa only [executeControl] using show issueAt vs t = none by
    simp [issueAt, show acceptGate (vs t) = false from hp]

def exampleHead (cmd : BitVec 3) : Command := ⟨42, 1, cmd, 5⟩
def serviceObservation (cmd : BitVec 3) : VendorObservation :=
  ⟨true, exampleHead cmd, true, false, true, true, true,
   17, true, true, true, false, 0, 17, true, true⟩

theorem write_productive : WriteAllowed (serviceObservation 0) := by
  unfold WriteAllowed
  decide
theorem read_productive : ReadAllowed (serviceObservation 1) := by
  unfold ReadAllowed
  decide
theorem read_stalled_when_receive_fifo_full :
    ¬ ReadAllowed {serviceObservation 1 with receiveReady := false} ∧
    (executeControl {serviceObservation 1 with receiveReady := false}).pop = false ∧
    (executeControl {serviceObservation 1 with receiveReady := false}).appEnable = false ∧
    ¬ ReadAllowed {serviceObservation 1 with receiveProgFull := true} ∧
    (executeControl {serviceObservation 1 with receiveProgFull := true}).pop = false ∧
    (executeControl {serviceObservation 1 with receiveProgFull := true}).appEnable = false := by
  unfold ReadAllowed
  decide

/-- One reset-free epoch of the 64-bit BL8, 512-bit UI. Occupancy is
write-side usage: a user drain releases space only when visible across CDC.
Reads reserve one entry on issue and consume it on return. -/
structure RxCreditState where
  occupancy : Nat
  inFlight : Nat
  deriving DecidableEq

def rxCreditStep (s : RxCreditState) (v : VendorObservation) (released : Nat) : RxCreditState :=
  let issue := (executeControl {v with readsPending := s.inFlight}).acceptRead
  let beat := v.returnedValid.toNat
  ⟨s.occupancy + beat - released, s.inFlight + issue.toNat - beat⟩

def rxCreditTrace (vs : Nat → VendorObservation) (released : Nat → Nat) : Nat → RxCreditState
  | 0 => ⟨0, 0⟩
  | t+1 => rxCreditStep (rxCreditTrace vs released t) (vs t) (released t)

/-- Vendor interface assumptions, independent of MIG queue depth and app_rdy.
XPM asserts prog_full at 188. Allow up to three extra occupied entries on
a low flag and use only 255 entries. Before XPM leaves reset, readiness
may be low at zero occupancy, so require a started FIFO for this epoch. -/
def RxWellFormed (s : RxCreditState) (v : VendorObservation) : Prop :=
  (v.returnedValid = true → 0 < s.inFlight) ∧
  (v.receiveProgFull = false → s.occupancy < 191) ∧
  (s.occupancy < 255 → v.receiveReady = true)

def RxSafe (s : RxCreditState) : Prop :=
  s.inFlight ≤ 64 ∧ s.occupancy + s.inFlight ≤ 255

theorem rx_credit_step_preserves_safety (s : RxCreditState) (v : VendorObservation)
    (released : Nat) (hw : RxWellFormed s v) (hs : RxSafe s) :
    RxSafe (rxCreditStep s v released) := by
  rcases hw with ⟨hbeat, hpf, _⟩
  rcases hs with ⟨hcap, hsum⟩
  unfold RxSafe rxCreditStep
  dsimp only
  cases hi : (executeControl {v with readsPending := s.inFlight}).acceptRead with
  | false => cases hr : v.returnedValid <;> simp [hr, Bool.toNat] at hbeat ⊢ <;> omega
  | true =>
    obtain ⟨_, _, _, _, _, _, hp, hc⟩ := (read_gate_contract _).mp hi
    have ho := hpf hp
    change s.inFlight < 64 at hc
    cases hr : v.returnedValid <;> simp [hr, Bool.toNat] at hbeat ⊢ <;> omega

/-- Any returned beat has a reserved slot and is accepted on that very
edge, even if the consumer never drains. No latency bound on MIG reads. -/
theorem rx_lossless_backpressure_safety (vs : Nat → VendorObservation) (released : Nat → Nat)
    (hw : ∀ t, RxWellFormed (rxCreditTrace vs released t) (vs t)) (t : Nat) :
    RxSafe (rxCreditTrace vs released t) ∧
    ((vs t).returnedValid = true → (vs t).receiveReady = true) := by
  have hs : RxSafe (rxCreditTrace vs released t) := by
    induction t with
    | zero => simp [RxSafe, rxCreditTrace]
    | succ k ih => exact rx_credit_step_preserves_safety _ _ _ (hw k) ih
  refine ⟨hs, fun h => (hw t).2.2 ?_⟩
  have := (hw t).1 h
  have := hs.2
  omega

theorem read_without_write_ready :
    (executeControl {serviceObservation 1 with writeReady := false}).pop = true := by decide
theorem write_requires_write_ready :
    (executeControl {serviceObservation 0 with writeReady := false}).pop = false := by decide
theorem simultaneous_reset_priority :
    (executeControl {serviceObservation 0 with uiReset := true}).pop = false := by decide
theorem command_two_stalls : (executeControl (serviceObservation 2)).pop = false := by decide

/-- The source leaves no room to infer end-to-end read validity from a command. -/
theorem vendor_output_independence (u : UserInput) (v : VendorObservation) (b : Bool) :
    (execute u {v with outputValid := b}).outValid = b := rfl

theorem fixed_source_parameters (w m : Int) :
    (plan w m).addressWidth = 30 ∧ (plan w m).wrapperAddressWidth = 32 ∧
    (plan w m).wrapperDataWidth = 512 ∧ (plan w m).bank = 0 ∧
    (plan w m).txDepth = 256 ∧ (plan w m).rxDepth = 256 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Casper.Blocks.Ddr4.Hardware
