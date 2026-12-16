import CasperLean.Blocks.Tt800Uprng
import CasperLean.Blocks.U2nModel

/-! Resolved synchronous composition of the pinned six-block White Gaussian
Noise subsystem. The design-time seed callback and the radial-width model-domain
adapter are separate: the source does not prescribe an order between a mask
callback and the vendor's width/type admission. Runtime zero seeds are retained.
-/
namespace Casper.WhiteGaussianNoise

abbrev Seed := Casper.Blocks.Tt800Uprng.Word
abbrev Input := Casper.Blocks.Tt800Uprng.Input
abbrev Images := Casper.U2n.Images
abbrev Output := Option Casper.U2n.Word × Option Casper.U2n.Word

structure Mask where
  initialSeed : Seed
  logWidth : Int
  logBinaryPoint : Int
  deriving DecidableEq

structure Config where
  initialSeed : Seed
  logWidth : Nat
  logBinaryPoint : Int
  deriving DecidableEq

def maskDefaults : Mask := ⟨0x32198754, 9, 7⟩
def defaultConfig : Config := ⟨0x32198754, 9, 7⟩

inductive SeedError | zeroSeed deriving DecidableEq
inductive RadialError | outsideResolvedDomain deriving DecidableEq

/-- The scalar resolved branch of the source's design-time zero-seed callback.
Raw `str2num` evaluation and non-scalar values are external frontend boundaries.
This callback is not applied to the runtime seed port. -/
def seedCallback (seed : Seed) : Except SeedError Unit :=
  if seed = 0 then .error .zeroSeed else .ok ()

/-- Adapter into the accepted u2n model's positive radial-word widths. The error
marks an unsupported resolved-child domain, not an asserted vendor diagnostic.
The source has no width callback and no initializer rejection branch. -/
def resolveRadial (m : Mask) : Except RadialError Config :=
  if m.logWidth ≤ 0 then .error .outsideResolvedDomain
  else .ok ⟨m.initialSeed, m.logWidth.toNat, m.logBinaryPoint⟩

def Admissible (m : Mask) : Prop := m.initialSeed ≠ 0 ∧ 0 < m.logWidth

/-- The parent has exactly one fixed 32-bit unsigned, binary-point-zero child
connection; only the radial width and binary point are mask parameters. -/
def childConfig (c : Config) : Casper.U2n.Config :=
  ⟨32, c.logWidth, c.logBinaryPoint, false, 0⟩

def uniformState (c : Config) (input : Nat → Input) (t : Nat) :
    Casper.Blocks.Tt800Uprng.State :=
  Casper.Blocks.Tt800Uprng.run c.initialSeed input t

def uniformWord (c : Config) (input : Nat → Input) (t : Nat) : Seed :=
  (uniformState c input t).u

/-- The internal source connection is continuously present. Optional values
remain the accepted child interpreter's convention, not a physical valid wire. -/
def uniformSignal (c : Config) (input : Nat → Input) : Casper.U2n.Signal :=
  fun t => some (uniformWord c input t).toNat

/-- Public n1,n2 in source port order. This executes the accepted TT800 register
machine and feeds its actual output into the source-shaped u2n interpreter. -/
def output (c : Config) (images : Images) (input : Nat → Input) (t : Nat) : Output :=
  Casper.U2n.output (childConfig c) images (uniformSignal c input) t

def execute (c : Config) (images : Images) (input : Nat → Input) (horizon : Nat) :
    List Output :=
  (List.range horizon).map (output c images input)

/-- All TT800 fields and all twenty u2n pipeline-register positions. The two
resolved memory images are immutable; their disabled-write bridge is explicit
in the structural contract. No extra wrapper register or latency is inserted. -/
def state (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    Casper.Blocks.Tt800Uprng.State × List (List (Option Nat)) :=
  (uniformState c input t,
   Casper.U2n.machineState (childConfig c) images (uniformSignal c input) t)

def bankState (c : Config) (images : Images) (input : Nat → Input)
    (bank : String × Nat × Casper.U2n.Expr) (t : Nat) : Casper.U2n.Registers bank.2.1 :=
  Casper.U2n.runRegisters bank.2.1
    (Casper.U2n.eval (childConfig c) images (uniformSignal c input) bank.2.2) t

/-- Exhaustive, independent design-time and resolved-domain classifications.
Neither conjunct asserts an order of vendor diagnostics. -/
theorem configuration_coverage (m : Mask) :
    ((m.initialSeed = 0 ∧ seedCallback m.initialSeed = .error .zeroSeed) ∨
     (m.initialSeed ≠ 0 ∧ seedCallback m.initialSeed = .ok ())) ∧
    ((m.logWidth ≤ 0 ∧ resolveRadial m = .error .outsideResolvedDomain) ∨
     (0 < m.logWidth ∧ resolveRadial m =
       .ok ⟨m.initialSeed, m.logWidth.toNat, m.logBinaryPoint⟩)) := by
  constructor
  · by_cases hs : m.initialSeed = 0
    · exact Or.inl ⟨hs, by simp [seedCallback, hs]⟩
    · exact Or.inr ⟨hs, by unfold seedCallback; exact if_neg hs⟩
  · by_cases hw : m.logWidth ≤ 0
    · exact Or.inl ⟨hw, by simp [resolveRadial, hw]⟩
    · exact Or.inr ⟨by omega, by simp [resolveRadial, hw]⟩

theorem admissible_resolution (m : Mask) (h : Admissible m) :
    seedCallback m.initialSeed = .ok () ∧
    resolveRadial m = .ok ⟨m.initialSeed, m.logWidth.toNat, m.logBinaryPoint⟩ ∧
    0 < m.logWidth.toNat := by
  rcases h with ⟨hs, hw⟩
  exact ⟨by unfold seedCallback; exact if_neg hs,
    by simp [resolveRadial, show ¬m.logWidth ≤ 0 by omega], by omega⟩

theorem default_resolution :
    Admissible maskDefaults ∧ seedCallback maskDefaults.initialSeed = .ok () ∧
    resolveRadial maskDefaults = .ok defaultConfig := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

/-- The parent's fixed uniform format lies inside the accepted u2n domain;
every positive resolved radial width and every integer binary point is admitted.
The child hidden setting is fixed false by the source instance. -/
theorem child_resolution (m : Mask) (hw : 0 < m.logWidth) :
    Casper.U2n.resolve ⟨m.logWidth, m.logBinaryPoint, false⟩ ⟨32, false, 0⟩ =
      .ok (childConfig ⟨m.initialSeed, m.logWidth.toNat, m.logBinaryPoint⟩) := by
  simp [Casper.U2n.resolve, childConfig, show ¬m.logWidth ≤ 0 by omega]

theorem child_configuration (c : Config) :
    (childConfig c).inputWidth = 32 ∧
    (childConfig c).logWidth = c.logWidth ∧
    (childConfig c).logBinaryPoint = c.logBinaryPoint ∧
    (childConfig c).inputSigned = false ∧ (childConfig c).inputBinaryPoint = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem uniform_width (c : Config) (input : Nat → Input) (t : Nat) :
    (uniformWord c input t).toNat < 2 ^ 32 :=
  (uniformWord c input t).isLt

theorem uniform_total (c : Config) (input : Nat → Input) (t : Nat) :
    ∃ w, uniformSignal c input t = some w := ⟨_, rfl⟩

theorem execute_shape (c : Config) (images : Images) (input : Nat → Input)
    (horizon : Nat) : (execute c images input horizon).length = horizon := by
  simp [execute]

theorem uniform_initial (c : Config) (input : Nat → Input) :
    uniformState c input 0 = Casper.Blocks.Tt800Uprng.initialState c.initialSeed := rfl

theorem uniform_transition (c : Config) (input : Nat → Input) (t : Nat) :
    uniformState c input (t+1) =
      Casper.Blocks.Tt800Uprng.step (uniformState c input t) (input t) := rfl

theorem normal_bank_transition (c : Config) (images : Images) (input : Nat → Input)
    (bank : String × Nat × Casper.U2n.Expr) (t : Nat) :
    bankState c images input bank (t+1) = Casper.U2n.shiftRegisters
      (bankState c images input bank t)
      (Casper.U2n.eval (childConfig c) images (uniformSignal c input) bank.2.2 t) := rfl

theorem normal_register_inventory :
    Casper.U2n.registerBanks.length = 11 ∧
    (Casper.U2n.registerBanks.map (fun bank => bank.2.1)).sum = 20 :=
  Casper.U2n.register_inventory

theorem state_initial (c : Config) (images : Images) (input : Nat → Input) :
    state c images input 0 =
      (Casper.Blocks.Tt800Uprng.initialState c.initialSeed,
       Casper.U2n.registerBanks.map (fun bank => List.replicate bank.2.1 (some 0))) := by
  simp only [state, uniform_initial, Casper.U2n.state_initial]

end Casper.WhiteGaussianNoise
