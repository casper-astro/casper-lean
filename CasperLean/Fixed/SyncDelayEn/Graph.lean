import CasperLean.Fixed.SyncDelay.Contract

namespace Casper.Fixed.SyncDelayEn
open SyncDelay (Storage MaskValue Graph Node Wire Op)

/-- Enabled calls to the shared initializer. The two-input catalog entry
    uses fixed mode. The third physical input exists only in programmable mode. -/
structure Config where
  storage : Storage
  delayLen : Nat
  programmable : Bool

def fixed (k : Storage) (d : Nat) : Config := ⟨k, d, false⟩

def shared (c : Config) : SyncDelay.Config :=
  ⟨c.storage, c.delayLen, true, c.programmable⟩

def resolve (raw : MaskValue) (prog : Bool) : Option Config :=
  (SyncDelay.resolve raw true prog).map fun a => ⟨a.storage, a.delayLen, a.programmable⟩

theorem resolve_iff (raw : MaskValue) (prog : Bool) (c : Config) :
    resolve raw prog = some c ↔
    raw = .scalar c.storage (.ofNat c.delayLen) ∧ prog = c.programmable := by
  cases c
  cases raw with
  | other => simp [resolve, SyncDelay.resolve]
  | scalar k n => cases n <;> simp [resolve, SyncDelay.resolve, and_assoc] <;> omega

theorem default_resolves : resolve (.scalar .floating 4) false = some (fixed .floating 4) := rfl

def width (c : Config) := SyncDelay.bitWidth (shared c)
def counted (c : Config) : Bool := c.programmable || decide (0 < c.delayLen)

theorem config_coverage (c : Config) :
    (c.delayLen = 0 ∨ c.delayLen = 1 ∨ 2 ≤ c.delayLen) ∧
    resolve (.scalar c.storage (.ofNat c.delayLen)) c.programmable = some c ∧
    (counted c = false ↔ c.delayLen = 0 ∧ c.programmable = false) :=
  ⟨by omega, rfl, by simp [counted, and_comm]⟩

theorem width_exact (c : Config) :
    width c = max 2 (c.delayLen.log2 + 1) := SyncDelay.exact_width (shared c)

theorem width_le_iff (c : Config) (w : Nat) :
    width c ≤ w ↔ 2 ≤ w ∧ c.delayLen < 2^w := SyncDelay.width_le_iff (shared c) w

theorem load_capacity (c : Config) : 2 ≤ width c ∧ c.delayLen < 2^width c :=
  (width_le_iff c _).mp (Nat.le_refl _)

theorem power_boundary (k : Storage) (prog : Bool) (n : Nat) (hn : 2 ≤ n) :
    width ⟨k, 2^n, prog⟩ = n+1 := SyncDelay.power_boundary k true prog n hn

/-- Child identities, xBlock sources, settings and port order. The counter
    has down, load, enable and RPM set, starts at zero and steps by one. -/
def generatedNodes (c : Config) : List Node :=
  let w := width c
  [(.In, .input 1), (.en, .input 2)] ++
  (if c.programmable then [(.delay, .input 3)] else []) ++
  [(.Out, .output 1), (.Constant, .constant 1 w true 0 true),
   (.Constant1, .constant 0 w true 0 true), (.Constant2, .constant c.delayLen w true 0 true),
   (.Constant3, .constant (counted c).toNat 1 true 0 true)] ++
  (if counted c then [(.QualifySync, .logical true 0)] else []) ++
  [(.Logical1, .logical true 0), (.Counter, .counter w true true true true 0 1),
   (.Logical, .logical false 0)] ++
  (if counted c then [(.CounterAdvanced, .delay 1 false), (.DueSync, .logical true 0)] else []) ++
  (if c.programmable then [(.DelayIsZero, .relational true 0), (.ZeroDelaySync, .logical true 0),
    (.ProgrammableSync, .logical false 0)] else []) ++
  [(.Mux, .mux true 8 2 0), (.Relational, .relational true 0), (.Relational1, .relational false 0)]

def generatedWires (c : Config) : List Wire :=
  let load := if counted c then SyncDelay.Id.QualifySync else .In
  let din := if c.programmable then SyncDelay.Id.delay else .Constant2
  let selected := if c.programmable then SyncDelay.Id.ProgrammableSync
                  else if counted c then .DueSync else .Relational
  [⟨.Mux, 1, .Out, 1⟩] ++
  (if counted c then [⟨.In, 1, .QualifySync, 1⟩, ⟨.en, 1, .QualifySync, 2⟩] else []) ++
  [⟨.Logical, 1, .Logical1, 1⟩, ⟨.en, 1, .Logical1, 2⟩,
   ⟨load, 1, .Counter, 1⟩, ⟨din, 1, .Counter, 2⟩, ⟨.Logical1, 1, .Counter, 3⟩,
   ⟨load, 1, .Logical, 1⟩, ⟨.Relational1, 1, .Logical, 2⟩] ++
  (if counted c then [⟨.Logical1, 1, .CounterAdvanced, 1⟩, ⟨.Relational, 1, .DueSync, 1⟩,
    ⟨.CounterAdvanced, 1, .DueSync, 2⟩] else []) ++
  (if c.programmable then [⟨.delay, 1, .DelayIsZero, 1⟩, ⟨.Constant1, 1, .DelayIsZero, 2⟩,
    ⟨load, 1, .ZeroDelaySync, 1⟩, ⟨.DelayIsZero, 1, .ZeroDelaySync, 2⟩,
    ⟨.DueSync, 1, .ProgrammableSync, 1⟩, ⟨.ZeroDelaySync, 1, .ProgrammableSync, 2⟩] else []) ++
  [⟨.Constant3, 1, .Mux, 1⟩, ⟨.In, 1, .Mux, 2⟩, ⟨selected, 1, .Mux, 3⟩,
   ⟨.Constant, 1, .Relational, 1⟩, ⟨.Counter, 1, .Relational, 2⟩,
   ⟨.Counter, 1, .Relational1, 1⟩, ⟨.Constant1, 1, .Relational1, 2⟩]

def generate (c : Config) : Graph := ⟨generatedNodes c, generatedWires c⟩

theorem shared_generator (c : Config) : generate c = SyncDelay.generate (shared c) := by
  rcases c with ⟨k, d, p⟩
  cases p <;> cases d <;> rfl

/-- The independent destination pin table also fixes all child parameters. -/
theorem graph_exact (c : Config) :
    generate c = SyncDelay.layout
      (SyncDelay.rows c.delayLen (max 2 (c.delayLen.log2+1)) true c.programmable) := by
  rw [shared_generator]
  exact SyncDelay.graph_exact (shared c)

theorem graph_size (c : Config) :
    ((generate c).nodes.length, (generate c).wires.length) =
      if c.programmable then (20, 26) else if c.delayLen = 0 then (13, 15) else (16, 20) := by
  rcases c with ⟨k, d, p⟩
  cases p <;> cases d <;> rfl

/-- No cache gate occurs between typed admission and drawing. -/
def initializeDrawing (prior : Option Graph) (raw : MaskValue) (prog : Bool) : SyncDelay.Outcome :=
  match resolve raw prog with
  | none => .rejected prior
  | some c => .drawn (generate c)

theorem rejected_before_draw (prior : Option Graph) (raw : MaskValue) (p : Bool) :
    initializeDrawing prior raw p = .rejected prior ↔ resolve raw p = none := by
  unfold initializeDrawing
  cases resolve raw p <;> simp

theorem unconditional_draw (prior : Option Graph) (c : Config) :
    initializeDrawing prior (.scalar c.storage (.ofNat c.delayLen)) c.programmable =
      .drawn (SyncDelay.generate ⟨c.storage, c.delayLen, true, c.programmable⟩) := by
  change SyncDelay.Outcome.drawn (generate c) = _
  rw [shared_generator]
  rfl

end Casper.Fixed.SyncDelayEn
