import CasperLean.Fixed.SyncDelay.Width

namespace Casper.Fixed.SyncDelay

inductive Id where
  | In | en | delay | Out | Constant | Constant1 | Constant2 | Constant3
  | QualifySync | Logical1 | Counter | Logical | CounterAdvanced | DueSync
  | DelayIsZero | ZeroDelaySync | ProgrammableSync | Mux | Relational | Relational1
  | warnLogical | warnRelational1
  deriving BEq

/-- Inactive mux format retained even under full precision. The counter is
    unsigned, free-running, point zero, no reset. All signals have one driver. -/
inductive Op where
  | input (port : Nat)
  | output (port : Nat)
  | constant (value bits : Nat) (unsigned : Bool) (point : Nat) (explicitPeriod : Bool)
  | counter (bits : Nat) (down load en rpm : Bool) (initial step : Nat)
  | logical (isAnd : Bool) (latency : Nat)
  | relational (equal : Bool) (latency : Nat)
  | delay (latency : Nat) (en : Bool)
  | mux (signed : Bool) (bits point latency : Nat)
  | warning

abbrev Node := Id × Op

structure Wire where
  src : Id
  srcPort : Nat
  dst : Id
  dstPort : Nat

structure Graph where
  nodes : List Node
  wires : List Wire

def useCounter (c : Config) : Bool := !(decide (c.delayLen = 0) && !c.programmable)
def gated (c : Config) : Bool := c.enabled && useCounter c

/-- xInport order, xOutport, then xBlock calls in creation order. -/
def generatedNodes (c : Config) : List Node :=
  let w := bitWidth c
  let constant (v b : Nat) := Op.constant v b true 0 true
  [(.In, .input 1)] ++
  (if c.enabled then [(.en, .input 2)] else []) ++
  (if c.programmable then [(.delay, .input (if c.enabled then 3 else 2))] else []) ++
  [(.Out, .output 1), (.Constant, constant 1 w), (.Constant1, constant 0 w),
   (.Constant2, constant c.delayLen w), (.Constant3, constant (useCounter c).toNat 1)] ++
  (if gated c then [(.QualifySync, .logical true 0)] else []) ++
  (if c.enabled then [(.Logical1, .logical true 0)] else []) ++
  [(.Counter, .counter w true true true true 0 1), (.Logical, .logical false 0)] ++
  (if gated c then [(.CounterAdvanced, .delay 1 false), (.DueSync, .logical true 0)] else []) ++
  (if c.programmable then [(.DelayIsZero, .relational true 0), (.ZeroDelaySync, .logical true 0),
    (.ProgrammableSync, .logical false 0)] else []) ++
  [(.Mux, .mux true 8 2 0), (.Relational, .relational true 0), (.Relational1, .relational false 0)]

/-- Signal aliases resolved in the order of the initializer. -/
def generatedWires (c : Config) : List Wire :=
  let accepted := if gated c then Id.QualifySync else .In
  let ce := if c.enabled then Id.Logical1 else .Logical
  let din := if c.programmable then Id.delay else .Constant2
  let due := if gated c then Id.DueSync else .Relational
  let delayed := if c.programmable then Id.ProgrammableSync else due
  [⟨.Mux, 1, .Out, 1⟩] ++
  (if gated c then [⟨.In, 1, .QualifySync, 1⟩, ⟨.en, 1, .QualifySync, 2⟩] else []) ++
  (if c.enabled then [⟨.Logical, 1, .Logical1, 1⟩, ⟨.en, 1, .Logical1, 2⟩] else []) ++
  [⟨accepted, 1, .Counter, 1⟩, ⟨din, 1, .Counter, 2⟩, ⟨ce, 1, .Counter, 3⟩,
   ⟨accepted, 1, .Logical, 1⟩, ⟨.Relational1, 1, .Logical, 2⟩] ++
  (if gated c then [⟨ce, 1, .CounterAdvanced, 1⟩, ⟨.Relational, 1, .DueSync, 1⟩,
    ⟨.CounterAdvanced, 1, .DueSync, 2⟩] else []) ++
  (if c.programmable then [⟨.delay, 1, .DelayIsZero, 1⟩, ⟨.Constant1, 1, .DelayIsZero, 2⟩,
    ⟨accepted, 1, .ZeroDelaySync, 1⟩, ⟨.DelayIsZero, 1, .ZeroDelaySync, 2⟩,
    ⟨due, 1, .ProgrammableSync, 1⟩, ⟨.ZeroDelaySync, 1, .ProgrammableSync, 2⟩] else []) ++
  [⟨.Constant3, 1, .Mux, 1⟩, ⟨.In, 1, .Mux, 2⟩, ⟨delayed, 1, .Mux, 3⟩,
   ⟨.Constant, 1, .Relational, 1⟩, ⟨.Counter, 1, .Relational, 2⟩,
   ⟨.Counter, 1, .Relational1, 1⟩, ⟨.Constant1, 1, .Relational1, 2⟩]

def generate (c : Config) : Graph := ⟨generatedNodes c, generatedWires c⟩

/-- Independent pin table. A row binds the primitive to all its inputs in
    destination-port order. Output pin comes first in the wire inventory. -/
structure Row where
  id : Id
  op : Op
  drivers : List Id

def rows (d w : Nat) (en prog : Bool) : List Row :=
  let active := prog || decide (d ≠ 0)
  let qualify := active && en
  let trigger := if qualify then Id.QualifySync else .In
  let pulse := if qualify then Id.DueSync else .Relational
  [⟨.In, .input 1, []⟩] ++
  (if en then [⟨.en, .input 2, []⟩] else []) ++
  (if prog then [⟨.delay, .input (2 + en.toNat), []⟩] else []) ++
  [⟨.Out, .output 1, [.Mux]⟩, ⟨.Constant, .constant 1 w true 0 true, []⟩,
   ⟨.Constant1, .constant 0 w true 0 true, []⟩, ⟨.Constant2, .constant d w true 0 true, []⟩,
   ⟨.Constant3, .constant (if active then 1 else 0) 1 true 0 true, []⟩] ++
  (if qualify then [⟨.QualifySync, .logical true 0, [.In, .en]⟩] else []) ++
  (if en then [⟨.Logical1, .logical true 0, [.Logical, .en]⟩] else []) ++
  [⟨.Counter, .counter w true true true true 0 1,
    [trigger, if prog then .delay else .Constant2, if en then .Logical1 else .Logical]⟩,
   ⟨.Logical, .logical false 0, [trigger, .Relational1]⟩] ++
  (if qualify then [⟨.CounterAdvanced, .delay 1 false, [.Logical1]⟩,
    ⟨.DueSync, .logical true 0, [.Relational, .CounterAdvanced]⟩] else []) ++
  (if prog then [⟨.DelayIsZero, .relational true 0, [.delay, .Constant1]⟩,
    ⟨.ZeroDelaySync, .logical true 0, [trigger, .DelayIsZero]⟩,
    ⟨.ProgrammableSync, .logical false 0, [pulse, .ZeroDelaySync]⟩] else []) ++
  [⟨.Mux, .mux true 8 2 0, [.Constant3, .In, if prog then .ProgrammableSync else pulse]⟩,
   ⟨.Relational, .relational true 0, [.Constant, .Counter]⟩,
   ⟨.Relational1, .relational false 0, [.Counter, .Constant1]⟩]

def connect (dst : Id) (port : Nat) : List Id → List Wire
  | [] => []
  | src :: rest => ⟨src, 1, dst, port⟩ :: connect dst (port + 1) rest

def layout (rs : List Row) : Graph :=
  ⟨rs.map fun r => (r.id, r.op), rs.flatMap fun r => connect r.id 1 r.drivers⟩

theorem graph_exact (c : Config) :
    generate c = layout (rows c.delayLen (max 2 (c.delayLen.log2+1)) c.enabled c.programmable) := by
  rw [← exact_width]
  rcases c with ⟨k, d, en, prog⟩
  cases d <;> cases en <;> cases prog <;> rfl

/-- Static SID 237, normalized into the same order as the generator, plus
    the two disconnected warning blocks. Width is the saved host result. -/
def savedGraph (d hostCeil : Nat) : Graph :=
  let w := savedWidth hostCeil
  ⟨[(.In, .input 1), (.Out, .output 1), (.Constant, .constant 1 w true 0 true),
    (.Constant1, .constant 0 w true 0 true), (.Constant2, .constant d w true 0 true),
    (.Constant3, .constant (if d = 0 then 0 else 1) 1 true 0 true),
    (.Counter, .counter w true true true true 0 1), (.Logical, .logical false 0),
    (.Mux, .mux true 8 2 0), (.Relational, .relational true 0), (.Relational1, .relational false 0),
    (.warnLogical, .warning), (.warnRelational1, .warning)],
   [⟨.Mux, 1, .Out, 1⟩, ⟨.In, 1, .Counter, 1⟩, ⟨.Constant2, 1, .Counter, 2⟩, ⟨.Logical, 1, .Counter, 3⟩,
    ⟨.In, 1, .Logical, 1⟩, ⟨.Relational1, 1, .Logical, 2⟩, ⟨.Constant3, 1, .Mux, 1⟩,
    ⟨.In, 1, .Mux, 2⟩, ⟨.Relational, 1, .Mux, 3⟩, ⟨.Constant, 1, .Relational, 1⟩,
    ⟨.Counter, 1, .Relational, 2⟩, ⟨.Counter, 1, .Relational1, 1⟩,
    ⟨.Constant1, 1, .Relational1, 2⟩]⟩

def withWarnings (g : Graph) : Graph :=
  { g with nodes := g.nodes ++ [(.warnLogical, .warning), (.warnRelational1, .warning)] }

theorem saved_layout (d host : Nat) :
    savedGraph d host = withWarnings (layout (rows d (max 2 host) false false)) := by
  cases d <;> rfl

theorem saved_agreement (k : Storage) (d host : Nat)
    (h : savedWidth host = bitWidth ⟨k, d, false, false⟩) :
    savedGraph d host = withWarnings (generate ⟨k, d, false, false⟩) := by
  rw [saved_width_exact] at h
  rw [saved_layout, h, exact_width, graph_exact]

/-- There is no cache lookup or state write in sync_delay_init. Prior drawings
    are observable only on a failed typed admission, before any xBlock call. -/
inductive Outcome where
  | rejected (prior : Option Graph)
  | drawn (graph : Graph)

def initializeDrawing (prior : Option Graph) (raw : MaskValue) (en prog : Bool) : Outcome :=
  match resolve raw en prog with
  | none => .rejected prior
  | some c => .drawn (generate c)

theorem rejected_before_draw (prior : Option Graph) (raw : MaskValue) (en prog : Bool) :
    initializeDrawing prior raw en prog = .rejected prior ↔ resolve raw en prog = none := by
  unfold initializeDrawing
  cases resolve raw en prog <;> simp

theorem unconditional_draw (prior : Option Graph) (c : Config) :
    initializeDrawing prior (.scalar c.storage (.ofNat c.delayLen)) c.enabled c.programmable =
      .drawn (layout (rows c.delayLen (max 2 (c.delayLen.log2+1)) c.enabled c.programmable)) := by
  rw [← graph_exact]
  rfl

end Casper.Fixed.SyncDelay
