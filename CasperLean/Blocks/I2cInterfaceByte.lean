import CasperLean.Blocks.I2cInterfaceBit

namespace Casper.Blocks.I2cInterface

/-- The byte-controller inputs at a system-clock edge. The integrated yellow
block ties `nReset` high; retaining it here records the child port exactly. -/
structure ByteInput where
  rst : Bool
  nReset : Bool
  ena : Bool
  prescale : BitVec 16
  start : Bool
  stop : Bool
  read : Bool
  write : Bool
  ackIn : Bool
  din : BitVec 8
  scl : Bool
  sda : Bool

/-- Registers from i2c_master_byte_ctrl.v, including its internal bit engine.
The raw five-bit phase preserves the source's illegal-state hold branch. -/
structure ByteState where
  bit : BitState
  sr : BitVec 8
  count : BitVec 3
  phase : BitVec 5
  coreCmd : BitVec 4
  coreTxd : Bool
  shift : Bool
  ld : Bool
  cmdAck : Bool
  ackOut : Bool

/-- A reference reset configuration with the bit controller's two unreset
seeds explicit. This constructor is not a claim about a cold hardware start. -/
def byteInitial (doutSeed delayedSclSeed : Bool) : ByteState :=
  { bit := bitInitial doutSeed delayedSclSeed, sr := 0, count := 0,
    phase := 0, coreCmd := 0, coreTxd := false, shift := false,
    ld := false, cmdAck := false, ackOut := false }

def byteBitInput (s : ByteState) (i : ByteInput) : BitInput :=
  { rst := i.rst, nReset := i.nReset, ena := i.ena,
    prescale := i.prescale, cmd := s.coreCmd, din := s.coreTxd,
    scl := i.scl, sda := i.sda }

/-- RTL concatenation `{sr[6:0], core_rxd}`. -/
def byteShiftWord (w : BitVec 8) (b : Bool) : BitVec 8 :=
  (w <<< 1) ||| (if b then 1 else 0)

def byteDataStep (s : ByteState) (i : ByteInput) : BitVec 8 :=
  if !i.nReset || i.rst then 0
  else if s.ld then i.din
  else if s.shift then byteShiftWord s.sr s.bit.dout
  else s.sr

def byteCountStep (s : ByteState) (i : ByteInput) : BitVec 3 :=
  if !i.nReset || i.rst then 0
  else if s.ld then 7
  else if s.shift then s.count - 1
  else s.count

def byteGo (s : ByteState) (i : ByteInput) : Bool :=
  (i.read || i.write || i.stop) && !s.cmdAck

/-- Execute the nonblocking byte-FSM assignments. The register-bank and child
updates are composed separately, so every right-hand side sees the old state. -/
def byteControlStep (s : ByteState) (i : ByteInput) : ByteState :=
  if !i.nReset || i.rst || s.bit.al then
    { s with phase := 0, coreCmd := 0, coreTxd := false, shift := false,
             ld := false, cmdAck := false, ackOut := false }
  else
    let n := { s with coreTxd := s.sr.getLsbD 7, shift := false,
                      ld := false, cmdAck := false }
    if s.phase = 0 then
      if byteGo s i then
        if i.start then { n with phase := 1, coreCmd := 1, ld := true }
        else if i.read then { n with phase := 2, coreCmd := 8, ld := true }
        else if i.write then { n with phase := 4, coreCmd := 4, ld := true }
        else { n with phase := 16, coreCmd := 2, ld := true }
      else n
    else if s.phase = 1 then
      if s.bit.cmdAck then
        if i.read then { n with phase := 2, coreCmd := 8, ld := true }
        else { n with phase := 4, coreCmd := 4, ld := true }
      else n
    else if s.phase = 4 then
      if s.bit.cmdAck then
        if s.count = 0 then { n with phase := 8, coreCmd := 8 }
        else { n with phase := 4, coreCmd := 4, shift := true }
      else n
    else if s.phase = 2 then
      if s.bit.cmdAck then
        if s.count = 0 then
          { n with phase := 8, coreCmd := 4, shift := true, coreTxd := i.ackIn }
        else
          { n with phase := 2, coreCmd := 8, shift := true, coreTxd := i.ackIn }
      else n
    else if s.phase = 8 then
      if s.bit.cmdAck then
        if i.stop then
          { n with phase := 16, coreCmd := 2, ackOut := s.bit.dout, coreTxd := true }
        else
          { n with phase := 0, coreCmd := 0, ackOut := s.bit.dout,
                   coreTxd := true, cmdAck := true }
      else { n with coreTxd := i.ackIn }
    else if s.phase = 16 then
      if s.bit.cmdAck then { n with phase := 0, coreCmd := 0, cmdAck := true }
      else n
    else n

def byteStep (s : ByteState) (i : ByteInput) : ByteState :=
  let n := byteControlStep s i
  { n with bit := bitStep s.bit (byteBitInput s i),
           sr := byteDataStep s i, count := byteCountStep s i }

/-- Public relational table for the seven byte-control outputs. It is separate
from the executable record-update implementation. -/
def ByteControlEq (n : ByteState) (phase : BitVec 5) (cmd : BitVec 4)
    (txd shift ld ack ackOut : Bool) : Prop :=
  n.phase = phase ∧ n.coreCmd = cmd ∧ n.coreTxd = txd ∧
  n.shift = shift ∧ n.ld = ld ∧ n.cmdAck = ack ∧ n.ackOut = ackOut

def ByteControlSpec (s : ByteState) (i : ByteInput) (n : ByteState) : Prop :=
  if !i.nReset || i.rst || s.bit.al then
    ByteControlEq n 0 0 false false false false false
  else if s.phase = 0 then
    if (i.read || i.write || i.stop) && !s.cmdAck then
      if i.start then ByteControlEq n 1 1 (s.sr.getLsbD 7) false true false s.ackOut
      else if i.read then ByteControlEq n 2 8 (s.sr.getLsbD 7) false true false s.ackOut
      else if i.write then ByteControlEq n 4 4 (s.sr.getLsbD 7) false true false s.ackOut
      else ByteControlEq n 16 2 (s.sr.getLsbD 7) false true false s.ackOut
    else ByteControlEq n s.phase s.coreCmd (s.sr.getLsbD 7) false false false s.ackOut
  else if s.phase = 1 then
    if s.bit.cmdAck then
      if i.read then ByteControlEq n 2 8 (s.sr.getLsbD 7) false true false s.ackOut
      else ByteControlEq n 4 4 (s.sr.getLsbD 7) false true false s.ackOut
    else ByteControlEq n s.phase s.coreCmd (s.sr.getLsbD 7) false false false s.ackOut
  else if s.phase = 4 then
    if s.bit.cmdAck then
      if s.count = 0 then ByteControlEq n 8 8 (s.sr.getLsbD 7) false false false s.ackOut
      else ByteControlEq n 4 4 (s.sr.getLsbD 7) true false false s.ackOut
    else ByteControlEq n s.phase s.coreCmd (s.sr.getLsbD 7) false false false s.ackOut
  else if s.phase = 2 then
    if s.bit.cmdAck then
      if s.count = 0 then ByteControlEq n 8 4 i.ackIn true false false s.ackOut
      else ByteControlEq n 2 8 i.ackIn true false false s.ackOut
    else ByteControlEq n s.phase s.coreCmd (s.sr.getLsbD 7) false false false s.ackOut
  else if s.phase = 8 then
    if s.bit.cmdAck then
      if i.stop then ByteControlEq n 16 2 true false false false s.bit.dout
      else ByteControlEq n 0 0 true false false true s.bit.dout
    else ByteControlEq n s.phase s.coreCmd i.ackIn false false false s.ackOut
  else if s.phase = 16 then
    if s.bit.cmdAck then ByteControlEq n 0 0 (s.sr.getLsbD 7) false false true s.ackOut
    else ByteControlEq n s.phase s.coreCmd (s.sr.getLsbD 7) false false false s.ackOut
  else ByteControlEq n s.phase s.coreCmd (s.sr.getLsbD 7) false false false s.ackOut

/-- A complete independent clock relation: child input wiring, load/shift
priority, modulo-width counter arithmetic, and the control table. -/
def ByteStepSpec (s : ByteState) (i : ByteInput) (n : ByteState) : Prop :=
  BitStepSpec s.bit
    { rst := i.rst, nReset := i.nReset, ena := i.ena,
      prescale := i.prescale, cmd := s.coreCmd, din := s.coreTxd,
      scl := i.scl, sda := i.sda } n.bit ∧
  n.sr = (if !i.nReset || i.rst then 0 else if s.ld then i.din
    else if s.shift then (s.sr <<< 1) ||| (if s.bit.dout then 1 else 0)
    else s.sr) ∧
  n.count = (if !i.nReset || i.rst then 0 else if s.ld then 7
    else if s.shift then s.count - 1 else s.count) ∧
  ByteControlSpec s i n

theorem byteControl_refines (s : ByteState) (i : ByteInput) :
    ByteControlSpec s i (byteControlStep s i) := by
  by_cases hr : (!i.nReset || i.rst || s.bit.al) = true
  · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
  · by_cases h0 : s.phase = 0
    · by_cases hg : ((i.read || i.write || i.stop) && !s.cmdAck) = true
      · by_cases hst : i.start = true
        · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
        · by_cases hrd : i.read = true
          · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
          · by_cases hwr : i.write = true
            · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
            · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
      · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
    · by_cases h1 : s.phase = 1
      · by_cases ha : s.bit.cmdAck = true
        · by_cases hrd : i.read = true
          · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
          · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
        · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
      · by_cases h4 : s.phase = 4
        · by_cases ha : s.bit.cmdAck = true
          · by_cases hc : s.count = 0
            · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
            · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
          · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
        · by_cases h2 : s.phase = 2
          · by_cases ha : s.bit.cmdAck = true
            · by_cases hc : s.count = 0
              · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
              · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
            · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
          · by_cases h8 : s.phase = 8
            · by_cases ha : s.bit.cmdAck = true
              · by_cases hst : i.stop = true
                · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
                · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
              · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
            · by_cases h16 : s.phase = 16
              · by_cases ha : s.bit.cmdAck = true
                · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
                · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]
              · simp_all [ByteControlSpec, byteControlStep, byteGo, ByteControlEq]

theorem byteStep_refines (s : ByteState) (i : ByteInput) :
    ByteStepSpec s i (byteStep s i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [byteStep, byteBitInput] using bitStep_refines s.bit (byteBitInput s i)
  · rfl
  · rfl
  · simpa [byteStep, ByteControlSpec, ByteControlEq] using byteControl_refines s i

theorem byteControlSpec_unique (s : ByteState) (i : ByteInput) (a b : ByteState)
    (ha : ByteControlSpec s i a) (hb : ByteControlSpec s i b) :
    ByteControlEq a b.phase b.coreCmd b.coreTxd b.shift b.ld b.cmdAck b.ackOut := by
  by_cases hr : (!i.nReset || i.rst || s.bit.al) = true
  · rw [ByteControlSpec, if_pos hr] at ha hb
    rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
    rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
    exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
      ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
  · by_cases h0 : s.phase = 0
    · by_cases hg : ((i.read || i.write || i.stop) && !s.cmdAck) = true
      · by_cases hst : i.start = true
        · rw [ByteControlSpec, if_neg hr, if_pos h0, if_pos hg, if_pos hst] at ha hb
          rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
          rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
          exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
            ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
        · by_cases hrd : i.read = true
          · rw [ByteControlSpec, if_neg hr, if_pos h0, if_pos hg, if_neg hst, if_pos hrd] at ha hb
            rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
            rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
            exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
              ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
          · by_cases hwr : i.write = true
            · rw [ByteControlSpec, if_neg hr, if_pos h0, if_pos hg, if_neg hst, if_neg hrd, if_pos hwr] at ha hb
              rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
              rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
              exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
            · rw [ByteControlSpec, if_neg hr, if_pos h0, if_pos hg, if_neg hst, if_neg hrd, if_neg hwr] at ha hb
              rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
              rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
              exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
      · rw [ByteControlSpec, if_neg hr, if_pos h0, if_neg hg] at ha hb
        rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
        rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
        exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
          ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
    · by_cases h1 : s.phase = 1
      · by_cases hAck : s.bit.cmdAck = true
        · by_cases hrd : i.read = true
          · rw [ByteControlSpec, if_neg hr, if_neg h0, if_pos h1, if_pos hAck, if_pos hrd] at ha hb
            rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
            rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
            exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
              ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
          · rw [ByteControlSpec, if_neg hr, if_neg h0, if_pos h1, if_pos hAck, if_neg hrd] at ha hb
            rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
            rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
            exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
              ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
        · rw [ByteControlSpec, if_neg hr, if_neg h0, if_pos h1, if_neg hAck] at ha hb
          rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
          rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
          exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
            ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
      · by_cases h4 : s.phase = 4
        · by_cases hAck : s.bit.cmdAck = true
          · by_cases hc : s.count = 0
            · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_pos h4, if_pos hAck, if_pos hc] at ha hb
              rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
              rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
              exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
            · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_pos h4, if_pos hAck, if_neg hc] at ha hb
              rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
              rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
              exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
          · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_pos h4, if_neg hAck] at ha hb
            rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
            rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
            exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
              ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
        · by_cases h2 : s.phase = 2
          · by_cases hAck : s.bit.cmdAck = true
            · by_cases hc : s.count = 0
              · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_pos h2, if_pos hAck, if_pos hc] at ha hb
                rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                  ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
              · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_pos h2, if_pos hAck, if_neg hc] at ha hb
                rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                  ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
            · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_pos h2, if_neg hAck] at ha hb
              rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
              rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
              exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
          · by_cases h8 : s.phase = 8
            · by_cases hAck : s.bit.cmdAck = true
              · by_cases hst : i.stop = true
                · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_neg h2, if_pos h8, if_pos hAck, if_pos hst] at ha hb
                  rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                  rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                  exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                    ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
                · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_neg h2, if_pos h8, if_pos hAck, if_neg hst] at ha hb
                  rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                  rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                  exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                    ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
              · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_neg h2, if_pos h8, if_neg hAck] at ha hb
                rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                  ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
            · by_cases h16 : s.phase = 16
              · by_cases hAck : s.bit.cmdAck = true
                · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_neg h2, if_neg h8, if_pos h16, if_pos hAck] at ha hb
                  rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                  rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                  exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                    ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
                · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_neg h2, if_neg h8, if_pos h16, if_neg hAck] at ha hb
                  rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                  rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                  exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                    ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩
              · rw [ByteControlSpec, if_neg hr, if_neg h0, if_neg h1, if_neg h4, if_neg h2, if_neg h8, if_neg h16] at ha hb
                rcases ha with ⟨ap, ac, av, ash, ald, aa, ao⟩
                rcases hb with ⟨bp, bc, bt, bsh, bld, ba, bo⟩
                exact ⟨ap.trans bp.symm, ac.trans bc.symm, av.trans bt.symm,
                  ash.trans bsh.symm, ald.trans bld.symm, aa.trans ba.symm, ao.trans bo.symm⟩

/-- The independent relation specifies exactly one entire child-composed
successor, including every filter, divider, protocol, and byte register. -/
theorem byteStep_spec_iff (s : ByteState) (i : ByteInput) (n : ByteState) :
    ByteStepSpec s i n ↔ n = byteStep s i := by
  constructor
  · intro h
    have canonical := byteStep_refines s i
    have bits : n.bit = (byteStep s i).bit := by
      have hn := (bitStep_spec_iff s.bit (byteBitInput s i) n.bit).mp h.1
      simpa [byteStep] using hn
    have data : n.sr = (byteStep s i).sr := h.2.1.trans canonical.2.1.symm
    have count : n.count = (byteStep s i).count := h.2.2.1.trans canonical.2.2.1.symm
    have controls := byteControlSpec_unique s i n (byteStep s i) h.2.2.2 canonical.2.2.2
    clear h canonical
    rcases controls with ⟨cp, cc, ct, cshift, cld, ca, co⟩
    cases n
    cases he : byteStep s i
    simp_all only [ByteState.mk.injEq]
  · intro h
    subst n
    exact byteStep_refines s i

/-- Every inserted sample is at bit zero and the previous high bit is discarded. -/
theorem byteShiftWord_lsb (w : BitVec 8) (b : Bool) :
    (byteShiftWord w b).getLsbD 0 = b := by
  cases b <;> simp [byteShiftWord, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]

/-- The exact eight-sample packing order, quantified over every previous word
and every bit identity, is MSB first. No initial payload survives eight shifts. -/
theorem byteShiftWord_eight (w : BitVec 8)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    byteShiftWord (byteShiftWord (byteShiftWord (byteShiftWord
      (byteShiftWord (byteShiftWord (byteShiftWord (byteShiftWord w b0) b1) b2) b3)
      b4) b5) b6) b7 =
    ((if b0 then (128 : BitVec 8) else 0) |||
     (if b1 then (64 : BitVec 8) else 0) |||
     (if b2 then (32 : BitVec 8) else 0) |||
     (if b3 then (16 : BitVec 8) else 0) |||
     (if b4 then (8 : BitVec 8) else 0) |||
     (if b5 then (4 : BitVec 8) else 0) |||
     (if b6 then (2 : BitVec 8) else 0) |||
     (if b7 then (1 : BitVec 8) else 0)) := by
  have shiftPos (x : BitVec 8) (b : Bool) (j : Nat)
      (hj : 0 < j) (h8 : j < 8) :
      (byteShiftWord x b).getLsbD j = x.getLsbD (j - 1) := by
    have hprev : j - 1 < 8 := by omega
    have h0 : j ≠ 0 := by omega
    have h1 : ¬ j < 1 := by omega
    cases b <;> simp [byteShiftWord, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, h8, h0, h1, BitVec.getLsbD_eq_getElem hprev]
  have getIte (b : Bool) (x y : BitVec 8) (j : Nat) :
      (if b then x else y).getLsbD j =
        (if b then x.getLsbD j else y.getLsbD j) := by
    cases b <;> rfl
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases index with h | h | h | h | h | h | h | h <;> subst j <;>
    simp only [byteShiftWord_lsb, shiftPos, getIte, BitVec.getLsbD_or,
      BitVec.getLsbD_ofNat, Nat.reduceLT, Nat.reduceSub] <;> simp

theorem byte_load_priority (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst) = false) (hl : s.ld = true) :
    (byteStep s i).sr = i.din ∧ (byteStep s i).count = 7 := by
  simp [byteStep, byteDataStep, byteCountStep, hr, hl]

theorem byte_sample_exact (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst) = false) (hl : s.ld = false)
    (hs : s.shift = true) :
    (byteStep s i).sr = byteShiftWord s.sr s.bit.dout ∧
    (byteStep s i).count = s.count - 1 := by
  simp [byteStep, byteDataStep, byteCountStep, hr, hl, hs]

theorem byte_bank_holds_without_event (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst) = false) (hl : s.ld = false)
    (hs : s.shift = false) :
    (byteStep s i).sr = s.sr ∧ (byteStep s i).count = s.count := by
  simp [byteStep, byteDataStep, byteCountStep, hr, hl, hs]

theorem byte_start_alone_does_not_launch (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 0)
    (hrd : i.read = false) (hwr : i.write = false) (hst : i.stop = false) :
    (byteStep s i).phase = 0 ∧ (byteStep s i).coreCmd = s.coreCmd ∧
    (byteStep s i).ld = false := by
  simp [byteStep, byteControlStep, byteGo, hr, hp, hrd, hwr, hst]

theorem byte_read_wins_simultaneous_request (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 0)
    (ha : s.cmdAck = false) (hst : i.start = false) (hrd : i.read = true) :
    (byteStep s i).phase = 2 ∧ (byteStep s i).coreCmd = 8 ∧
    (byteStep s i).ld = true := by
  simp [byteStep, byteControlStep, byteGo, hr, hp, ha, hst, hrd]

theorem byte_start_without_read_selects_write (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 1)
    (ha : s.bit.cmdAck = true) (hrd : i.read = false) :
    (byteStep s i).phase = 4 ∧ (byteStep s i).coreCmd = 4 ∧
    (byteStep s i).ld = true := by
  simp [byteStep, byteControlStep, hr, hp, ha, hrd]

theorem byte_read_last_sample (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 2)
    (ha : s.bit.cmdAck = true) (hc : s.count = 0) :
    (byteStep s i).phase = 8 ∧ (byteStep s i).coreCmd = 4 ∧
    (byteStep s i).shift = true ∧ (byteStep s i).coreTxd = i.ackIn := by
  simp [byteStep, byteControlStep, hr, hp, ha, hc]

/-- With adjacent phase-service edges, the bit engine can redispatch the old
READ command while the byte engine selects WRITE for the acknowledgement.
This preserves the pinned RTL's simultaneous old-state assignments. -/
theorem byte_fast_read_ack_redispatch (s : ByteState) (i : ByteInput)
    (hn : i.nReset = true) (hr : i.rst = false)
    (hp : s.phase = 2) (hc : s.count = 0) (hcmd : s.coreCmd = 8)
    (hbp : s.bit.phase = 0) (hclk : s.bit.clkEn = true)
    (hal : s.bit.al = false) (hack : s.bit.cmdAck = true) :
    (byteStep s i).phase = 8 ∧ (byteStep s i).coreCmd = 4 ∧
    (byteStep s i).bit.phase = 512 ∧ (byteStep s i).shift = true := by
  simp [byteStep, byteControlStep, byteBitInput, bitStep, bitPhaseStep,
    bitAdvance, bitLaunch, hn, hr, hp, hc, hcmd, hbp, hclk, hal, hack]

theorem byte_write_last_bit_does_not_shift (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 4)
    (ha : s.bit.cmdAck = true) (hc : s.count = 0) :
    (byteStep s i).phase = 8 ∧ (byteStep s i).coreCmd = 8 ∧
    (byteStep s i).shift = false := by
  simp [byteStep, byteControlStep, hr, hp, ha, hc]

theorem byte_ack_completes_without_stop (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 8)
    (ha : s.bit.cmdAck = true) (hst : i.stop = false) :
    (byteStep s i).phase = 0 ∧ (byteStep s i).coreCmd = 0 ∧
    (byteStep s i).cmdAck = true ∧ (byteStep s i).ackOut = s.bit.dout := by
  simp [byteStep, byteControlStep, hr, hp, ha, hst]

theorem byte_stop_completes (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false) (hp : s.phase = 16)
    (ha : s.bit.cmdAck = true) :
    (byteStep s i).phase = 0 ∧ (byteStep s i).coreCmd = 0 ∧
    (byteStep s i).cmdAck = true := by
  simp [byteStep, byteControlStep, hr, hp, ha]

theorem byte_illegal_phase_holds (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = false)
    (h0 : s.phase ≠ 0) (h1 : s.phase ≠ 1) (h2 : s.phase ≠ 2)
    (h4 : s.phase ≠ 4) (h8 : s.phase ≠ 8) (h16 : s.phase ≠ 16) :
    (byteStep s i).phase = s.phase ∧ (byteStep s i).coreCmd = s.coreCmd ∧
    (byteStep s i).cmdAck = false := by
  simp only [byteStep, byteControlStep, hr, Bool.false_eq_true, ite_false,
    h0, h1, h2, h4, h8, h16, and_self]

theorem byte_reset_bank (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst) = true) :
    (byteStep s i).sr = 0 ∧ (byteStep s i).count = 0 := by
  simp [byteStep, byteDataStep, byteCountStep, hr]

theorem byte_reset_or_arbitration_controls (s : ByteState) (i : ByteInput)
    (hr : (!i.nReset || i.rst || s.bit.al) = true) :
    ByteControlEq (byteStep s i) 0 0 false false false false false := by
  simp [byteStep, byteControlStep, ByteControlEq, hr]

/-- Clock execution of the complete byte/bit composition, for any finite input
prefix. The root contract uses the same step in the Wishbone composition. -/
def byteRun (s : ByteState) : List ByteInput → ByteState
  | [] => s
  | i :: is => byteRun (byteStep s i) is

theorem byteRun_append (s : ByteState) (xs ys : List ByteInput) :
    byteRun s (xs ++ ys) = byteRun (byteRun s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (byteStep s i)

end Casper.Blocks.I2cInterface
