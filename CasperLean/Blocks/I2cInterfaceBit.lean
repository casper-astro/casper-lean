import Std

/-!
Cycle model of the pinned OpenCores I2C bit controller.  All right-hand sides
read the old state.  `nReset` is sampled at a clock boundary; asynchronous
event timing, four-valued simulation and electrical pad resolution are not
asserted by this two-valued interpreter.  In particular, the two unreset
registers retain their source behavior rather than receiving invented resets.
-/

namespace Casper.Blocks.I2cInterface

structure BitInput where
  rst : Bool
  nReset : Bool
  ena : Bool
  prescale : BitVec 16
  cmd : BitVec 4
  din : Bool
  scl : Bool
  sda : Bool

structure BitState where
  captureScl : BitVec 2
  captureSda : BitVec 2
  filterScl : BitVec 3
  filterSda : BitVec 3
  sampledScl : Bool
  sampledSda : Bool
  delayedScl : Bool
  delayedSda : Bool
  delayedSclOen : Bool
  sdaChk : Bool
  clkEn : Bool
  slaveWait : Bool
  count : BitVec 16
  filterCount : BitVec 14
  phase : BitVec 18
  startSeen : Bool
  stopSeen : Bool
  cmdStop : Bool
  cmdAck : Bool
  busy : Bool
  al : Bool
  dout : Bool
  sclOen : Bool
  sdaOen : Bool

/-- State established by an asynchronous reset, retaining both unreset seeds. -/
def bitInitial (doutSeed delayedSclSeed : Bool) : BitState where
  captureScl := 0
  captureSda := 0
  filterScl := 7
  filterSda := 7
  sampledScl := true
  sampledSda := true
  delayedScl := true
  delayedSda := true
  delayedSclOen := delayedSclSeed
  sdaChk := false
  clkEn := true
  slaveWait := false
  count := 0
  filterCount := 0
  phase := 0
  startSeen := false
  stopSeen := false
  cmdStop := false
  cmdAck := false
  busy := false
  al := false
  dout := doutSeed
  sclOen := true
  sdaOen := true

/-- Assignments belonging to the source's phase-machine always block. -/
structure BitPhaseUpdate where
  phase : BitVec 18
  cmdAck : Bool
  sclOen : Bool
  sdaOen : Bool
  sdaChk : Bool

def bitLaunch (cmd : BitVec 4) : BitVec 18 :=
  if cmd.toNat = 1 then 1
  else if cmd.toNat = 2 then 32
  else if cmd.toNat = 4 then 8192
  else if cmd.toNat = 8 then 512
  else 0

/-- Executable raw-state dispatch; illegal encodings hold, as in the RTL. -/
def bitAdvance (s : BitState) (i : BitInput) : BitPhaseUpdate :=
  if s.phase.toNat = 0 then
    ⟨bitLaunch i.cmd, false, s.sclOen, s.sdaOen, false⟩
  else if s.phase.toNat = 1 then ⟨2, false, s.sclOen, true, false⟩
  else if s.phase.toNat = 2 then ⟨4, false, true, true, false⟩
  else if s.phase.toNat = 4 then ⟨8, false, true, false, false⟩
  else if s.phase.toNat = 8 then ⟨16, false, true, false, false⟩
  else if s.phase.toNat = 16 then ⟨0, true, false, false, false⟩
  else if s.phase.toNat = 32 then ⟨64, false, false, false, false⟩
  else if s.phase.toNat = 64 then ⟨128, false, true, false, false⟩
  else if s.phase.toNat = 128 then ⟨256, false, true, false, false⟩
  else if s.phase.toNat = 256 then ⟨0, true, true, true, false⟩
  else if s.phase.toNat = 512 then ⟨1024, false, false, true, false⟩
  else if s.phase.toNat = 1024 then ⟨2048, false, true, true, false⟩
  else if s.phase.toNat = 2048 then ⟨4096, false, true, true, false⟩
  else if s.phase.toNat = 4096 then ⟨0, true, false, true, false⟩
  else if s.phase.toNat = 8192 then ⟨16384, false, false, i.din, false⟩
  else if s.phase.toNat = 16384 then ⟨32768, false, true, i.din, false⟩
  else if s.phase.toNat = 32768 then ⟨65536, false, true, i.din, true⟩
  else if s.phase.toNat = 65536 then ⟨0, true, false, i.din, false⟩
  else ⟨s.phase, false, s.sclOen, s.sdaOen, s.sdaChk⟩

def bitPhaseStep (s : BitState) (i : BitInput) : BitPhaseUpdate :=
  if !i.nReset || i.rst || s.al then ⟨0, false, true, true, false⟩
  else if s.clkEn then bitAdvance s i
  else ⟨s.phase, false, s.sclOen, s.sdaOen, s.sdaChk⟩

/-- One system-clock edge of the represented bit engine. -/
def bitStep (s : BitState) (i : BitInput) : BitState :=
  let fsm := bitPhaseStep s i
  { captureScl := if !i.nReset || i.rst then 0
      else BitVec.ofNat 2 (2 * s.captureScl.toNat + if i.scl then 1 else 0)
    captureSda := if !i.nReset || i.rst then 0
      else BitVec.ofNat 2 (2 * s.captureSda.toNat + if i.sda then 1 else 0)
    filterScl := if !i.nReset || i.rst then 7
      else if s.filterCount = 0 then
        BitVec.ofNat 3 (2 * s.filterScl.toNat + if s.captureScl.getLsbD 1 then 1 else 0)
      else s.filterScl
    filterSda := if !i.nReset || i.rst then 7
      else if s.filterCount = 0 then
        BitVec.ofNat 3 (2 * s.filterSda.toNat + if s.captureSda.getLsbD 1 then 1 else 0)
      else s.filterSda
    sampledScl := if !i.nReset || i.rst then true else
      (s.filterScl.getLsbD 2 && s.filterScl.getLsbD 1) ||
      (s.filterScl.getLsbD 1 && s.filterScl.getLsbD 0) ||
      (s.filterScl.getLsbD 2 && s.filterScl.getLsbD 0)
    sampledSda := if !i.nReset || i.rst then true else
      (s.filterSda.getLsbD 2 && s.filterSda.getLsbD 1) ||
      (s.filterSda.getLsbD 1 && s.filterSda.getLsbD 0) ||
      (s.filterSda.getLsbD 2 && s.filterSda.getLsbD 0)
    delayedScl := if !i.nReset || i.rst then true else s.sampledScl
    delayedSda := if !i.nReset || i.rst then true else s.sampledSda
    delayedSclOen := s.sclOen
    sdaChk := fsm.sdaChk
    clkEn := if !i.nReset then true
      else if i.rst || s.count == 0 || !i.ena ||
        (s.delayedScl && !s.sampledScl && s.sclOen) then true
      else false
    slaveWait := if !i.nReset then false else
      (s.sclOen && !s.delayedSclOen && !s.sampledScl) ||
      (s.slaveWait && !s.sampledScl)
    count := if !i.nReset then 0
      else if i.rst || s.count == 0 || !i.ena ||
        (s.delayedScl && !s.sampledScl && s.sclOen) then i.prescale
      else if s.slaveWait then s.count else s.count - 1
    filterCount := if !i.nReset || i.rst || !i.ena then 0
      else if s.filterCount = 0 then BitVec.ofNat 14 (i.prescale.toNat / 4)
      else s.filterCount - 1
    phase := fsm.phase
    startSeen := if !i.nReset || i.rst then false
      else !s.sampledSda && s.delayedSda && s.sampledScl
    stopSeen := if !i.nReset || i.rst then false
      else s.sampledSda && !s.delayedSda && s.sampledScl
    cmdStop := if !i.nReset || i.rst then false
      else if s.clkEn then i.cmd == 2 else s.cmdStop
    cmdAck := fsm.cmdAck
    busy := if !i.nReset || i.rst then false
      else (s.startSeen || s.busy) && !s.stopSeen
    al := if !i.nReset || i.rst then false else
      (s.sdaChk && !s.sampledSda && s.sdaOen) ||
      (s.phase != 0 && s.stopSeen && !s.cmdStop)
    dout := if s.sampledScl && !s.delayedScl then s.sampledSda else s.dout
    sclOen := fsm.sclOen
    sdaOen := fsm.sdaOen }

/-- Independent relation for one raw phase dispatch, stated as port equations. -/
structure BitAdvanceSpec (s : BitState) (i : BitInput) (o : BitPhaseUpdate) : Prop where
  idle : s.phase.toNat = 0 →
    o.phase = (if i.cmd.toNat = 1 then 1 else if i.cmd.toNat = 2 then 32
      else if i.cmd.toNat = 4 then 8192 else if i.cmd.toNat = 8 then 512 else 0) ∧
    o.cmdAck = false ∧ o.sclOen = s.sclOen ∧ o.sdaOen = s.sdaOen ∧ o.sdaChk = false
  startA : s.phase.toNat = 1 →
    o.phase = 2 ∧ o.cmdAck = false ∧ o.sclOen = s.sclOen ∧ o.sdaOen = true ∧ o.sdaChk = false
  startB : s.phase.toNat = 2 →
    o.phase = 4 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = true ∧ o.sdaChk = false
  startC : s.phase.toNat = 4 →
    o.phase = 8 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = false ∧ o.sdaChk = false
  startD : s.phase.toNat = 8 →
    o.phase = 16 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = false ∧ o.sdaChk = false
  startE : s.phase.toNat = 16 →
    o.phase = 0 ∧ o.cmdAck = true ∧ o.sclOen = false ∧ o.sdaOen = false ∧ o.sdaChk = false
  stopA : s.phase.toNat = 32 →
    o.phase = 64 ∧ o.cmdAck = false ∧ o.sclOen = false ∧ o.sdaOen = false ∧ o.sdaChk = false
  stopB : s.phase.toNat = 64 →
    o.phase = 128 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = false ∧ o.sdaChk = false
  stopC : s.phase.toNat = 128 →
    o.phase = 256 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = false ∧ o.sdaChk = false
  stopD : s.phase.toNat = 256 →
    o.phase = 0 ∧ o.cmdAck = true ∧ o.sclOen = true ∧ o.sdaOen = true ∧ o.sdaChk = false
  readA : s.phase.toNat = 512 →
    o.phase = 1024 ∧ o.cmdAck = false ∧ o.sclOen = false ∧ o.sdaOen = true ∧ o.sdaChk = false
  readB : s.phase.toNat = 1024 →
    o.phase = 2048 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = true ∧ o.sdaChk = false
  readC : s.phase.toNat = 2048 →
    o.phase = 4096 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = true ∧ o.sdaChk = false
  readD : s.phase.toNat = 4096 →
    o.phase = 0 ∧ o.cmdAck = true ∧ o.sclOen = false ∧ o.sdaOen = true ∧ o.sdaChk = false
  writeA : s.phase.toNat = 8192 →
    o.phase = 16384 ∧ o.cmdAck = false ∧ o.sclOen = false ∧ o.sdaOen = i.din ∧ o.sdaChk = false
  writeB : s.phase.toNat = 16384 →
    o.phase = 32768 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = i.din ∧ o.sdaChk = false
  writeC : s.phase.toNat = 32768 →
    o.phase = 65536 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = i.din ∧ o.sdaChk = true
  writeD : s.phase.toNat = 65536 →
    o.phase = 0 ∧ o.cmdAck = true ∧ o.sclOen = false ∧ o.sdaOen = i.din ∧ o.sdaChk = false
  illegal : s.phase.toNat ∉
      [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] →
    o.phase = s.phase ∧ o.cmdAck = false ∧ o.sclOen = s.sclOen ∧
    o.sdaOen = s.sdaOen ∧ o.sdaChk = s.sdaChk

theorem bitAdvance_refines (s : BitState) (i : BitInput) :
    BitAdvanceSpec s i (bitAdvance s i) := by
  constructor <;> intro h <;> simp_all [bitAdvance, bitLaunch]

/-- Reset/arbitration priority and enabled-event phase contract. -/
def BitPhaseStepSpec (s : BitState) (i : BitInput) (o : BitPhaseUpdate) : Prop :=
  if !i.nReset || i.rst || s.al then
    o.phase = 0 ∧ o.cmdAck = false ∧ o.sclOen = true ∧ o.sdaOen = true ∧ o.sdaChk = false
  else if s.clkEn then BitAdvanceSpec s i o
  else o.phase = s.phase ∧ o.cmdAck = false ∧ o.sclOen = s.sclOen ∧
    o.sdaOen = s.sdaOen ∧ o.sdaChk = s.sdaChk

theorem bitPhaseStep_refines (s : BitState) (i : BitInput) :
    BitPhaseStepSpec s i (bitPhaseStep s i) := by
  unfold BitPhaseStepSpec bitPhaseStep
  split
  · simp
  · split
    · exact bitAdvance_refines s i
    · simp

/-- Public independent field equations, including every stored RTL register. -/
structure BitStepSpec (s : BitState) (i : BitInput) (o : BitState) : Prop where
  captureScl : o.captureScl = if !i.nReset || i.rst then 0
    else BitVec.ofNat 2 (2 * s.captureScl.toNat + if i.scl then 1 else 0)
  captureSda : o.captureSda = if !i.nReset || i.rst then 0
    else BitVec.ofNat 2 (2 * s.captureSda.toNat + if i.sda then 1 else 0)
  filterScl : o.filterScl = if !i.nReset || i.rst then 7
    else if s.filterCount = 0 then
      BitVec.ofNat 3 (2 * s.filterScl.toNat + if s.captureScl.getLsbD 1 then 1 else 0)
    else s.filterScl
  filterSda : o.filterSda = if !i.nReset || i.rst then 7
    else if s.filterCount = 0 then
      BitVec.ofNat 3 (2 * s.filterSda.toNat + if s.captureSda.getLsbD 1 then 1 else 0)
    else s.filterSda
  sampledScl : o.sampledScl = if !i.nReset || i.rst then true else
    (s.filterScl.getLsbD 2 && s.filterScl.getLsbD 1) ||
    (s.filterScl.getLsbD 1 && s.filterScl.getLsbD 0) ||
    (s.filterScl.getLsbD 2 && s.filterScl.getLsbD 0)
  sampledSda : o.sampledSda = if !i.nReset || i.rst then true else
    (s.filterSda.getLsbD 2 && s.filterSda.getLsbD 1) ||
    (s.filterSda.getLsbD 1 && s.filterSda.getLsbD 0) ||
    (s.filterSda.getLsbD 2 && s.filterSda.getLsbD 0)
  delayedScl : o.delayedScl = if !i.nReset || i.rst then true else s.sampledScl
  delayedSda : o.delayedSda = if !i.nReset || i.rst then true else s.sampledSda
  delayedSclOen : o.delayedSclOen = s.sclOen
  slaveWait : o.slaveWait = if !i.nReset then false else
    (s.sclOen && !s.delayedSclOen && !s.sampledScl) || (s.slaveWait && !s.sampledScl)
  count : o.count = if !i.nReset then 0
    else if i.rst || s.count == 0 || !i.ena ||
      (s.delayedScl && !s.sampledScl && s.sclOen) then i.prescale
    else if s.slaveWait then s.count else s.count - 1
  clkEn : o.clkEn = if !i.nReset then true
    else if i.rst || s.count == 0 || !i.ena ||
      (s.delayedScl && !s.sampledScl && s.sclOen) then true else false
  filterCount : o.filterCount = if !i.nReset || i.rst || !i.ena then 0
    else if s.filterCount = 0 then BitVec.ofNat 14 (i.prescale.toNat / 4)
    else s.filterCount - 1
  startSeen : o.startSeen = if !i.nReset || i.rst then false
    else !s.sampledSda && s.delayedSda && s.sampledScl
  stopSeen : o.stopSeen = if !i.nReset || i.rst then false
    else s.sampledSda && !s.delayedSda && s.sampledScl
  cmdStop : o.cmdStop = if !i.nReset || i.rst then false
    else if s.clkEn then i.cmd == 2 else s.cmdStop
  busy : o.busy = if !i.nReset || i.rst then false
    else (s.startSeen || s.busy) && !s.stopSeen
  al : o.al = if !i.nReset || i.rst then false else
    (s.sdaChk && !s.sampledSda && s.sdaOen) || (s.phase != 0 && s.stopSeen && !s.cmdStop)
  dout : o.dout = if s.sampledScl && !s.delayedScl then s.sampledSda else s.dout
  phases : BitPhaseStepSpec s i ⟨o.phase, o.cmdAck, o.sclOen, o.sdaOen, o.sdaChk⟩

theorem bitStep_refines (s : BitState) (i : BitInput) :
    BitStepSpec s i (bitStep s i) := by
  constructor <;> try rfl
  exact bitPhaseStep_refines s i

theorem bitPhaseUpdate_ext (a b : BitPhaseUpdate)
    (fields : a.phase = b.phase ∧ a.cmdAck = b.cmdAck ∧ a.sclOen = b.sclOen ∧
      a.sdaOen = b.sdaOen ∧ a.sdaChk = b.sdaChk) : a = b := by
  cases a
  cases b
  rcases fields with ⟨h1, h2, h3, h4, h5⟩
  simp_all

/-- The independently stated phase cases determine all phase outputs. -/
theorem bitAdvanceSpec_determines (s : BitState) (i : BitInput) (o : BitPhaseUpdate)
    (contract : BitAdvanceSpec s i o) : o = bitAdvance s i := by
  apply bitPhaseUpdate_ext
  by_cases h0 : s.phase.toNat = 0
  · simpa [bitAdvance, bitLaunch, *] using contract.idle h0
  by_cases h1 : s.phase.toNat = 1
  · simpa [bitAdvance, *] using contract.startA h1
  by_cases h2 : s.phase.toNat = 2
  · simpa [bitAdvance, *] using contract.startB h2
  by_cases h4 : s.phase.toNat = 4
  · simpa [bitAdvance, *] using contract.startC h4
  by_cases h8 : s.phase.toNat = 8
  · simpa [bitAdvance, *] using contract.startD h8
  by_cases h16 : s.phase.toNat = 16
  · simpa [bitAdvance, *] using contract.startE h16
  by_cases h32 : s.phase.toNat = 32
  · simpa [bitAdvance, *] using contract.stopA h32
  by_cases h64 : s.phase.toNat = 64
  · simpa [bitAdvance, *] using contract.stopB h64
  by_cases h128 : s.phase.toNat = 128
  · simpa [bitAdvance, *] using contract.stopC h128
  by_cases h256 : s.phase.toNat = 256
  · simpa [bitAdvance, *] using contract.stopD h256
  by_cases h512 : s.phase.toNat = 512
  · simpa [bitAdvance, *] using contract.readA h512
  by_cases h1024 : s.phase.toNat = 1024
  · simpa [bitAdvance, *] using contract.readB h1024
  by_cases h2048 : s.phase.toNat = 2048
  · simpa [bitAdvance, *] using contract.readC h2048
  by_cases h4096 : s.phase.toNat = 4096
  · simpa [bitAdvance, *] using contract.readD h4096
  by_cases h8192 : s.phase.toNat = 8192
  · simpa [bitAdvance, *] using contract.writeA h8192
  by_cases h16384 : s.phase.toNat = 16384
  · simpa [bitAdvance, *] using contract.writeB h16384
  by_cases h32768 : s.phase.toNat = 32768
  · simpa [bitAdvance, *] using contract.writeC h32768
  by_cases h65536 : s.phase.toNat = 65536
  · simpa [bitAdvance, *] using contract.writeD h65536
  have illegal : s.phase.toNat ∉
      [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] := by
    simp_all
  simpa [bitAdvance, *] using contract.illegal illegal

theorem bitPhaseStepSpec_determines (s : BitState) (i : BitInput) (o : BitPhaseUpdate)
    (contract : BitPhaseStepSpec s i o) : o = bitPhaseStep s i := by
  by_cases reset : (!i.nReset || i.rst || s.al) = true
  · apply bitPhaseUpdate_ext
    simpa [BitPhaseStepSpec, bitPhaseStep, reset] using contract
  by_cases enabled : s.clkEn = true
  · have active : BitAdvanceSpec s i o := by
      simpa [BitPhaseStepSpec, reset, enabled] using contract
    simpa [bitPhaseStep, reset, enabled] using bitAdvanceSpec_determines s i o active
  · apply bitPhaseUpdate_ext
    simpa [BitPhaseStepSpec, bitPhaseStep, reset, enabled] using contract

theorem bitState_ext (a b : BitState)
    (fields : a.captureScl = b.captureScl ∧ a.captureSda = b.captureSda ∧
      a.filterScl = b.filterScl ∧ a.filterSda = b.filterSda ∧
      a.sampledScl = b.sampledScl ∧ a.sampledSda = b.sampledSda ∧
      a.delayedScl = b.delayedScl ∧ a.delayedSda = b.delayedSda ∧
      a.delayedSclOen = b.delayedSclOen ∧ a.sdaChk = b.sdaChk ∧
      a.clkEn = b.clkEn ∧ a.slaveWait = b.slaveWait ∧ a.count = b.count ∧
      a.filterCount = b.filterCount ∧ a.phase = b.phase ∧
      a.startSeen = b.startSeen ∧ a.stopSeen = b.stopSeen ∧ a.cmdStop = b.cmdStop ∧
      a.cmdAck = b.cmdAck ∧ a.busy = b.busy ∧ a.al = b.al ∧ a.dout = b.dout ∧
      a.sclOen = b.sclOen ∧ a.sdaOen = b.sdaOen) : a = b := by
  cases a
  cases b
  rcases fields with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩
  simp_all

/-- The public bit contract characterizes a unique next state on every raw state. -/
theorem bitStep_spec_iff (s : BitState) (i : BitInput) (n : BitState) :
    BitStepSpec s i n ↔ n = bitStep s i := by
  constructor
  · intro contract
    have phases := bitPhaseStepSpec_determines s i
      ⟨n.phase, n.cmdAck, n.sclOen, n.sdaOen, n.sdaChk⟩ contract.phases
    apply bitState_ext
    exact ⟨contract.captureScl, contract.captureSda, contract.filterScl, contract.filterSda,
      contract.sampledScl, contract.sampledSda, contract.delayedScl, contract.delayedSda,
      contract.delayedSclOen, congrArg BitPhaseUpdate.sdaChk phases,
      contract.clkEn, contract.slaveWait, contract.count, contract.filterCount,
      congrArg BitPhaseUpdate.phase phases, contract.startSeen, contract.stopSeen,
      contract.cmdStop, congrArg BitPhaseUpdate.cmdAck phases, contract.busy,
      contract.al, contract.dout, congrArg BitPhaseUpdate.sclOen phases,
      congrArg BitPhaseUpdate.sdaOen phases⟩
  · intro same
    subst n
    exact bitStep_refines s i

/-- Number of enabled phase transitions remaining after a command dispatch. -/
def bitPhaseWork (phase : BitVec 18) : Nat :=
  if phase.toNat = 1 then 5
  else if phase.toNat = 2 then 4
  else if phase.toNat = 4 then 3
  else if phase.toNat = 8 then 2
  else if phase.toNat = 16 then 1
  else if phase.toNat = 32 then 4
  else if phase.toNat = 64 then 3
  else if phase.toNat = 128 then 2
  else if phase.toNat = 256 then 1
  else if phase.toNat = 512 then 4
  else if phase.toNat = 1024 then 3
  else if phase.toNat = 2048 then 2
  else if phase.toNat = 4096 then 1
  else if phase.toNat = 8192 then 4
  else if phase.toNat = 16384 then 3
  else if phase.toNat = 32768 then 2
  else if phase.toNat = 65536 then 1
  else 0

/-- A currently available phase service event, not an assumed output contract. -/
def BitService (s : BitState) (i : BitInput) : Prop :=
  i.nReset = true ∧ i.rst = false ∧ s.al = false ∧ s.clkEn = true

/-- Every reachable in-flight phase moves one position toward completion. -/
theorem bitStep_progress (s : BitState) (i : BitInput) (service : BitService s i)
    (active : s.phase.toNat ∈
      [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]) :
    bitPhaseWork (bitStep s i).phase + 1 = bitPhaseWork s.phase := by
  rcases service with ⟨hn, hr, ha, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at active
  rcases active with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [bitStep, bitPhaseStep, bitAdvance, bitPhaseWork, hn, hr, ha, hc, h]

theorem bitStep_completes (s : BitState) (i : BitInput) (service : BitService s i)
    (lastPhase : s.phase.toNat ∈ [16, 256, 4096, 65536]) :
    (bitStep s i).phase = 0 ∧ (bitStep s i).cmdAck = true := by
  rcases service with ⟨hn, hr, ha, hc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at lastPhase
  rcases lastPhase with h | h | h | h <;>
    simp [bitStep, bitPhaseStep, bitAdvance, hn, hr, ha, hc, h]

theorem bitStep_reset_phase (s : BitState) (i : BitInput)
    (reset : i.nReset = false ∨ i.rst = true ∨ s.al = true) :
    (bitStep s i).phase = 0 ∧ (bitStep s i).cmdAck = false ∧
    (bitStep s i).sclOen = true ∧ (bitStep s i).sdaOen = true := by
  rcases reset with h | h | h <;> simp [bitStep, bitPhaseStep, h]

/-- The acknowledge pulse is cleared even between phase service events. -/
theorem bitStep_no_service_ack (s : BitState) (i : BitInput) (idleClock : s.clkEn = false) :
    (bitStep s i).cmdAck = false := by
  simp [bitStep, bitPhaseStep, idleClock]
  split <;> rfl

/-- Preserve the source fact that the sampled-data register has no reset. -/
theorem bitStep_dout_hold (s : BitState) (i : BitInput)
    (noRise : (s.sampledScl && !s.delayedScl) = false) :
    (bitStep s i).dout = s.dout := by
  simp [bitStep, noRise]

/-- Deasserting core enable requests ticks; it is not a phase-freeze control. -/
theorem bitStep_disabled_clock (s : BitState) (i : BitInput)
    (liveReset : i.nReset = true) (disabled : i.ena = false) :
    (bitStep s i).clkEn = true ∧ (bitStep s i).count = i.prescale := by
  simp [bitStep, liveReset, disabled]

def bitSclDrive (_s : BitState) : Bool := false

def bitSdaDrive (_s : BitState) : Bool := false

theorem bit_open_drain (s : BitState) : bitSclDrive s = false ∧ bitSdaDrive s = false := by
  exact ⟨rfl, rfl⟩

theorem bitInitial_seeds (doutSeed delayedSclSeed : Bool) :
    (bitInitial doutSeed delayedSclSeed).dout = doutSeed ∧
    (bitInitial doutSeed delayedSclSeed).delayedSclOen = delayedSclSeed := by
  exact ⟨rfl, rfl⟩

/-- Explicit settled bus state, distinct from the transient reset filter contents. -/
def bitReadReady (prescale : BitVec 16) : BitState :=
  { bitInitial true true with captureScl := 3, captureSda := 3, count := prescale }

/-- Source-supported fast service mode with a released external SDA line.
The observed SCL level resolves the controller's old open-drain drive against
an external participant which releases SCL.  This is not an I2C speed claim. -/
def bitReadInput (prescale : BitVec 16) (s : BitState) : BitInput where
  rst := false
  nReset := true
  ena := false
  prescale := prescale
  cmd := 8
  din := true
  scl := s.sclOen
  sda := true

structure BitReadInvariant (s : BitState) : Prop where
  captureSda : s.captureSda = 3
  filterSda : s.filterSda = 7
  sampledSda : s.sampledSda = true
  delayedSda : s.delayedSda = true
  stopSeen : s.stopSeen = false
  al : s.al = false
  clkEn : s.clkEn = true

theorem bitReadReady_invariant (prescale : BitVec 16) :
    BitReadInvariant (bitReadReady prescale) := by
  constructor <;> rfl

/-- The specified input environment itself maintains the service conditions. -/
theorem bitReadInvariant_step (prescale : BitVec 16) (s : BitState)
    (inv : BitReadInvariant s) :
    BitReadInvariant (bitStep s (bitReadInput prescale s)) := by
  constructor <;>
    simp [bitStep, bitReadInput, inv.captureSda, inv.filterSda,
      inv.sampledSda, inv.delayedSda, inv.stopSeen]

def bitReadPrefix (prescale : BitVec 16) : Nat → BitState
  | 0 => bitReadReady prescale
  | n + 1 => bitStep (bitReadPrefix prescale n) (bitReadInput prescale (bitReadPrefix prescale n))

theorem bitReadPrefix_invariant (prescale : BitVec 16) (n : Nat) :
    BitReadInvariant (bitReadPrefix prescale n) := by
  induction n with
  | zero => exact bitReadReady_invariant prescale
  | succ n ih => exact bitReadInvariant_step prescale (bitReadPrefix prescale n) ih

/-- No internal service condition is assumed by this concrete environment theorem. -/
theorem bitReadPrefix_service (prescale : BitVec 16) (n : Nat) :
    BitService (bitReadPrefix prescale n) (bitReadInput prescale (bitReadPrefix prescale n)) := by
  exact ⟨rfl, rfl, (bitReadPrefix_invariant prescale n).al,
    (bitReadPrefix_invariant prescale n).clkEn⟩

/-- Exact READ-stage ordering for every prescale, with no skipped or repeated phase. -/
theorem bitReadPrefix_order (prescale : BitVec 16) :
    (bitReadPrefix prescale 0).phase = 0 ∧
    (bitReadPrefix prescale 1).phase = 512 ∧
    (bitReadPrefix prescale 2).phase = 1024 ∧
    (bitReadPrefix prescale 3).phase = 2048 ∧
    (bitReadPrefix prescale 4).phase = 4096 ∧
    (bitReadPrefix prescale 5).phase = 0 ∧
    (bitReadPrefix prescale 5).cmdAck = true := by
  have h0 : (bitReadPrefix prescale 0).phase = 0 := rfl
  have h1 : (bitReadPrefix prescale 1).phase = 512 := by
    change (bitStep (bitReadPrefix prescale 0)
      (bitReadInput prescale (bitReadPrefix prescale 0))).phase = 512
    simp [bitStep, bitPhaseStep, bitAdvance, bitLaunch, bitReadInput, h0,
      (bitReadPrefix_invariant prescale 0).al, (bitReadPrefix_invariant prescale 0).clkEn]
  have h2 : (bitReadPrefix prescale 2).phase = 1024 := by
    change (bitStep (bitReadPrefix prescale 1)
      (bitReadInput prescale (bitReadPrefix prescale 1))).phase = 1024
    simp [bitStep, bitPhaseStep, bitAdvance, bitReadInput, h1,
      (bitReadPrefix_invariant prescale 1).al, (bitReadPrefix_invariant prescale 1).clkEn]
  have h3 : (bitReadPrefix prescale 3).phase = 2048 := by
    change (bitStep (bitReadPrefix prescale 2)
      (bitReadInput prescale (bitReadPrefix prescale 2))).phase = 2048
    simp [bitStep, bitPhaseStep, bitAdvance, bitReadInput, h2,
      (bitReadPrefix_invariant prescale 2).al, (bitReadPrefix_invariant prescale 2).clkEn]
  have h4 : (bitReadPrefix prescale 4).phase = 4096 := by
    change (bitStep (bitReadPrefix prescale 3)
      (bitReadInput prescale (bitReadPrefix prescale 3))).phase = 4096
    simp [bitStep, bitPhaseStep, bitAdvance, bitReadInput, h3,
      (bitReadPrefix_invariant prescale 3).al, (bitReadPrefix_invariant prescale 3).clkEn]
  have terminal := bitStep_completes (bitReadPrefix prescale 4)
    (bitReadInput prescale (bitReadPrefix prescale 4)) (bitReadPrefix_service prescale 4)
    (by simp [h4])
  exact ⟨h0, h1, h2, h3, h4, terminal.1, terminal.2⟩

theorem bitRead_productive (prescale : BitVec 16) :
    ∃ n, (bitReadPrefix prescale n).cmdAck = true := by
  exact ⟨5, (bitReadPrefix_order prescale).2.2.2.2.2.2⟩

end Casper.Blocks.I2cInterface
