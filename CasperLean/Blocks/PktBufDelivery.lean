import CasperLean.Core.Ports
import CasperLean.Blocks.PktBufContract
import CasperLean.Blocks.PktBufWitnesses

/-!
Positive, parameterized packet delivery for the unmodified source-cycle model of
SID 87. Every theorem is about `step`, `stateAt` and `outputAt` exactly as defined in
`PktBufModel`; no gate is repaired and no output-side correctness is assumed.

The operating conditions are input-side only:
* ACK is held high and discard is held low;
* one packet is in flight: the producer presents a packet on consecutive clocks and
  then idles (valid low, ACK high) for `len + 2` clocks while it drains;
* any number (including zero) of further idle clocks (valid low, ACK high) may precede
  the first packet and separate consecutive packets;
* the packet has between 1 and `dataCapacity - 1` words;
* payload bit 64 carries EOF (automatic for the 64-bit inherited payload, an explicit
  producer obligation for wider payloads, because the source slices EOF at bit 64).

These conditions exclude, rather than hide, the source defects witnessed in
`PktBufWitnesses`: discard misassociation, uncommitted-full exposure, back-to-back
one-word header lag, header-FIFO overflow, the raw-EOF header fetch during an ACK
stall and the bit-64 EOF alias of wider payloads are all outside a drained packet
with discard low, ACK high and EOF framing.
-/

namespace Casper.PktBuf.Delivery

/-- A packet presented by the producer: words `0 … len-1`, one destination IP. -/
structure Packet where
  words : Nat → Nat
  len : Nat
  ip : Nat

/-- Input clock `k` of a packet frame. After the packet the producer idles with ACK high. -/
def frameInput (pk : Packet) (k : Nat) : Input :=
  if k < pk.len then
    { payload := pk.words k, valid := true, ip := pk.ip, eof := (k + 1 == pk.len), ack := true }
  else Witnesses.serviceIdle

/-- Payload bit 64 equals the EOF flag of each word. This is automatic for the 64-bit
inherited payload and a producer obligation for wider inherited payloads. -/
def EofFramed (c : Config) (pk : Packet) : Prop :=
  c.payloadWidth = 64 ∨
    ∀ j, j < pk.len → (pk.words j / pow2 64 % 2 == 1) = (j + 1 == pk.len)

/-- Input-side packet admissibility: nonempty, strictly below data capacity, EOF framed. -/
structure ValidPacket (c : Config) (pk : Packet) : Prop where
  nonempty : 1 ≤ pk.len
  fits : pk.len < dataCapacity c
  framed : EofFramed c pk

/-- A pointer advanced `k` times from `x` in a `2*m` wrap domain. -/
def ptr (m x k : Nat) : Nat := (x + k) % (2 * m)

/-- An idle, drained buffer with data pointers at `wd` and header pointers at `wh`.
Memory contents and the output registers are unconstrained. -/
structure Quiescent (c : Config) (s : State) (wd wh : Nat) : Prop where
  dataBound : wd < 2 * dataCapacity c
  headerBound : wh < 2 * headerCapacity c
  dataWrite : s.dataWrite = ⟨wd, wd, false⟩
  dataRead : s.dataRead = wd
  headerWrite : s.headerWrite = ⟨wh, wh, false⟩
  headerRead : s.headerRead = wh
  emptyDelay : s.emptyDelay = true
  bubbleDelay : s.bubbleDelay = false
  previousAck : s.previousAck = true
  rewindRemember : s.rewindRemember = false
  rewindBlock : s.rewindBlock = false

/-- The RAM cell written by packet word `j` at input clock `t0 + j`. -/
def wordCell (c : Config) (t0 : Nat) (pk : Packet) (j : Nat) : Cell :=
  ⟨packedInput c (frameInput pk j), some (t0 + j)⟩

/-- The header RAM cell written at the EOF input clock `t0 + (len - 1)`. -/
def headerCell (c : Config) (t0 : Nat) (pk : Packet) : Cell :=
  ⟨pk.ip % pow2 c.headerWidth, some (t0 + (pk.len - 1))⟩

/-- The observation required for packet word `j`, independent of `step`. -/
structure DeliveredWord (c : Config) (pk : Packet) (t0 j : Nat) (o : Output) : Prop where
  data : o.data = pk.words j % pow2 64
  valid : o.valid = true
  ip : o.ip = pk.ip % pow2 c.headerWidth
  eof : o.eof = (j + 1 == pk.len)
  dataOrigin : o.dataOrigin = some (t0 + j)
  headerOrigin : o.headerOrigin = some (t0 + (pk.len - 1))

/-- Positive packet specification for a packet whose first word is presented at `t0`:
every word is accepted, nothing is valid before the deadline window, and word `j`
is delivered exactly at clock `t0 + len + 2 + j` with its own input origin and the
packet's EOF-sampled IP. -/
structure PacketDelivered (c : Config) (startup : Startup) (input : Nat → Input)
    (t0 : Nat) (pk : Packet) : Prop where
  accepted : ∀ k, k < pk.len → (outputAt c startup input (t0 + k)).ackIn = true
  quietBefore : ∀ k, k < pk.len + 2 → (outputAt c startup input (t0 + k)).valid = false
  delivered : ∀ j, j < pk.len →
    DeliveredWord c pk t0 j (outputAt c startup input (t0 + pk.len + 2 + j))

/-! ### Arithmetic on wrap pointers -/

theorem dataCapacity_pos (c : Config) : 0 < dataCapacity c :=
  Nat.two_pow_pos c.dataDepthBits

theorem headerCapacity_two (c : Config) (h : 0 < c.headerDepthBits) :
    2 ≤ headerCapacity c := by
  have h2 : 2 ^ 1 ≤ 2 ^ c.headerDepthBits := Nat.pow_le_pow_right (by decide) (by omega)
  exact h2

theorem dataCapacity_two (c : Config) (h : 0 < c.dataDepthBits) :
    2 ≤ dataCapacity c := by
  have h2 : 2 ^ 1 ≤ 2 ^ c.dataDepthBits := Nat.pow_le_pow_right (by decide) (by omega)
  exact h2

theorem mod_add_cases (m x j : Nat) (hm : 0 < m) (hj : j < m) :
    ((x + j) % m = x % m + j ∧ x % m + j < m) ∨
    ((x + j) % m + m = x % m + j ∧ m ≤ x % m + j) := by
  have hb : x % m < m := Nat.mod_lt x hm
  have e : (x + j) % m = (x % m + j) % m := by
    rw [Nat.add_mod x j m, Nat.mod_eq_of_lt hj]
  by_cases h : x % m + j < m
  · left
    rw [e, Nat.mod_eq_of_lt h]
    exact ⟨rfl, h⟩
  · right
    have h1 : m ≤ x % m + j := by omega
    have h2 : x % m + j - m < m := by omega
    rw [e, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
    exact ⟨by omega, h1⟩

theorem mod_add_inj (n x j k : Nat) (hn : 0 < n) (hj : j < n) (hk : k < n)
    (h : (x + j) % n = (x + k) % n) : j = k := by
  rcases mod_add_cases n x j hn hj with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases mod_add_cases n x k hn hk with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

theorem ptr_succ (m x k : Nat) : wrap m (ptr m x k + 1) = ptr m x (k + 1) := by
  unfold wrap ptr
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem ptr_one (m x : Nat) : wrap m (ptr m x 0 + 1) = ptr m x 1 :=
  ptr_succ m x 0

theorem ptr_zero (m x : Nat) (h : x < 2 * m) : ptr m x 0 = x := by
  unfold ptr
  rw [Nat.add_zero, Nat.mod_eq_of_lt h]

theorem ptr_lt (m x k : Nat) (hm : 0 < m) : ptr m x k < 2 * m :=
  Nat.mod_lt _ (by omega)

theorem ptr_low (m x k : Nat) : ptr m x k % m = (x + k) % m := by
  unfold ptr
  exact Nat.mod_mod_of_dvd (x + k) ⟨2, Nat.mul_comm 2 m⟩

theorem ptr_beq_false (m x a b : Nat) (hm : 0 < m) (ha : a < 2 * m) (hb : b < 2 * m)
    (hab : a ≠ b) : (ptr m x a == ptr m x b) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  exact hab (mod_add_inj (2 * m) x a b (by omega) ha hb h)

theorem fullNode_self (m a : Nat) : fullNode m a a = false := by
  unfold fullNode
  cases (a / m % 2 == 1) <;> exact Bool.and_false _

theorem fullNode_ptr_false (m x j k : Nat) (hm : 0 < m) (hjk : j ≤ k) (hk : k < m) :
    fullNode m (ptr m x k) (ptr m x j) = false := by
  by_cases h : j = k
  · subst h
    exact fullNode_self m _
  · have hne : (ptr m x k % m == ptr m x j % m) = false := by
      rw [ptr_low, ptr_low]
      apply beq_eq_false_iff_ne.mpr
      intro he
      exact h (mod_add_inj m x j k hm (by omega) hk he.symm)
    unfold fullNode
    simp only [hne, Bool.false_and]

/-! ### Packing arithmetic -/

theorem pow2_64 : pow2 64 = 18446744073709551616 := rfl

theorem pow2_65 : pow2 65 = 36893488147419103232 := rfl

theorem packed_cases (c : Config) (i : Input) :
    packedInput c i = i.payload % pow2 c.payloadWidth ∨
    packedInput c i = pow2 c.payloadWidth + i.payload % pow2 c.payloadWidth := by
  unfold packedInput
  cases h : (i.valid && i.eof)
  · exact Or.inl (Nat.zero_add _)
  · exact Or.inr rfl

theorem packed_eof_true (c : Config) (i : Input) (hv : i.valid = true) (he : i.eof = true) :
    packedInput c i = pow2 c.payloadWidth + i.payload % pow2 c.payloadWidth := by
  simp [packedInput, hv, he]

theorem packed_eof_false (c : Config) (i : Input) (he : i.eof = false) :
    packedInput c i = i.payload % pow2 c.payloadWidth := by
  simp [packedInput, he]

/-- The fixed 64-bit data slice returns the low payload bits for every legal width. -/
theorem packed_low (c : Config) (i : Input) (hw : 64 ≤ c.payloadWidth) :
    packedInput c i % pow2 64 = i.payload % pow2 64 := by
  have hdvd : pow2 64 ∣ pow2 c.payloadWidth := Nat.pow_dvd_pow 2 hw
  have hr : i.payload % pow2 c.payloadWidth % pow2 64 = i.payload % pow2 64 :=
    Nat.mod_mod_of_dvd _ hdvd
  obtain ⟨z, hz⟩ := hdvd
  rcases packed_cases c i with h | h
  · rw [h]
    exact hr
  · rw [h]
    rw [hz] at hr ⊢
    rw [pow2_64] at hr ⊢
    omega

/-- The bit-64 EOF slice returns the input EOF under EOF framing. -/
theorem packed_eof (c : Config) (i : Input) (hv : i.valid = true) (hw : 64 ≤ c.payloadWidth)
    (hf : c.payloadWidth = 64 ∨ (i.payload / pow2 64 % 2 == 1) = i.eof) :
    eofBit (packedInput c i) = i.eof := by
  unfold eofBit
  by_cases h64 : c.payloadWidth = 64
  · cases he : i.eof
    · rw [packed_eof_false c i he, h64, pow2_64]
      apply beq_eq_false_iff_ne.mpr
      omega
    · rw [packed_eof_true c i hv he, h64, pow2_64]
      apply beq_iff_eq.mpr
      omega
  · have h65 : 65 ≤ c.payloadWidth := by omega
    have hbit := hf.resolve_left h64
    have hdvd : pow2 65 ∣ pow2 c.payloadWidth := Nat.pow_dvd_pow 2 h65
    have hr : i.payload % pow2 c.payloadWidth % pow2 65 = i.payload % pow2 65 :=
      Nat.mod_mod_of_dvd _ hdvd
    obtain ⟨z, hz⟩ := hdvd
    have key : packedInput c i / pow2 64 % 2 = i.payload / pow2 64 % 2 := by
      rcases packed_cases c i with h | h
      · rw [h, pow2_64]
        rw [pow2_65] at hr
        omega
      · rw [h, hz, pow2_64, pow2_65]
        rw [hz, pow2_65] at hr
        omega
    rw [key]
    exact hbit

/-! ### Frame inputs -/

theorem frame_lt (pk : Packet) (k : Nat) (h : k < pk.len) :
    frameInput pk k =
      { payload := pk.words k, valid := true, ip := pk.ip, eof := (k + 1 == pk.len), ack := true } := by
  unfold frameInput
  exact if_pos h

theorem frame_ge (pk : Packet) (k : Nat) (h : pk.len ≤ k) :
    frameInput pk k = Witnesses.serviceIdle := by
  unfold frameInput
  exact if_neg (by omega)

theorem frame_idle (pk : Packet) (k : Nat) (h : pk.len ≤ k) :
    (frameInput pk k).valid = false ∧ (frameInput pk k).ack = true := by
  simp [frame_ge pk k h, Witnesses.serviceIdle]

theorem word_low (c : Config) (t0 : Nat) (pk : Packet) (j : Nat) (hj : j < pk.len)
    (hpw : 64 ≤ c.payloadWidth) :
    (wordCell c t0 pk j).word % pow2 64 = pk.words j % pow2 64 := by
  show packedInput c (frameInput pk j) % pow2 64 = pk.words j % pow2 64
  rw [packed_low c _ hpw]
  simp [frame_lt pk j hj]

theorem word_eof (c : Config) (t0 : Nat) (pk : Packet) (j : Nat) (hj : j < pk.len)
    (hpw : 64 ≤ c.payloadWidth) (hframe : EofFramed c pk) :
    eofBit (wordCell c t0 pk j).word = (j + 1 == pk.len) := by
  show eofBit (packedInput c (frameInput pk j)) = (j + 1 == pk.len)
  have hv : (frameInput pk j).valid = true := by simp [frame_lt pk j hj]
  have he : (frameInput pk j).eof = (j + 1 == pk.len) := by simp [frame_lt pk j hj]
  have hf : c.payloadWidth = 64 ∨
      ((frameInput pk j).payload / pow2 64 % 2 == 1) = (frameInput pk j).eof := by
    rcases hframe with h | h
    · exact Or.inl h
    · right
      rw [frame_lt pk j hj]
      exact h j hj
  rw [packed_eof c _ hv hpw hf]
  exact he

/-! ### Exact one-edge facts for the unmodified `step` -/

theorem stateAt_succ (c : Config) (startup : Startup) (input : Nat → Input) (n : Nat) :
    stateAt c startup input (n + 1) = step c n (stateAt c startup input n) (input n) := rfl

theorem step_dataWrite_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).dataWrite =
      rollbackStep (dataCapacity c) s.dataWrite (i.valid && i.eof) i.discard
        (i.valid && !(dataFull c s)) := rfl

theorem step_headerWrite_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).headerWrite =
      rollbackStep (headerCapacity c) s.headerWrite ((i.valid && i.eof) && !(dataFull c s)) false
        (!(headerFull c s) && ((i.valid && i.eof) && !(dataFull c s))) := rfl

theorem step_dataMemory_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).dataMemory =
      if (i.valid && !(dataFull c s)) = true then
        writeMemory s.dataMemory (s.dataWrite.write % dataCapacity c) ⟨packedInput c i, some t⟩
      else s.dataMemory := rfl

theorem step_headerMemory_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).headerMemory =
      if (!(headerFull c s) && ((i.valid && i.eof) && !(dataFull c s))) = true then
        writeMemory s.headerMemory (s.headerWrite.write % headerCapacity c)
          ⟨i.ip % pow2 c.headerWidth, some t⟩
      else s.headerMemory := rfl

theorem step_dataOutput_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).dataOutput = s.dataMemory (s.dataRead % dataCapacity c) := rfl

theorem step_headerOutput_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).headerOutput = s.headerMemory (s.headerRead % headerCapacity c) := rfl

theorem step_emptyDelay_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).emptyDelay = dataEmpty c s := rfl

theorem step_headerRead_eq (c : Config) (t : Nat) (s : State) (i : Input) :
    (step c t s i).headerRead =
      if (eofBit s.dataOutput.word && !(headerEmpty c s)) = true then
        wrap (headerCapacity c) (s.headerRead + 1) else s.headerRead := rfl

theorem step_dataRead_ack (c : Config) (t : Nat) (s : State) (i : Input) (ha : i.ack = true) :
    (step c t s i).dataRead =
      if dataEmpty c s = true then s.dataRead else wrap (dataCapacity c) (s.dataRead + 1) := by
  cases he : dataEmpty c s <;> simp [step, nextDataRead, dataSignals, fallingAck, ha, he]

theorem step_dataMemory_idle (c : Config) (t : Nat) (s : State) (i : Input)
    (hv : i.valid = false) : (step c t s i).dataMemory = s.dataMemory := by
  simp [step_dataMemory_eq, hv]

theorem step_headerMemory_idle (c : Config) (t : Nat) (s : State) (i : Input)
    (hv : i.valid = false) : (step c t s i).headerMemory = s.headerMemory := by
  simp [step_headerMemory_eq, hv]

/-- The four ACK-history registers after an edge with ACK held high. -/
structure Quiet (s : State) : Prop where
  bubble : s.bubbleDelay = false
  prev : s.previousAck = true
  remember : s.rewindRemember = false
  block : s.rewindBlock = false

theorem step_quiet (c : Config) (t : Nat) (s : State) (i : Input)
    (hr : s.rewindRemember = false) (ha : i.ack = true) : Quiet (step c t s i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [step, dataSignals, fallingAck, ha]
  · simp [step, ha]
  · simp [step, nextRewindRemember, ha]
  · simp [step, nextRewindBlock, dataSignals, fallingAck, ha, hr]

theorem invalid_of_empty (c : Config) (s : State) (i : Input) (h : s.emptyDelay = true) :
    (observe c s i).valid = false := by
  simp [observe, dataSignals, h]

/-! ### Phase invariants of one drained packet (relative clock `k` from `t0`) -/

/-- Clocks `t0 + k`, `k < len`: `k` words accepted, nothing committed. -/
structure PreInv (c : Config) (t0 wd wh : Nat) (pk : Packet) (k : Nat) (s : State) : Prop where
  quiet : Quiet s
  dataWrite : s.dataWrite = ⟨ptr (dataCapacity c) wd k, ptr (dataCapacity c) wd 0, false⟩
  headerWrite : s.headerWrite =
    ⟨ptr (headerCapacity c) wh 0, ptr (headerCapacity c) wh 0, false⟩
  dataRead : s.dataRead = ptr (dataCapacity c) wd 0
  headerRead : s.headerRead = ptr (headerCapacity c) wh 0
  emptyDelay : s.emptyDelay = true
  memory : ∀ n, n < k → s.dataMemory ((wd + n) % dataCapacity c) = wordCell c t0 pk n

/-- Clock `t0 + len`: EOF accepted, both commits pending. -/
structure CommitInv (c : Config) (t0 wd wh : Nat) (pk : Packet) (s : State) : Prop where
  quiet : Quiet s
  dataWrite : s.dataWrite =
    ⟨ptr (dataCapacity c) wd pk.len, ptr (dataCapacity c) wd 0, true⟩
  headerWrite : s.headerWrite =
    ⟨ptr (headerCapacity c) wh 1, ptr (headerCapacity c) wh 0, true⟩
  dataRead : s.dataRead = ptr (dataCapacity c) wd 0
  headerRead : s.headerRead = ptr (headerCapacity c) wh 0
  emptyDelay : s.emptyDelay = true
  memory : ∀ n, n < pk.len → s.dataMemory ((wd + n) % dataCapacity c) = wordCell c t0 pk n
  headerMemory : s.headerMemory (ptr (headerCapacity c) wh 0 % headerCapacity c) =
    headerCell c t0 pk

/-- Clock `t0 + len + 1`: both commits visible, first word fetched, still invalid. -/
structure ReadZeroInv (c : Config) (t0 wd wh : Nat) (pk : Packet) (s : State) : Prop where
  quiet : Quiet s
  dataWrite : s.dataWrite =
    ⟨ptr (dataCapacity c) wd pk.len, ptr (dataCapacity c) wd pk.len, false⟩
  headerWrite : s.headerWrite =
    ⟨ptr (headerCapacity c) wh 1, ptr (headerCapacity c) wh 1, false⟩
  dataRead : s.dataRead = ptr (dataCapacity c) wd 0
  headerRead : s.headerRead = ptr (headerCapacity c) wh 0
  emptyDelay : s.emptyDelay = true
  dataOutput : s.dataOutput = wordCell c t0 pk 0
  headerOutput : s.headerOutput = headerCell c t0 pk
  memory : ∀ n, n < pk.len → s.dataMemory ((wd + n) % dataCapacity c) = wordCell c t0 pk n
  headerMemory : s.headerMemory (ptr (headerCapacity c) wh 0 % headerCapacity c) =
    headerCell c t0 pk

/-- Clock `t0 + len + 2 + j`: word `j` is on the public outputs. -/
structure ReadInv (c : Config) (t0 wd wh : Nat) (pk : Packet) (j : Nat) (s : State) : Prop where
  quiet : Quiet s
  dataWrite : s.dataWrite =
    ⟨ptr (dataCapacity c) wd pk.len, ptr (dataCapacity c) wd pk.len, false⟩
  headerWrite : s.headerWrite =
    ⟨ptr (headerCapacity c) wh 1, ptr (headerCapacity c) wh 1, false⟩
  dataRead : s.dataRead = ptr (dataCapacity c) wd (j + 1)
  headerRead : s.headerRead = ptr (headerCapacity c) wh 0 ∨
    (j + 1 = pk.len ∧ s.headerRead = ptr (headerCapacity c) wh 1)
  emptyDelay : s.emptyDelay = false
  dataOutput : s.dataOutput = wordCell c t0 pk j
  headerOutput : s.headerOutput = headerCell c t0 pk
  memory : ∀ n, n < pk.len → s.dataMemory ((wd + n) % dataCapacity c) = wordCell c t0 pk n
  headerMemory : s.headerMemory (ptr (headerCapacity c) wh 0 % headerCapacity c) =
    headerCell c t0 pk

theorem pre_zero (c : Config) (t0 wd wh : Nat) (pk : Packet) (s : State)
    (hq : Quiescent c s wd wh) : PreInv c t0 wd wh pk 0 s := by
  have h0 : ptr (dataCapacity c) wd 0 = wd := ptr_zero _ _ hq.dataBound
  have h1 : ptr (headerCapacity c) wh 0 = wh := ptr_zero _ _ hq.headerBound
  refine ⟨⟨hq.bubbleDelay, hq.previousAck, hq.rewindRemember, hq.rewindBlock⟩,
    ?_, ?_, ?_, ?_, hq.emptyDelay, ?_⟩
  · rw [h0]
    exact hq.dataWrite
  · rw [h1]
    exact hq.headerWrite
  · rw [h0]
    exact hq.dataRead
  · rw [h1]
    exact hq.headerRead
  · intro n hn
    exact absurd hn (Nat.not_lt_zero n)

theorem data_memory_write (c : Config) (t0 wd k : Nat) (pk : Packet) (s : State)
    (hC : 0 < dataCapacity c) (hkC : k < dataCapacity c)
    (fv : (frameInput pk k).valid = true) (hdf : dataFull c s = false)
    (hwr : s.dataWrite.write = ptr (dataCapacity c) wd k)
    (hmem : ∀ n, n < k → s.dataMemory ((wd + n) % dataCapacity c) = wordCell c t0 pk n) :
    ∀ n, n < k + 1 →
      (step c (t0 + k) s (frameInput pk k)).dataMemory ((wd + n) % dataCapacity c) =
        wordCell c t0 pk n := by
  intro n hn
  rw [step_dataMemory_eq, fv, hdf]
  show writeMemory s.dataMemory (s.dataWrite.write % dataCapacity c)
      ⟨packedInput c (frameInput pk k), some (t0 + k)⟩ ((wd + n) % dataCapacity c) =
    wordCell c t0 pk n
  rw [hwr, ptr_low]
  simp only [writeMemory]
  by_cases hnk : n = k
  · subst hnk
    simp [wordCell]
  · rw [if_neg (fun h => hnk (mod_add_inj _ wd n k hC (by omega) hkC h))]
    exact hmem n (by omega)

theorem pre_step (c : Config) (t0 wd wh : Nat) (pk : Packet) (k : Nat) (s : State)
    (hk : k + 1 < pk.len) (hcap : pk.len < dataCapacity c)
    (hs : PreInv c t0 wd wh pk k s) :
    PreInv c t0 wd wh pk (k + 1) (step c (t0 + k) s (frameInput pk k)) := by
  have hC := dataCapacity_pos c
  have hkl : k < pk.len := by omega
  have fv : (frameInput pk k).valid = true := by simp [frame_lt pk k hkl]
  have fa : (frameInput pk k).ack = true := by simp [frame_lt pk k hkl]
  have fd : (frameInput pk k).discard = false := by simp [frame_lt pk k hkl]
  have fe : (frameInput pk k).eof = false := by
    rw [frame_lt pk k hkl]
    exact beq_eq_false_iff_ne.mpr (by omega)
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hs.dataRead]
    exact fullNode_ptr_false _ wd 0 k hC (Nat.zero_le k) (by omega)
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hs.headerWrite, hs.headerRead]
    exact fullNode_self _ _
  have hde : dataEmpty c s = true := by
    simp [dataEmpty, hs.dataWrite, hs.dataRead, hdf]
  have hhe : headerEmpty c s = true := by
    simp [headerEmpty, hs.headerWrite, hs.headerRead, hhf]
  refine ⟨step_quiet c (t0 + k) s _ hs.quiet.remember fa, ?_, ?_, ?_, ?_, hde, ?_⟩
  · rw [step_dataWrite_eq, hs.dataWrite, fv, fe, fd, hdf, ← ptr_succ]
    rfl
  · rw [step_headerWrite_eq, hs.headerWrite, fv, fe, hdf, hhf]
    rfl
  · simp [step_dataRead_ack c (t0 + k) s _ fa, hde, hs.dataRead]
  · simp [step_headerRead_eq, hhe, hs.headerRead]
  · exact data_memory_write c t0 wd k pk s hC (by omega) fv hdf (by simp [hs.dataWrite])
      hs.memory

theorem pre_commit (c : Config) (t0 wd wh : Nat) (pk : Packet) (k : Nat) (s : State)
    (hk : k + 1 = pk.len) (hcap : pk.len < dataCapacity c) (hH : 2 ≤ headerCapacity c)
    (hs : PreInv c t0 wd wh pk k s) :
    CommitInv c t0 wd wh pk (step c (t0 + k) s (frameInput pk k)) := by
  have hC := dataCapacity_pos c
  have hkl : k < pk.len := by omega
  have fv : (frameInput pk k).valid = true := by simp [frame_lt pk k hkl]
  have fa : (frameInput pk k).ack = true := by simp [frame_lt pk k hkl]
  have fd : (frameInput pk k).discard = false := by simp [frame_lt pk k hkl]
  have fip : (frameInput pk k).ip = pk.ip := by simp [frame_lt pk k hkl]
  have fe : (frameInput pk k).eof = true := by
    rw [frame_lt pk k hkl]
    exact beq_iff_eq.mpr hk
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hs.dataRead]
    exact fullNode_ptr_false _ wd 0 k hC (Nat.zero_le k) (by omega)
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hs.headerWrite, hs.headerRead]
    exact fullNode_self _ _
  have hde : dataEmpty c s = true := by
    simp [dataEmpty, hs.dataWrite, hs.dataRead, hdf]
  have hhe : headerEmpty c s = true := by
    simp [headerEmpty, hs.headerWrite, hs.headerRead, hhf]
  have hk1 : pk.len - 1 = k := by omega
  refine ⟨step_quiet c (t0 + k) s _ hs.quiet.remember fa, ?_, ?_, ?_, ?_, hde, ?_, ?_⟩
  · rw [step_dataWrite_eq, hs.dataWrite, fv, fe, fd, hdf, ← hk, ← ptr_succ]
    rfl
  · rw [step_headerWrite_eq, hs.headerWrite, fv, fe, hdf, hhf, ← ptr_one]
    rfl
  · simp [step_dataRead_ack c (t0 + k) s _ fa, hde, hs.dataRead]
  · simp [step_headerRead_eq, hhe, hs.headerRead]
  · intro n hn
    exact data_memory_write c t0 wd k pk s hC (by omega) fv hdf (by simp [hs.dataWrite])
      hs.memory n (by omega)
  · rw [step_headerMemory_eq, fv, fe, hdf, hhf]
    show writeMemory s.headerMemory (s.headerWrite.write % headerCapacity c)
        ⟨(frameInput pk k).ip % pow2 c.headerWidth, some (t0 + k)⟩
        (ptr (headerCapacity c) wh 0 % headerCapacity c) = headerCell c t0 pk
    simp [writeMemory, hs.headerWrite, headerCell, fip, hk1]

theorem commit_step (c : Config) (t0 wd wh : Nat) (pk : Packet) (s : State) (i : Input) (t : Nat)
    (hv : i.valid = false) (ha : i.ack = true) (hlen : 1 ≤ pk.len)
    (hcap : pk.len < dataCapacity c) (hH : 2 ≤ headerCapacity c)
    (hs : CommitInv c t0 wd wh pk s) : ReadZeroInv c t0 wd wh pk (step c t s i) := by
  have hC := dataCapacity_pos c
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hs.dataRead]
    exact fullNode_ptr_false _ wd 0 pk.len hC (Nat.zero_le _) hcap
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hs.headerWrite, hs.headerRead]
    exact fullNode_ptr_false _ wh 0 1 (by omega) (by omega) (by omega)
  have hde : dataEmpty c s = true := by
    simp [dataEmpty, hs.dataWrite, hs.dataRead, hdf]
  have hhe : headerEmpty c s = true := by
    simp [headerEmpty, hs.headerWrite, hs.headerRead, hhf]
  refine ⟨step_quiet c t s i hs.quiet.remember ha, ?_, ?_, ?_, ?_, hde, ?_, ?_, ?_, ?_⟩
  · rw [step_dataWrite_eq, hs.dataWrite, hv]
    rfl
  · rw [step_headerWrite_eq, hs.headerWrite, hv, hhf]
    rfl
  · simp [step_dataRead_ack c t s i ha, hde, hs.dataRead]
  · simp [step_headerRead_eq, hhe, hs.headerRead]
  · rw [step_dataOutput_eq, hs.dataRead, ptr_low]
    exact hs.memory 0 (by omega)
  · rw [step_headerOutput_eq, hs.headerRead]
    exact hs.headerMemory
  · intro n hn
    rw [step_dataMemory_idle c t s i hv]
    exact hs.memory n hn
  · rw [step_headerMemory_idle c t s i hv]
    exact hs.headerMemory

theorem readZero_step (c : Config) (t0 wd wh : Nat) (pk : Packet) (s : State) (i : Input)
    (t : Nat) (hv : i.valid = false) (ha : i.ack = true) (hlen : 1 ≤ pk.len)
    (hcap : pk.len < dataCapacity c) (hH : 2 ≤ headerCapacity c)
    (hpw : 64 ≤ c.payloadWidth) (hframe : EofFramed c pk)
    (hs : ReadZeroInv c t0 wd wh pk s) : ReadInv c t0 wd wh pk 0 (step c t s i) := by
  have hC := dataCapacity_pos c
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hs.dataRead]
    exact fullNode_ptr_false _ wd 0 pk.len hC (Nat.zero_le _) hcap
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hs.headerWrite, hs.headerRead]
    exact fullNode_ptr_false _ wh 0 1 (by omega) (by omega) (by omega)
  have hde : dataEmpty c s = false := by
    simp [dataEmpty, hs.dataWrite, hs.dataRead, hdf,
      ptr_beq_false (dataCapacity c) wd pk.len 0 hC (by omega) (by omega) (by omega)]
  have hhe : headerEmpty c s = false := by
    simp [headerEmpty, hs.headerWrite, hs.headerRead, hhf,
      ptr_beq_false (headerCapacity c) wh 1 0 (by omega) (by omega) (by omega) (by omega)]
  refine ⟨step_quiet c t s i hs.quiet.remember ha, ?_, ?_, ?_, ?_, hde, ?_, ?_, ?_, ?_⟩
  · rw [step_dataWrite_eq, hs.dataWrite, hv]
    rfl
  · rw [step_headerWrite_eq, hs.headerWrite, hv, hhf]
    rfl
  · rw [step_dataRead_ack c t s i ha, hde, hs.dataRead]
    exact ptr_succ _ _ _
  · rw [step_headerRead_eq, hs.dataOutput, word_eof c t0 pk 0 (by omega) hpw hframe, hhe,
      hs.headerRead]
    cases hb : (0 + 1 == pk.len)
    · exact Or.inl rfl
    · exact Or.inr ⟨beq_iff_eq.mp hb, ptr_one _ _⟩
  · rw [step_dataOutput_eq, hs.dataRead, ptr_low]
    exact hs.memory 0 (by omega)
  · rw [step_headerOutput_eq, hs.headerRead]
    exact hs.headerMemory
  · intro n hn
    rw [step_dataMemory_idle c t s i hv]
    exact hs.memory n hn
  · rw [step_headerMemory_idle c t s i hv]
    exact hs.headerMemory

theorem read_step (c : Config) (t0 wd wh : Nat) (pk : Packet) (j : Nat) (s : State) (i : Input)
    (t : Nat) (hv : i.valid = false) (ha : i.ack = true) (hj : j + 1 < pk.len)
    (hcap : pk.len < dataCapacity c) (hH : 2 ≤ headerCapacity c)
    (hpw : 64 ≤ c.payloadWidth) (hframe : EofFramed c pk)
    (hs : ReadInv c t0 wd wh pk j s) : ReadInv c t0 wd wh pk (j + 1) (step c t s i) := by
  have hC := dataCapacity_pos c
  have hr0 : s.headerRead = ptr (headerCapacity c) wh 0 := by
    rcases hs.headerRead with h | ⟨h, _⟩
    · exact h
    · omega
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hs.dataRead]
    exact fullNode_ptr_false _ wd (j + 1) pk.len hC (by omega) hcap
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hs.headerWrite, hr0]
    exact fullNode_ptr_false _ wh 0 1 (by omega) (by omega) (by omega)
  have hde : dataEmpty c s = false := by
    simp [dataEmpty, hs.dataWrite, hs.dataRead, hdf,
      ptr_beq_false (dataCapacity c) wd pk.len (j + 1) hC (by omega) (by omega) (by omega)]
  have hbf : (j + 1 == pk.len) = false := beq_eq_false_iff_ne.mpr (by omega)
  refine ⟨step_quiet c t s i hs.quiet.remember ha, ?_, ?_, ?_, ?_, hde, ?_, ?_, ?_, ?_⟩
  · rw [step_dataWrite_eq, hs.dataWrite, hv]
    rfl
  · rw [step_headerWrite_eq, hs.headerWrite, hv, hhf]
    rfl
  · rw [step_dataRead_ack c t s i ha, hde, hs.dataRead]
    exact ptr_succ _ _ _
  · left
    rw [step_headerRead_eq, hs.dataOutput, word_eof c t0 pk j (by omega) hpw hframe, hbf, hr0]
    rfl
  · rw [step_dataOutput_eq, hs.dataRead, ptr_low]
    exact hs.memory (j + 1) hj
  · rw [step_headerOutput_eq, hr0]
    exact hs.headerMemory
  · intro n hn
    rw [step_dataMemory_idle c t s i hv]
    exact hs.memory n hn
  · rw [step_headerMemory_idle c t s i hv]
    exact hs.headerMemory

theorem read_final (c : Config) (t0 wd wh : Nat) (pk : Packet) (j : Nat) (s : State) (i : Input)
    (t : Nat) (hv : i.valid = false) (ha : i.ack = true) (hj : j + 1 = pk.len)
    (hcap : pk.len < dataCapacity c) (hH : 2 ≤ headerCapacity c)
    (hpw : 64 ≤ c.payloadWidth) (hframe : EofFramed c pk)
    (hs : ReadInv c t0 wd wh pk j s) :
    Quiescent c (step c t s i) (ptr (dataCapacity c) wd pk.len) (ptr (headerCapacity c) wh 1) := by
  have hC := dataCapacity_pos c
  have hdr : s.dataRead = ptr (dataCapacity c) wd pk.len := by
    rw [hs.dataRead, hj]
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hdr]
    exact fullNode_self _ _
  have hde : dataEmpty c s = true := by
    simp [dataEmpty, hs.dataWrite, hdr, hdf]
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hs.headerWrite]
    rcases hs.headerRead with h | ⟨_, h⟩
    · rw [h]
      exact fullNode_ptr_false _ wh 0 1 (by omega) (by omega) (by omega)
    · rw [h]
      exact fullNode_self _ _
  have hbt : (j + 1 == pk.len) = true := beq_iff_eq.mpr hj
  have hq := step_quiet c t s i hs.quiet.remember ha
  refine ⟨ptr_lt _ _ _ hC, ptr_lt _ _ _ (by omega), ?_, ?_, ?_, ?_, hde,
    hq.bubble, hq.prev, hq.remember, hq.block⟩
  · rw [step_dataWrite_eq, hs.dataWrite, hv]
    rfl
  · simp [step_dataRead_ack c t s i ha, hde, hdr]
  · rw [step_headerWrite_eq, hs.headerWrite, hv, hhf]
    rfl
  · rw [step_headerRead_eq, hs.dataOutput, word_eof c t0 pk j (by omega) hpw hframe, hbt]
    rcases hs.headerRead with h | ⟨_, h⟩
    · have hhe : headerEmpty c s = false := by
        simp [headerEmpty, hs.headerWrite, h, hhf,
          ptr_beq_false (headerCapacity c) wh 1 0 (by omega) (by omega) (by omega) (by omega)]
      rw [hhe, h]
      exact ptr_one _ _
    · have hhe : headerEmpty c s = true := by
        simp [headerEmpty, hs.headerWrite, h, hhf]
      rw [hhe, h]
      rfl

theorem pre_accepts (c : Config) (t0 wd wh : Nat) (pk : Packet) (k : Nat) (s : State)
    (hk : k < pk.len) (hcap : pk.len < dataCapacity c) (hs : PreInv c t0 wd wh pk k s) :
    (observe c s (frameInput pk k)).ackIn = true := by
  have hC := dataCapacity_pos c
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hs.dataWrite, hs.dataRead]
    exact fullNode_ptr_false _ wd 0 k hC (Nat.zero_le k) (by omega)
  have fv : (frameInput pk k).valid = true := by simp [frame_lt pk k hk]
  simp [observe, dataSignals, fv, hdf]

theorem read_output (c : Config) (t0 wd wh : Nat) (pk : Packet) (j : Nat) (s : State)
    (i : Input) (hj : j < pk.len) (hpw : 64 ≤ c.payloadWidth) (hframe : EofFramed c pk)
    (hs : ReadInv c t0 wd wh pk j s) : DeliveredWord c pk t0 j (observe c s i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s.dataOutput.word % pow2 64 = pk.words j % pow2 64
    rw [hs.dataOutput]
    exact word_low c t0 pk j hj hpw
  · simp [observe, dataSignals, hs.quiet.bubble, hs.emptyDelay, hs.quiet.block]
  · simp [observe, hs.headerOutput, headerCell]
  · show eofBit s.dataOutput.word = (j + 1 == pk.len)
    rw [hs.dataOutput]
    exact word_eof c t0 pk j hj hpw hframe
  · simp [observe, hs.dataOutput, wordCell]
  · simp [observe, hs.headerOutput, headerCell]

/-! ### Principal positive theorems -/

/-- One serviced idle edge (ACK high) from any represented startup leaves a quiescent
buffer with all pointers at zero. -/
theorem idle_quiescent (c : Config) (startup : Startup) (t : Nat) :
    Quiescent c (step c t (initial startup) Witnesses.serviceIdle) 0 0 := by
  have hC := dataCapacity_pos c
  have hH : 0 < headerCapacity c := Nat.two_pow_pos c.headerDepthBits
  have hdf : dataFull c (initial startup) = false := fullNode_self (dataCapacity c) 0
  have hhf : headerFull c (initial startup) = false := fullNode_self (headerCapacity c) 0
  have hde : dataEmpty c (initial startup) = true := by
    unfold dataEmpty
    rw [hdf]
    rfl
  have hhe : headerEmpty c (initial startup) = true := by
    unfold headerEmpty
    rw [hhf]
    rfl
  have hq := step_quiet c t (initial startup) Witnesses.serviceIdle rfl rfl
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, hde, hq.bubble, hq.prev, hq.remember, hq.block⟩
  · rw [step_dataWrite_eq]
    cases startup with
    | mk a b d e f g => cases a <;> rfl
  · rw [step_dataRead_ack c t (initial startup) Witnesses.serviceIdle rfl, hde]
    rfl
  · rw [step_headerWrite_eq, hhf]
    cases startup with
    | mk a b d e f g => cases b <;> rfl
  · rw [step_headerRead_eq, hhe]
    simp [initial]

/-- A stream whose clock 0 is a serviced idle edge is quiescent at clock 1 for every
represented startup choice. -/
theorem stream_start (c : Config) (startup : Startup) (input : Nat → Input)
    (h0 : input 0 = Witnesses.serviceIdle) : Quiescent c (stateAt c startup input 1) 0 0 := by
  show Quiescent c (step c 0 (initial startup) (input 0)) 0 0
  rw [h0]
  exact idle_quiescent c startup 0

/-- A serviced idle input: no valid word and ACK high. Payload, IP, EOF and discard are
unconstrained, because none of them reaches a gate while valid is low. -/
structure IdleInput (i : Input) : Prop where
  invalid : i.valid = false
  ack : i.ack = true

/-- One serviced idle edge keeps a quiescent buffer quiescent at the same pointers, and the
public valid output is low on that clock. -/
theorem idle_step_preserves_quiescent (c : Config) (t : Nat) (s : State) (i : Input)
    (wd wh : Nat) (hq : Quiescent c s wd wh) (hv : i.valid = false) (ha : i.ack = true) :
    (observe c s i).valid = false ∧ Quiescent c (step c t s i) wd wh := by
  have hdf : dataFull c s = false := by
    unfold dataFull
    rw [hq.dataWrite, hq.dataRead]
    exact fullNode_self _ _
  have hhf : headerFull c s = false := by
    unfold headerFull
    rw [hq.headerWrite, hq.headerRead]
    exact fullNode_self _ _
  have hde : dataEmpty c s = true := by
    simp [dataEmpty, hq.dataWrite, hq.dataRead, hdf]
  have hhe : headerEmpty c s = true := by
    simp [headerEmpty, hq.headerWrite, hq.headerRead, hhf]
  have hqt := step_quiet c t s i hq.rewindRemember ha
  refine ⟨invalid_of_empty c s i hq.emptyDelay,
    ⟨hq.dataBound, hq.headerBound, ?_, ?_, ?_, ?_, hde,
      hqt.bubble, hqt.prev, hqt.remember, hqt.block⟩⟩
  · rw [step_dataWrite_eq, hq.dataWrite, hv]
    rfl
  · simp [step_dataRead_ack c t s i ha, hde, hq.dataRead]
  · rw [step_headerWrite_eq, hq.headerWrite, hv, hhf]
    rfl
  · simp [step_headerRead_eq, hhe, hq.headerRead]

/-- **Arbitrary idle periods.** For every number `k` of serviced idle clocks starting at a
quiescent clock `t`, the public valid output is low on each of those clocks and the buffer
is still quiescent, with unchanged pointers, at `t + k`. -/
theorem idle_steps_preserve_quiescent (c : Config) (startup : Startup) (input : Nat → Input)
    (t wd wh : Nat) (hq : Quiescent c (stateAt c startup input t) wd wh) :
    ∀ k, (∀ n, n < k → IdleInput (input (t + n))) →
      (∀ n, n < k → (outputAt c startup input (t + n)).valid = false) ∧
      Quiescent c (stateAt c startup input (t + k)) wd wh := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun n hn => absurd hn (Nat.not_lt_zero n), ?_⟩
    rw [Nat.add_zero]
    exact hq
  | succ k ih =>
    intro hidle
    obtain ⟨hout, hqk⟩ := ih (fun n hn => hidle n (by omega))
    have hik := hidle k (by omega)
    have hstep := idle_step_preserves_quiescent c (t + k) (stateAt c startup input (t + k))
      (input (t + k)) wd wh hqk hik.invalid hik.ack
    refine ⟨fun n hn => ?_, ?_⟩
    · by_cases hnk : n < k
      · exact hout n hnk
      · rw [show n = k by omega]
        exact hstep.1
    · rw [show t + (k + 1) = t + k + 1 by omega, stateAt_succ]
      exact hstep.2

/-- **Positive packet delivery.** For every legal configuration, every startup choice,
every pointer base reached by a quiescent buffer, and every admissible packet presented
at `t0` and followed by `len + 2` serviced idle clocks: all `len` words are accepted;
outputs stay invalid through clock `t0 + len + 1`; word `j` appears at exactly
`t0 + len + 2 + j` with its low 64 bits, EOF iff `j = len - 1`, its own input clock
`t0 + j` as data origin, and the packet IP (header origin: the EOF clock); and the buffer
is quiescent again at `t0 + 2 * len + 2` with both pointer bases advanced. -/
theorem packet_delivery (c : Config) (hc : Supported c) (startup : Startup)
    (input : Nat → Input) (t0 wd wh : Nat) (pk : Packet)
    (hq : Quiescent c (stateAt c startup input t0) wd wh)
    (hlen : 1 ≤ pk.len) (hcap : pk.len < dataCapacity c) (hframe : EofFramed c pk)
    (hin : ∀ k, k < 2 * pk.len + 2 → input (t0 + k) = frameInput pk k) :
    PacketDelivered c startup input t0 pk ∧
    Quiescent c (stateAt c startup input (t0 + (2 * pk.len + 2)))
      (ptr (dataCapacity c) wd pk.len) (ptr (headerCapacity c) wh 1) := by
  obtain ⟨_, hhd, hpw, _⟩ := hc
  have hH := headerCapacity_two c hhd
  have hin_at : ∀ n k, n = t0 + k → k < 2 * pk.len + 2 → input n = frameInput pk k := by
    intro n k hn hk
    rw [hn]
    exact hin k hk
  have pre : ∀ k, k < pk.len → PreInv c t0 wd wh pk k (stateAt c startup input (t0 + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact pre_zero c t0 wd wh pk _ hq
    | succ k ih =>
      intro hk
      rw [show t0 + (k + 1) = t0 + k + 1 by omega, stateAt_succ,
        hin_at (t0 + k) k rfl (by omega)]
      exact pre_step c t0 wd wh pk k _ hk hcap (ih (by omega))
  have hcommit : CommitInv c t0 wd wh pk (stateAt c startup input (t0 + pk.len)) := by
    rw [show t0 + pk.len = t0 + (pk.len - 1) + 1 by omega, stateAt_succ,
      hin_at (t0 + (pk.len - 1)) (pk.len - 1) rfl (by omega)]
    exact pre_commit c t0 wd wh pk (pk.len - 1) _ (by omega) hcap hH (pre (pk.len - 1) (by omega))
  have hzero : ReadZeroInv c t0 wd wh pk (stateAt c startup input (t0 + pk.len + 1)) := by
    rw [stateAt_succ, hin_at (t0 + pk.len) pk.len rfl (by omega)]
    have hi := frame_idle pk pk.len (Nat.le_refl _)
    exact commit_step c t0 wd wh pk _ _ _ hi.1 hi.2 hlen hcap hH hcommit
  have hread : ∀ j, j < pk.len →
      ReadInv c t0 wd wh pk j (stateAt c startup input (t0 + pk.len + 2 + j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show t0 + pk.len + 2 + 0 = t0 + pk.len + 1 + 1 by omega, stateAt_succ,
        hin_at (t0 + pk.len + 1) (pk.len + 1) (by omega) (by omega)]
      have hi := frame_idle pk (pk.len + 1) (by omega)
      exact readZero_step c t0 wd wh pk _ _ _ hi.1 hi.2 hlen hcap hH hpw hframe hzero
    | succ j ih =>
      intro hj
      rw [show t0 + pk.len + 2 + (j + 1) = t0 + pk.len + 2 + j + 1 by omega, stateAt_succ,
        hin_at (t0 + pk.len + 2 + j) (pk.len + 2 + j) (by omega) (by omega)]
      have hi := frame_idle pk (pk.len + 2 + j) (by omega)
      exact read_step c t0 wd wh pk j _ _ _ hi.1 hi.2 hj hcap hH hpw hframe (ih (by omega))
  have hfinal : Quiescent c (stateAt c startup input (t0 + (2 * pk.len + 2)))
      (ptr (dataCapacity c) wd pk.len) (ptr (headerCapacity c) wh 1) := by
    rw [show t0 + (2 * pk.len + 2) = t0 + pk.len + 2 + (pk.len - 1) + 1 by omega, stateAt_succ,
      hin_at (t0 + pk.len + 2 + (pk.len - 1)) (pk.len + 2 + (pk.len - 1)) (by omega) (by omega)]
    have hi := frame_idle pk (pk.len + 2 + (pk.len - 1)) (by omega)
    exact read_final c t0 wd wh pk (pk.len - 1) _ _ _ hi.1 hi.2 (by omega) hcap hH hpw hframe
      (hread (pk.len - 1) (by omega))
  refine ⟨⟨?_, ?_, ?_⟩, hfinal⟩
  · intro k hk
    unfold outputAt
    rw [hin k (by omega)]
    exact pre_accepts c t0 wd wh pk k _ hk hcap (pre k hk)
  · intro k hk
    unfold outputAt
    rcases (by omega : k < pk.len ∨ k = pk.len ∨ k = pk.len + 1) with h | h | h
    · exact invalid_of_empty c _ _ (pre k h).emptyDelay
    · subst h
      exact invalid_of_empty c _ _ hcommit.emptyDelay
    · subst h
      rw [show t0 + (pk.len + 1) = t0 + pk.len + 1 by omega]
      exact invalid_of_empty c _ _ hzero.emptyDelay
  · intro j hj
    unfold outputAt
    exact read_output c t0 wd wh pk j _ _ hj hpw hframe (hread j hj)

/-- **Exactly-once, in-order delivery within the packet window.** Among the clocks
`t0 … t0 + 2 * len + 1`, an output is valid exactly at `t0 + len + 2 + j` for `j < len`,
and the valid output there carries data origin `t0 + j`: each accepted input word is
delivered once, in input order, and no other valid word appears in the window. -/
theorem packet_exactly_once (c : Config) (hc : Supported c) (startup : Startup)
    (input : Nat → Input) (t0 wd wh : Nat) (pk : Packet)
    (hq : Quiescent c (stateAt c startup input t0) wd wh)
    (hlen : 1 ≤ pk.len) (hcap : pk.len < dataCapacity c) (hframe : EofFramed c pk)
    (hin : ∀ k, k < 2 * pk.len + 2 → input (t0 + k) = frameInput pk k) :
    ∀ k, k < 2 * pk.len + 2 →
      ((outputAt c startup input (t0 + k)).valid = true ↔ pk.len + 2 ≤ k) ∧
      (pk.len + 2 ≤ k →
        (outputAt c startup input (t0 + k)).dataOrigin = some (t0 + (k - (pk.len + 2)))) := by
  intro k hk
  have hd := (packet_delivery c hc startup input t0 wd wh pk hq hlen hcap hframe hin).1
  by_cases h : pk.len + 2 ≤ k
  · have hdw := hd.delivered (k - (pk.len + 2)) (by omega)
    rw [show t0 + pk.len + 2 + (k - (pk.len + 2)) = t0 + k by omega] at hdw
    exact ⟨⟨fun _ => h, fun _ => hdw.valid⟩, fun _ => hdw.dataOrigin⟩
  · have hv := hd.quietBefore k (by omega)
    refine ⟨⟨fun h' => ?_, fun h' => absurd h' h⟩, fun h' => absurd h' h⟩
    rw [hv] at h'
    cases h'

/-- A packet preceded by `idle` extra serviced idle clocks (`idle = 0` is allowed). -/
structure ScheduledPacket where
  idle : Nat
  packet : Packet

/-- A stream of scheduled packets starting at clock `t`: each slot is `idle` serviced idle
clocks, then the packet's frame (its words and its `len + 2` drain clocks). The next slot
starts when the previous frame ends, so consecutive packet starts differ by at least
`2 * len + 2`, with an arbitrary idle gap on top. -/
def PacketsFramed (input : Nat → Input) : Nat → List ScheduledPacket → Prop
  | _, [] => True
  | t, sl :: rest => (∀ n, n < sl.idle → IdleInput (input (t + n))) ∧
      (∀ k, k < 2 * sl.packet.len + 2 → input (t + sl.idle + k) = frameInput sl.packet k) ∧
      PacketsFramed input (t + sl.idle + (2 * sl.packet.len + 2)) rest

/-- Stream-level specification: outputs are invalid throughout every idle gap, and each
packet is delivered (`PacketDelivered`) from its own explicit start clock. -/
def StreamDelivered (c : Config) (startup : Startup) (input : Nat → Input) :
    Nat → List ScheduledPacket → Prop
  | _, [] => True
  | t, sl :: rest =>
      (∀ n, n < sl.idle → (outputAt c startup input (t + n)).valid = false) ∧
      PacketDelivered c startup input (t + sl.idle) sl.packet ∧
      StreamDelivered c startup input (t + sl.idle + (2 * sl.packet.len + 2)) rest

/-- **Unbounded streaming with arbitrary idle gaps.** Any finite list of admissible packets,
each preceded by any number of serviced idle clocks (before the first packet and between
consecutive drained packets), is delivered packet by packet (with arbitrary pointer
wrap-around), starting from any quiescent clock; every idle clock has invalid output. -/
theorem stream_delivery (c : Config) (hc : Supported c) (startup : Startup)
    (input : Nat → Input) (ps : List ScheduledPacket) (t wd wh : Nat)
    (hq : Quiescent c (stateAt c startup input t) wd wh)
    (hv : ∀ sl, sl ∈ ps → ValidPacket c sl.packet) (hf : PacketsFramed input t ps) :
    StreamDelivered c startup input t ps := by
  induction ps generalizing t wd wh with
  | nil => trivial
  | cons sl rest ih =>
    have hpk := hv sl (by simp)
    have hf' : (∀ n, n < sl.idle → IdleInput (input (t + n))) ∧
        (∀ k, k < 2 * sl.packet.len + 2 →
          input (t + sl.idle + k) = frameInput sl.packet k) ∧
        PacketsFramed input (t + sl.idle + (2 * sl.packet.len + 2)) rest := hf
    obtain ⟨hgap, hq0⟩ :=
      idle_steps_preserve_quiescent c startup input t wd wh hq sl.idle hf'.1
    obtain ⟨hd, hq'⟩ := packet_delivery c hc startup input (t + sl.idle) wd wh sl.packet hq0
      hpk.nonempty hpk.fits hpk.framed hf'.2.1
    exact And.intro hgap (And.intro hd
      (ih _ _ _ hq' (fun p hp => hv p (by simp [hp])) hf'.2.2))

/-- Mirrored EOF framing for arbitrary payload words: low 64 bits kept, bit 64 = EOF. -/
def mirrorEof (words : Nat → Nat) (len j : Nat) : Nat :=
  words j % pow2 64 + (if j + 1 = len then pow2 64 else 0)

theorem mirrorEof_framed (c : Config) (words : Nat → Nat) (ip len : Nat) :
    EofFramed c ⟨mirrorEof words len, len, ip⟩ := by
  apply Or.inr
  intro j _
  show (mirrorEof words len j / pow2 64 % 2 == 1) = (j + 1 == len)
  unfold mirrorEof
  rw [pow2_64]
  by_cases h : j + 1 = len
  · rw [if_pos h, beq_iff_eq.mpr h]
    apply beq_iff_eq.mpr
    omega
  · rw [if_neg h, beq_eq_false_iff_ne.mpr h]
    apply beq_eq_false_iff_ne.mpr
    omega

theorem mirrorEof_low (words : Nat → Nat) (len j : Nat) :
    mirrorEof words len j % pow2 64 = words j % pow2 64 := by
  unfold mirrorEof
  rw [pow2_64]
  by_cases h : j + 1 = len
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

/-- A one-packet stream: a serviced idle clock 0, then the packet frame. -/
def singlePacketInput (pk : Packet) : Nat → Input
  | 0 => Witnesses.serviceIdle
  | n + 1 => frameInput pk n

/-- Every legal configuration admits one-word packets, and capacity `2^d - 1` words. -/
theorem packet_domain_nonempty (c : Config) (hc : Supported c) :
    1 < dataCapacity c ∧ 1 ≤ dataCapacity c - 1 := by
  obtain ⟨hd, _, _, _⟩ := hc
  have h2 := dataCapacity_two c hd
  omega

/-- **Nonvacuity for the whole parameter domain.** For every legal configuration, every
startup choice, every payload word function, every IP and every length `1 ≤ len < 2^d`,
the explicit one-packet stream satisfies all operating conditions, and the packet is
delivered with the original low 64 payload bits. -/
theorem packet_contract_nonvacuous (c : Config) (hc : Supported c) (startup : Startup)
    (words : Nat → Nat) (ip len : Nat) (hlen : 1 ≤ len) (hcap : len < dataCapacity c) :
    EofFramed c ⟨mirrorEof words len, len, ip⟩ ∧
    PacketDelivered c startup (singlePacketInput ⟨mirrorEof words len, len, ip⟩) 1
      ⟨mirrorEof words len, len, ip⟩ ∧
    (∀ j, j < len → (outputAt c startup (singlePacketInput ⟨mirrorEof words len, len, ip⟩)
      (1 + len + 2 + j)).data = words j % pow2 64) := by
  have hd := (packet_delivery c hc startup (singlePacketInput ⟨mirrorEof words len, len, ip⟩)
    1 0 0 ⟨mirrorEof words len, len, ip⟩ (stream_start c startup _ rfl) hlen hcap
    (mirrorEof_framed c words ip len) (fun k _ => by
      show singlePacketInput _ (1 + k) = _
      rw [Nat.add_comm 1 k]
      rfl)).1
  refine ⟨mirrorEof_framed c words ip len, hd, ?_⟩
  intro j hj
  exact (hd.delivered j hj).data.trans (mirrorEof_low words len j)

/-- A one-packet stream with an arbitrary idle gap: a serviced idle clock 0, then `gap`
further serviced idle clocks, then the packet frame. -/
def gapPacketInput (gap : Nat) (pk : Packet) (n : Nat) : Input :=
  if n < gap + 1 then Witnesses.serviceIdle else frameInput pk (n - (gap + 1))

theorem gap_framed (gap : Nat) (pk : Packet) :
    PacketsFramed (gapPacketInput gap pk) 1 [⟨gap, pk⟩] := by
  show (∀ n, n < gap → IdleInput (gapPacketInput gap pk (1 + n))) ∧
    (∀ k, k < 2 * pk.len + 2 → gapPacketInput gap pk (1 + gap + k) = frameInput pk k) ∧ True
  refine ⟨fun n hn => ?_, fun k _ => ?_, trivial⟩
  · unfold gapPacketInput
    rw [if_pos (show 1 + n < gap + 1 by omega)]
    exact ⟨rfl, rfl⟩
  · unfold gapPacketInput
    rw [if_neg (show ¬ (1 + gap + k < gap + 1) by omega),
      show 1 + gap + k - (gap + 1) = k by omega]

/-- **Nonvacuity of the gapped stream contract.** For every legal configuration, every
startup choice, every idle gap `gap`, every payload word function, every IP and every
length `1 ≤ len < 2^d`, the explicit stream `gapPacketInput` meets the stream hypotheses of
`complete_contract` and is delivered, with invalid output on each of the `gap` idle clocks. -/
theorem stream_gap_nonvacuous (c : Config) (hc : Supported c) (startup : Startup)
    (gap : Nat) (words : Nat → Nat) (ip len : Nat) (hlen : 1 ≤ len)
    (hcap : len < dataCapacity c) :
    gapPacketInput gap ⟨mirrorEof words len, len, ip⟩ 0 = Witnesses.serviceIdle ∧
    PacketsFramed (gapPacketInput gap ⟨mirrorEof words len, len, ip⟩) 1
      [⟨gap, ⟨mirrorEof words len, len, ip⟩⟩] ∧
    StreamDelivered c startup (gapPacketInput gap ⟨mirrorEof words len, len, ip⟩) 1
      [⟨gap, ⟨mirrorEof words len, len, ip⟩⟩] := by
  have h0 : gapPacketInput gap ⟨mirrorEof words len, len, ip⟩ 0 = Witnesses.serviceIdle := by
    unfold gapPacketInput
    rw [if_pos (show 0 < gap + 1 by omega)]
  have hf := gap_framed gap ⟨mirrorEof words len, len, ip⟩
  refine ⟨h0, hf, stream_delivery c hc startup (gapPacketInput gap ⟨mirrorEof words len, len, ip⟩)
    [⟨gap, ⟨mirrorEof words len, len, ip⟩⟩] 1 0 0 (stream_start c startup _ h0) ?_ hf⟩
  intro sl hsl
  rw [List.mem_singleton] at hsl
  subst hsl
  exact ⟨hlen, hcap, mirrorEof_framed c words ip len⟩

/-- **Complete family contract.** For every legal configuration, startup choice and
input history: the exact independent cycle relation holds at every clock; both RAMs
equal the independently selected last accepted write for every prefix; and every
admissible drained packet stream that begins with a serviced idle clock, with any number
of further idle clocks before the first packet and between consecutive packets, is
delivered exactly once, in order, with input-clock origins, the EOF-sampled IP, invalid
output on every idle-gap clock and the explicit `len + 2` clock deadline. -/
theorem complete_contract (c : Config) (hc : Supported c) (startup : Startup)
    (input : Nat → Input) :
    (∀ n, CycleContract c n (stateAt c startup input n) (input n)
      (outputAt c startup input n) (stateAt c startup input (n + 1))) ∧
    (∀ n a, (stateAt c startup input n).dataMemory a =
      lastWrite a (dataEvents c startup input n)) ∧
    (∀ n a, (stateAt c startup input n).headerMemory a =
      lastWrite a (headerEvents c startup input n)) ∧
    (∀ ps : List ScheduledPacket, input 0 = Witnesses.serviceIdle →
      (∀ sl, sl ∈ ps → ValidPacket c sl.packet) → PacketsFramed input 1 ps →
      StreamDelivered c startup input 1 ps) :=
  ⟨run_satisfies c startup input, data_ram_provenance c startup input,
    header_ram_provenance c startup input,
    fun ps h0 hv hf => stream_delivery c hc startup input ps 1 0 0
      (stream_start c startup input h0) hv hf⟩

end Casper.PktBuf.Delivery

namespace Casper.PktBuf.Delivery
namespace Simulink
open Casper.Simulink

inductive InPin | payload | valid | ip | eof | discard | ack
inductive OutPin | data | valid | ip | eof | discard | overflow | empty | ackIn | status

def inputs (c : Config) : Ports :=
  ⟨InPin, fun
    | .payload => packed c.payloadWidth
    | .ip => unsignedTy c.headerWidth
    | _ => flagTy, false⟩

def outputs (c : Config) : Ports :=
  ⟨OutPin, fun
    | .data => packed 64
    | .ip => unsignedTy c.headerWidth
    | .status => unsignedTy 4
    | _ => flagTy, false⟩

def pins {c : Config} (x : Stream (inputs c)) (t : Nat) : Input :=
  let d := (x t).data
  ⟨(d .payload).toNat, d .valid == 1, (d .ip).toNat, d .eof == 1,
    d .discard == 1, d .ack == 1⟩

def frame (c : Config) (o : Output) : PortFrame (outputs c) :=
  ⟨fun
    | .data => BitVec.ofNat 64 o.data
    | .ip => BitVec.ofNat c.headerWidth o.ip
    | .valid => BitVec.ofBool o.valid
    | .eof => BitVec.ofBool o.eof
    | .discard => BitVec.ofBool o.discard
    | .overflow => BitVec.ofBool o.bufferOverflow
    | .empty => BitVec.ofBool o.bufferEmpty
    | .ackIn => BitVec.ofBool o.ackIn
    | .status => BitVec.ofNat 4 o.status, false⟩

def block (c : Config) (startup : Startup) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (outputAt c startup (pins x) t)⟩

theorem spec (c : Config) (hc : Supported c) (startup : Startup)
    (x : Stream (inputs c)) (t : Nat) :
    ∃ o, ((block c startup).run x t) = frame c o ∧
      CycleContract c t (stateAt c startup (pins x) t) (pins x t) o
        (stateAt c startup (pins x) (t + 1)) :=
  ⟨_, rfl, (complete_contract c hc startup (pins x)).1 t⟩

end Simulink
end Casper.PktBuf.Delivery
