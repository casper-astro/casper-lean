import CasperLean.Blocks.XengDescrambleGate
import CasperLean.Blocks.XengDescrambleData
import CasperLean.Blocks.XengDescrambleRead
import CasperLean.Blocks.XengDescrambleWrite

/-! A synchronous represented circuit for SID 411. The RAM observation is
explicitly partial on a read/write collision. Origin fields are ghost labels:
control, addressing and numerical computations never inspect them. -/
namespace CasperLean.Blocks.XengDescramble.Circuit

def mode (c : Config) : Data.Demux :=
  if c.demux = 1 then .one else if c.demux = 2 then .two
  else if c.demux = 4 then .four else .eight

theorem mode_factor (c : Config) (h : Resolved c) : (mode c).factor = c.demux := by
  rcases h.2.2.2.1 with h | h | h | h <;> simp [mode, h, Data.Demux.factor]

def narrowWidth (c : Config) : Nat := paddedWidth c * (mode c).lanes
abbrev Payload (c : Config) := Data.Components (inputWidth c)
abbrev Word (c : Config) := BitVec (narrowWidth c)

structure Tagged (c : Config) where
  inputClock : Option Nat
  payload : Payload c

def zeroTagged (c : Config) : Tagged c := ⟨none, fun _ => 0⟩
def tagInput (c : Config) (i : Input (Payload c)) (t : Nat) : Input (Tagged c) :=
  ⟨⟨some t, i.acc⟩, i.valid, i.sync, i.window⟩

def readConfig (c : Config) : Read.Config :=
  ⟨gap c, readStop c, readWidth c, gapWidth c⟩

inductive Origin where
  | outputInitial
  | initialImage (address : Nat)
  | written (writeClock : Nat) (inputClock : Option Nat)
      (wideAddress chunk : Nat) (conjugated : Bool)
  deriving DecidableEq, Repr

structure Cell (c : Config) where
  bits : Word c
  origin : Origin

abbrev Memory (c : Config) := Nat → Cell c

inductive RamObservation (c : Config) where
  | defined (cell : Cell c)
  | collision (readAddress writeAddress : Nat)
  | outOfRange (address : Nat)

structure Output (c : Config) where
  acc : RamObservation c
  valid : Bool
  sync : Bool

structure Request (c : Config) where
  enabled : Bool
  address : Nat
  conjugated : Bool
  data : Tagged c

def request (c : Config) (s : WriteState (Tagged c)) : Request c :=
  ⟨writeEnable s, writeAddress s, lastTriangle s, s.dataDelay2⟩

def chunk (c : Config) (address : Nat) : Fin (mode c).factor :=
  ⟨address % (mode c).factor, Nat.mod_lt _ (Data.factor_pos _)⟩

/-- Port A initialization is integer saturation of the literal [1:288],
truncated at physical depth and zero-padded thereafter. -/
def initialCell (c : Config) (address : Nat) : Cell c :=
  ⟨BitVec.ofNat (narrowWidth c)
    (if address < 288 then min (address + 1) (2 ^ narrowWidth c - 1) else 0),
    .initialImage address⟩

def storedCell (c : Config) (t : Nat) (r : Request c) (address : Nat) : Cell c :=
  ⟨Data.physicalChunk (paddedWidth c) (mode c) r.conjugated r.data.payload (chunk c address),
    .written t r.data.inputClock r.address (chunk c address).val r.conjugated⟩

def hits (c : Config) (r : Request c) (address : Nat) : Bool :=
  r.enabled && decide (address < memoryDepth c) &&
    decide (address / (mode c).factor = r.address)

def store (c : Config) (t : Nat) (r : Request c) (m : Memory c) : Memory c :=
  fun address => if hits c r address then storedCell c t r address else m address

def readMemory (c : Config) (r : Request c) (m : Memory c) (address : Nat) : RamObservation c :=
  if address < memoryDepth c then
    if hits c r address then .collision address r.address else .defined (m address)
  else .outOfRange address

structure State (c : Config) where
  write : WriteState (Tagged c)
  read : Read.State
  memory : Memory c
  pendingSync : Bool
  readArmed : Bool
  output : Output c

def initial (c : Config) : State c :=
  ⟨writeInit c (zeroTagged c), Read.initial, initialCell c, false, false,
    ⟨.defined ⟨0, .outputInitial⟩, false, false⟩⟩

/-- One physical edge: RAM A, valid_out and sync_out all have one-cycle
latency; RAM B stores the old two-cycle input pipeline. -/
def step (c : Config) (t : Nat) (s : State c) (i : Input (Payload c)) : State c where
  write := writeStep c s.write (tagInput c i t)
  read := Read.step (readConfig c) s.read (startRead s.write)
  memory := store c t (request c s.write) s.memory
  pendingSync := if startRead s.write then false else if i.sync then true else s.pendingSync
  readArmed := s.readArmed || s.output.sync
  output := ⟨readMemory c (request c s.write) s.memory s.read.element,
    Read.pulse (readConfig c) s.read && (s.readArmed || s.output.sync), startRead s.write && s.pendingSync⟩

def run (c : Config) (i : Nat → Input (Payload c)) : Nat → State c
  | 0 => initial c
  | t+1 => step c t (run c i t) (i t)

def writeTrace (c : Config) (i : Nat → Input (Payload c)) : Nat → WriteState (Tagged c) :=
  writeRun c (zeroTagged c) (fun t => tagInput c (i t) t)
def starts (c : Config) (i : Nat → Input (Payload c)) (t : Nat) : Bool :=
  startRead (writeTrace c i t)
def readTrace (c : Config) (i : Nat → Input (Payload c)) : Nat → Read.State :=
  Read.run (readConfig c) (starts c i)
def requests (c : Config) (i : Nat → Input (Payload c)) (t : Nat) : Request c :=
  request c (writeTrace c i t)

theorem write_projection (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    (run c i t).write = writeTrace c i t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step, writeTrace, writeRun, ih, writeTrace] at *

theorem read_projection (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    (run c i t).read = readTrace c i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, step, readTrace, Read.run, starts, write_projection, ih, readTrace]

theorem request_input_identity (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    (requests c i (t+2)).data.inputClock = some t ∧
    (requests c i (t+2)).data.payload = (i t).acc := by
  have h := write_two_cycle_payload c (zeroTagged c) (fun t => tagInput c (i t) t) t
  change ((writeRun c (zeroTagged c) (fun t => tagInput c (i t) t) (t+2)).dataDelay2).inputClock = some t ∧
    ((writeRun c (zeroTagged c) (fun t => tagInput c (i t) t) (t+2)).dataDelay2).payload = (i t).acc
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Independent event-history specification: look backward through prior clock
numbers, rather than execute RAM state updates. -/
def lastWrite (c : Config) (i : Nat → Input (Payload c)) (t address : Nat) : Option Nat :=
  (List.range t).reverse.find? (fun k => hits c (requests c i k) address)

def expectedCell (c : Config) (i : Nat → Input (Payload c)) (t address : Nat) : Cell c :=
  match lastWrite c i t address with
  | none => initialCell c address
  | some k => storedCell c k (requests c i k) address

theorem lastWrite_zero (c : Config) (i : Nat → Input (Payload c)) (a : Nat) :
    lastWrite c i 0 a = none := rfl

theorem lastWrite_succ (c : Config) (i : Nat → Input (Payload c)) (t a : Nat) :
    lastWrite c i (t+1) a =
      if hits c (requests c i t) a then some t else lastWrite c i t a := by
  simp [lastWrite, List.range_succ, List.reverse_append, List.find?]
  cases hits c (requests c i t) a <;> rfl

theorem memory_history (c : Config) (i : Nat → Input (Payload c)) (t a : Nat) :
    (run c i t).memory a = expectedCell c i t a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run, step, store, write_projection, expectedCell, lastWrite_succ, requests]
    split <;> simp_all [expectedCell, requests]

open Casper.XengDescrambleGate

def readArmed (c : Config) (i : Nat → Input (Payload c)) :=
  armed (starts c i) (fun k => (i k).sync)

theorem latch_projection (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    (run c i t).pendingSync = pending (starts c i) (fun k => (i k).sync) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, write_projection, ih, pending, starts]; rfl

theorem armed_projection (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    (run c i (t + 1)).readArmed = readArmed c i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((run c i (t+1)).readArmed ||
      (startRead (run c i t).write && (run c i t).pendingSync)) = _
    rw [ih, write_projection, latch_projection]
    rfl

/-- A public contract for all three outputs at every edge. The data clause
uses the independent latest-event specification, including initialization and
collisions even when valid_out is low. -/
structure OutputLaws (c : Config) (i : Nat → Input (Payload c)) (t : Nat)
    (pending : Bool) (o : Output c) : Prop where
  acc : o.acc =
    if (readTrace c i t).element < memoryDepth c then
      if hits c (requests c i t) (readTrace c i t).element then
        .collision (readTrace c i t).element (requests c i t).address
      else .defined (expectedCell c i t (readTrace c i t).element)
    else .outOfRange (readTrace c i t).element
  valid : o.valid =
    (decide (gap c ≤ (readTrace c i t).delay) && !(readTrace c i t).done && readArmed c i t)
  sync : o.sync = (starts c i t && pending)

theorem output_contract (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    OutputLaws c i t (run c i t).pendingSync (run c i (t+1)).output := by
  constructor
  · simp only [run, step, readMemory, write_projection, read_projection,
      memory_history, requests]
    rfl
  · rw [← armed_projection]
    change (Read.pulse (readConfig c) (run c i t).read && (run c i (t+1)).readArmed) = _
    rw [read_projection]
    rfl
  · simp [run, step, write_projection, starts]

theorem pre_sync_invalid (c : Config) (i : Nat → Input (Payload c)) (t : Nat)
    (quiet : ∀ k < t, (i k).sync = false) : (run c i t).output.valid = false := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [(output_contract c i t).valid, readArmed,
      (before_sync _ _ t (fun k hk => quiet k (by omega))).1, Bool.and_false]

/-- The pending-sync contract is an existential event interval: a sync since
the most recent start, with start taking priority at its own edge. -/
def PendingSince (starts syncs : Nat → Bool) (t : Nat) : Prop :=
  ∃ k, k < t ∧ syncs k = true ∧ ∀ j, k ≤ j → j < t → starts j = false

theorem pendingSince_succ (ss yy : Nat → Bool) (t : Nat) :
    PendingSince ss yy (t+1) ↔
      ss t = false ∧ (yy t = true ∨ PendingSince ss yy t) := by
  constructor
  · rintro ⟨k, hk, hy, hq⟩
    refine ⟨hq t (by omega) (by omega), ?_⟩
    by_cases hkt : k = t
    · subst k; exact Or.inl hy
    · exact Or.inr ⟨k, by omega, hy, fun j hj ht => hq j hj (by omega)⟩
  · rintro ⟨ht, hy | ⟨k, hk, hy, hq⟩⟩
    · refine ⟨t, by omega, hy, ?_⟩
      intro j hj hjt
      have he : j = t := by omega
      simpa only [he] using ht
    · refine ⟨k, by omega, hy, ?_⟩
      intro j hj hjt
      by_cases he : j = t
      · simpa [he] using ht
      · exact hq j hj (by omega)

theorem pending_history (c : Config) (i : Nat → Input (Payload c)) (t : Nat) :
    (run c i t).pendingSync = true ↔ PendingSince (starts c i) (fun k => (i k).sync) t := by
  induction t with
  | zero => simp [run, initial, PendingSince]
  | succ t ih =>
    rw [pendingSince_succ]
    simp only [run, step, write_projection]
    cases hs : startRead (writeTrace c i t) <;> cases hy : (i t).sync <;> simp_all [starts]

theorem simultaneous_sync_start (c : Config) (t : Nat) (s : State c) (i : Input (Payload c))
    (hs : startRead s.write = true) :
    (step c t s i).pendingSync = false ∧
    (step c t s i).output.sync = s.pendingSync := by simp [step, hs]

theorem memory_write_preserved (c : Config) (t : Nat) (r : Request c) (m : Memory c) (a : Nat)
    (h : hits c r a = false) : store c t r m a = m a := by simp [store, h]

theorem collision_still_writes (c : Config) (t : Nat) (r : Request c) (m : Memory c) (a : Nat)
    (ha : a < memoryDepth c) (hh : hits c r a = true) :
    readMemory c r m a = .collision a r.address ∧
    store c t r m a = storedCell c t r a := by simp [readMemory, store, ha, hh]

theorem lastWrite_after_quiet (c : Config) (i : Nat → Input (Payload c)) (w n a : Nat)
    (hw : hits c (requests c i w) a = true)
    (hq : ∀ j, j < n → hits c (requests c i (w+1+j)) a = false) :
    lastWrite c i (w+1+n) a = some w := by
  induction n with
  | zero => simp [lastWrite_succ, hw]
  | succ n ih =>
    have ht : w + 1 + (n+1) = (w+1+n)+1 := by omega
    rw [ht, lastWrite_succ, hq n (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun j hj => hq j (by omega))

/-- Input-side service condition: a concrete accepted memory write, no later
write to that address before the read edge, and no same-edge collision. -/
theorem stored_event_delivery (c : Config) (i : Nat → Input (Payload c)) (w n a : Nat)
    (hw : hits c (requests c i w) a = true)
    (hq : ∀ j, j ≤ n → hits c (requests c i (w+1+j)) a = false)
    (ha : (readTrace c i (w+1+n)).element = a)
    (hb : a < memoryDepth c) :
    (run c i (w+1+n+1)).output.acc = .defined (storedCell c w (requests c i w) a) := by
  have hl := lastWrite_after_quiet c i w n a hw (fun j hj => hq j (by omega))
  have ho := (output_contract c i (w+1+n)).acc
  simpa [ha, hb, hq n (Nat.le_refl _), expectedCell, hl] using ho

/-- Every stored physical component has the original lane identity and the
specified exact bit-vector arithmetic, independent of equality of payloads. -/
theorem stored_component (c : Config) (t : Nat) (r : Request c) (a : Nat)
    (lane : Fin (mode c).lanes) :
    ((storedCell c t r a).bits).extractLsb'
      (((mode c).lanes - 1 - lane.val) * paddedWidth c) (paddedWidth c) =
    (Data.selectConjugate r.conjugated r.data.payload
      (Data.readComponent (mode c) (chunk c a) lane)).signExtend (paddedWidth c) :=
  Data.physicalChunk_component _ _ _ _ _ _

theorem stored_origin (c : Config) (i : Nat → Input (Payload c)) (t a : Nat) :
    (storedCell c (t+2) (requests c i (t+2)) a).origin =
      .written (t+2) (some t) (requests c i (t+2)).address
        (chunk c a).val (requests c i (t+2)).conjugated := by
  simp [storedCell, (request_input_identity c i t).1]

/-- Arbitrarily long finite prefixes are consistent; no trace-length bound is
baked into run. -/
theorem prefix_consistency (c : Config) (i j : Nat → Input (Payload c)) (n : Nat)
    (h : ∀ k, k < n → i k = j k) : run c i n = run c j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, run, ih (fun k hk => h k (by omega)), h n (by omega)]

end CasperLean.Blocks.XengDescramble.Circuit

namespace CasperLean.Blocks.XengDescramble.Graph

/-- SID and endpoint strings are local to the containing system. A zero
child denotes a primitive. Parameter names and values are separated by =
and successive entries by semicolons, which cannot occur inside a value. -/
structure Node where
  sid : String
  name : String
  source : String
  settings : String
  child : Nat

abbrev Wire := String × String

def parameters (n : Node) := (n.settings.splitOn ";").filterMap fun item =>
  match item.splitOn "=" with
  | k::v::vs => some (k, String.intercalate "=" (v::vs))
  | _ => none

def children (nodes : List Node) : List (String × Nat) :=
  nodes.filterMap fun n => if n.child == 0 then none else some (n.sid,n.child)

/- Each equation below fixes the complete ordered inventory of a system.
The Python reader reconstructs the literals from the XML independently. -/

def nodes411 : List Node :=
  [⟨"412", "acc", "Inport", "", 0⟩,
   ⟨"413", "valid", "Inport", "Port=2", 0⟩,
   ⟨"414", "sync", "Inport", "Port=3", 0⟩,
   ⟨"415", "win_valid", "Inport", "Port=4", 0⟩,
   ⟨"416", "Constant2", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=0;gui_display_data_type=Fixed-point;arith_type=Boolean;n_bits=elements_bits + 1;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"417", "Constant3", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=0;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=n_bits_in/demux_factor;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"418", "Delay1", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"419", "Delay2", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"420", "Delay3", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"421", "Delay4", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"422", "Delay5", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=2;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"423", "Delay6", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=2;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"424", "Dual Port RAM", "xbsIndex_r4/Dual Port RAM", "Ports=[6, 2];MultithreadedSim=auto;depth=(num_elements+1)*demux_factor;initVector=[1:36*8];distributed_mem=Block RAM;init_a=0;init_b=0;rst_a=off;rst_b=off;en_a=off;en_b=off;latency=1;write_mode_A=No Read On Write;write_mode_B=No Read On Write;optimize=Area;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];dbl_ovrd=off;simulation_type=fast_sim;has_advanced_control=0;block_type=dpram;block_version=9.2.01", 0⟩,
   ⟨"425", "From1", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"426", "From10", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"427", "From2", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"428", "From3", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"429", "From4", "From", "CloseFcn=tagdialog Close;GotoTag=valid_out", 0⟩,
   ⟨"430", "From5", "From", "CloseFcn=tagdialog Close;GotoTag=valid_out", 0⟩,
   ⟨"431", "From6", "From", "CloseFcn=tagdialog Close;GotoTag=sync_in", 0⟩,
   ⟨"432", "From7", "From", "CloseFcn=tagdialog Close;GotoTag=sync_in", 0⟩,
   ⟨"433", "From8", "From", "CloseFcn=tagdialog Close;GotoTag=sync_in", 0⟩,
   ⟨"434", "Gateway Out1", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"435", "Gateway Out10", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"436", "Gateway Out11", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"437", "Gateway Out17", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"438", "Gateway Out19", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"439", "Gateway Out2", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"440", "Gateway Out20", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"441", "Gateway Out3", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"442", "Gateway Out4", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"443", "Gateway Out5", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"444", "Gateway Out6", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"445", "Gateway Out7", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"446", "Gateway Out8", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"447", "Gateway Out9", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"448", "Goto1", "Goto", "GotoTag=valid_out", 0⟩,
   ⟨"449", "Goto10", "Goto", "GotoTag=start_read", 0⟩,
   ⟨"450", "Goto2", "Goto", "GotoTag=sync_in", 0⟩,
   ⟨"451", "Logical", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=1;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=0;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"452", "Register", "xbsIndex_r4/Register", "Ports=[3, 1];MultithreadedSim=auto;init=0;rst=on;en=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=register;block_version=10.1.3", 0⟩,
   ⟨"453", "Scope1", "Scope", "Ports=[8];NumInputPorts=8", 0⟩,
   ⟨"454", "Scope6", "Scope", "Ports=[6];NumInputPorts=6", 0⟩,
   ⟨"455", "Terminator1", "Terminator", "", 0⟩,
   ⟨"456", "read_ctrl", "SubSystem", "Ports=[1, 2];RequestExecContextInheritance=off", 456⟩,
   ⟨"478", "write_ctrl", "SubSystem", "Ports=[4, 4];RequestExecContextInheritance=off", 478⟩,
   ⟨"588", "x_cast", "SubSystem", "Ports=[1, 1];RequestExecContextInheritance=off;n_bits_in=n_bits_xeng_out;n_bits_out=n_bits_in/8;fix_pnt_pos=(n_bits-1)*2;demux_factor=demux_factor", 588⟩,
   ⟨"1148", "ReadArmed", "xbsIndex_r4/Register", "Ports=[2, 1];MultithreadedSim=auto;init=0;rst=off;en=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=register;block_version=10.1.3", 0⟩,
   ⟨"1149", "ValidGate", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=0;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"624", "acc_out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"625", "valid_out", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"626", "sync_out", "Outport", "Port=3;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes411_exact : nodes411 =
  [⟨"412", "acc", "Inport", "", 0⟩,
   ⟨"413", "valid", "Inport", "Port=2", 0⟩,
   ⟨"414", "sync", "Inport", "Port=3", 0⟩,
   ⟨"415", "win_valid", "Inport", "Port=4", 0⟩,
   ⟨"416", "Constant2", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=0;gui_display_data_type=Fixed-point;arith_type=Boolean;n_bits=elements_bits + 1;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"417", "Constant3", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=0;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=n_bits_in/demux_factor;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"418", "Delay1", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"419", "Delay2", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"420", "Delay3", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"421", "Delay4", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"422", "Delay5", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=2;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"423", "Delay6", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=2;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=9.2.01", 0⟩,
   ⟨"424", "Dual Port RAM", "xbsIndex_r4/Dual Port RAM", "Ports=[6, 2];MultithreadedSim=auto;depth=(num_elements+1)*demux_factor;initVector=[1:36*8];distributed_mem=Block RAM;init_a=0;init_b=0;rst_a=off;rst_b=off;en_a=off;en_b=off;latency=1;write_mode_A=No Read On Write;write_mode_B=No Read On Write;optimize=Area;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];dbl_ovrd=off;simulation_type=fast_sim;has_advanced_control=0;block_type=dpram;block_version=9.2.01", 0⟩,
   ⟨"425", "From1", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"426", "From10", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"427", "From2", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"428", "From3", "From", "CloseFcn=tagdialog Close;GotoTag=start_read", 0⟩,
   ⟨"429", "From4", "From", "CloseFcn=tagdialog Close;GotoTag=valid_out", 0⟩,
   ⟨"430", "From5", "From", "CloseFcn=tagdialog Close;GotoTag=valid_out", 0⟩,
   ⟨"431", "From6", "From", "CloseFcn=tagdialog Close;GotoTag=sync_in", 0⟩,
   ⟨"432", "From7", "From", "CloseFcn=tagdialog Close;GotoTag=sync_in", 0⟩,
   ⟨"433", "From8", "From", "CloseFcn=tagdialog Close;GotoTag=sync_in", 0⟩,
   ⟨"434", "Gateway Out1", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"435", "Gateway Out10", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"436", "Gateway Out11", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"437", "Gateway Out17", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"438", "Gateway Out19", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"439", "Gateway Out2", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"440", "Gateway Out20", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"441", "Gateway Out3", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"442", "Gateway Out4", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"443", "Gateway Out5", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"444", "Gateway Out6", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"445", "Gateway Out7", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"446", "Gateway Out8", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"447", "Gateway Out9", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"448", "Goto1", "Goto", "GotoTag=valid_out", 0⟩,
   ⟨"449", "Goto10", "Goto", "GotoTag=start_read", 0⟩,
   ⟨"450", "Goto2", "Goto", "GotoTag=sync_in", 0⟩,
   ⟨"451", "Logical", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=1;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=0;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"452", "Register", "xbsIndex_r4/Register", "Ports=[3, 1];MultithreadedSim=auto;init=0;rst=on;en=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=register;block_version=10.1.3", 0⟩,
   ⟨"453", "Scope1", "Scope", "Ports=[8];NumInputPorts=8", 0⟩,
   ⟨"454", "Scope6", "Scope", "Ports=[6];NumInputPorts=6", 0⟩,
   ⟨"455", "Terminator1", "Terminator", "", 0⟩,
   ⟨"456", "read_ctrl", "SubSystem", "Ports=[1, 2];RequestExecContextInheritance=off", 456⟩,
   ⟨"478", "write_ctrl", "SubSystem", "Ports=[4, 4];RequestExecContextInheritance=off", 478⟩,
   ⟨"588", "x_cast", "SubSystem", "Ports=[1, 1];RequestExecContextInheritance=off;n_bits_in=n_bits_xeng_out;n_bits_out=n_bits_in/8;fix_pnt_pos=(n_bits-1)*2;demux_factor=demux_factor", 588⟩,
   ⟨"1148", "ReadArmed", "xbsIndex_r4/Register", "Ports=[2, 1];MultithreadedSim=auto;init=0;rst=off;en=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=register;block_version=10.1.3", 0⟩,
   ⟨"1149", "ValidGate", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=0;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"624", "acc_out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"625", "valid_out", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"626", "sync_out", "Outport", "Port=3;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires411 : List Wire :=
  [("436#out:1", "453#in:8"),
   ("413#out:1", "478#in:3"),
   ("413#out:1", "423#in:1"),
   ("414#out:1", "478#in:1"),
   ("414#out:1", "450#in:1"),
   ("478#out:2", "436#in:1"),
   ("478#out:2", "424#in:4"),
   ("456#out:1", "424#in:1"),
   ("456#out:1", "419#in:1"),
   ("456#out:1", "447#in:1"),
   ("424#out:1", "624#in:1"),
   ("424#out:1", "434#in:1"),
   ("418#out:1", "1149#in:1"),
   ("1148#out:1", "1149#in:2"),
   ("1149#out:1", "625#in:1"),
   ("1149#out:1", "439#in:1"),
   ("416#out:1", "424#in:3"),
   ("478#out:4", "435#in:1"),
   ("478#out:4", "424#in:6"),
   ("478#out:4", "420#in:1"),
   ("417#out:1", "424#in:2"),
   ("478#out:3", "588#in:1"),
   ("412#out:1", "478#in:2"),
   ("424#out:2", "455#in:1"),
   ("440#out:1", "454#in:3"),
   ("438#out:1", "454#in:2"),
   ("437#out:1", "454#in:1"),
   ("434#out:1", "454#in:4"),
   ("439#out:1", "454#in:5"),
   ("441#out:1", "454#in:6"),
   ("446#out:1", "453#in:3"),
   ("444#out:1", "453#in:2"),
   ("443#out:1", "453#in:1"),
   ("442#out:1", "453#in:4"),
   ("445#out:1", "453#in:5"),
   ("447#out:1", "453#in:6"),
   ("435#out:1", "453#in:7"),
   ("419#out:1", "440#in:1"),
   ("420#out:1", "438#in:1"),
   ("421#out:1", "437#in:1"),
   ("451#out:1", "626#in:1"),
   ("451#out:1", "441#in:1"),
   ("451#out:1", "1148#in:1"),
   ("451#out:1", "1148#in:2"),
   ("452#out:1", "451#in:2"),
   ("415#out:1", "478#in:4"),
   ("415#out:1", "422#in:1"),
   ("478#out:1", "449#in:1"),
   ("426#out:1", "456#in:1"),
   ("425#out:1", "451#in:1"),
   ("427#out:1", "452#in:2"),
   ("428#out:1", "442#in:1"),
   ("456#out:2", "448#in:1"),
   ("429#out:1", "418#in:1"),
   ("430#out:1", "445#in:1"),
   ("431#out:1", "443#in:1"),
   ("432#out:1", "452#in:1"),
   ("433#out:1", "452#in:3"),
   ("422#out:1", "446#in:1"),
   ("423#out:1", "444#in:1"),
   ("588#out:1", "424#in:5"),
   ("588#out:1", "421#in:1")]

theorem wires411_exact : wires411 =
  [("436#out:1", "453#in:8"),
   ("413#out:1", "478#in:3"),
   ("413#out:1", "423#in:1"),
   ("414#out:1", "478#in:1"),
   ("414#out:1", "450#in:1"),
   ("478#out:2", "436#in:1"),
   ("478#out:2", "424#in:4"),
   ("456#out:1", "424#in:1"),
   ("456#out:1", "419#in:1"),
   ("456#out:1", "447#in:1"),
   ("424#out:1", "624#in:1"),
   ("424#out:1", "434#in:1"),
   ("418#out:1", "1149#in:1"),
   ("1148#out:1", "1149#in:2"),
   ("1149#out:1", "625#in:1"),
   ("1149#out:1", "439#in:1"),
   ("416#out:1", "424#in:3"),
   ("478#out:4", "435#in:1"),
   ("478#out:4", "424#in:6"),
   ("478#out:4", "420#in:1"),
   ("417#out:1", "424#in:2"),
   ("478#out:3", "588#in:1"),
   ("412#out:1", "478#in:2"),
   ("424#out:2", "455#in:1"),
   ("440#out:1", "454#in:3"),
   ("438#out:1", "454#in:2"),
   ("437#out:1", "454#in:1"),
   ("434#out:1", "454#in:4"),
   ("439#out:1", "454#in:5"),
   ("441#out:1", "454#in:6"),
   ("446#out:1", "453#in:3"),
   ("444#out:1", "453#in:2"),
   ("443#out:1", "453#in:1"),
   ("442#out:1", "453#in:4"),
   ("445#out:1", "453#in:5"),
   ("447#out:1", "453#in:6"),
   ("435#out:1", "453#in:7"),
   ("419#out:1", "440#in:1"),
   ("420#out:1", "438#in:1"),
   ("421#out:1", "437#in:1"),
   ("451#out:1", "626#in:1"),
   ("451#out:1", "441#in:1"),
   ("451#out:1", "1148#in:1"),
   ("451#out:1", "1148#in:2"),
   ("452#out:1", "451#in:2"),
   ("415#out:1", "478#in:4"),
   ("415#out:1", "422#in:1"),
   ("478#out:1", "449#in:1"),
   ("426#out:1", "456#in:1"),
   ("425#out:1", "451#in:1"),
   ("427#out:1", "452#in:2"),
   ("428#out:1", "442#in:1"),
   ("456#out:2", "448#in:1"),
   ("429#out:1", "418#in:1"),
   ("430#out:1", "445#in:1"),
   ("431#out:1", "443#in:1"),
   ("432#out:1", "452#in:1"),
   ("433#out:1", "452#in:3"),
   ("422#out:1", "446#in:1"),
   ("423#out:1", "444#in:1"),
   ("588#out:1", "424#in:5"),
   ("588#out:1", "421#in:1")] := rfl

theorem links411_exact : children nodes411 = [("456", 456),
   ("478", 478),
   ("588", 588)] := rfl

def nodes456 : List Node :=
  [⟨"457", "start", "Inport", "", 0⟩,
   ⟨"458", "Constant1", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=ship_el_cnt;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=ceil(log2(ship_el_cnt+1));bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01;sg_list_contents=\x7b'table'=>\x7b'carry'=>'popup(0|1|CIN|~SIGN(P or PCIN)|~SIGN(A*B or A:B)|~SIGND(A*B or A:B))','inp1'=>'popup(0|P|A:B|A*B|C|P+C|A:B+C)','inp2'=>'popup(0|PCIN|P|C|PCIN>>17|P>>17)','opselect'=>'popup(C + A*B|PCIN + A*B|P + A*B|A * B|C + A:B|C - A:B|C|Custom)','userSelections'=>\x7b'carry'=>'CIN','inp1'=>'P','inp2'=>'PCIN>>17','opselect'=>'C'}}}", 0⟩,
   ⟨"459", "Constant2", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=ship_el_del;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=ship_el_del_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01;sg_list_contents=\x7b'table'=>\x7b'carry'=>'popup(0|1|CIN|~SIGN(P or PCIN)|~SIGN(A*B or A:B)|~SIGND(A*B or A:B))','inp1'=>'popup(0|P|A:B|A*B|C|P+C|A:B+C)','inp2'=>'popup(0|PCIN|P|C|PCIN>>17|P>>17)','opselect'=>'popup(C + A*B|PCIN + A*B|P + A*B|A * B|C + A:B|C - A:B|C|Custom)','userSelections'=>\x7b'carry'=>'CIN','inp1'=>'P','inp2'=>'PCIN>>17','opselect'=>'C'}}}", 0⟩,
   ⟨"460", "Gateway Out1", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"461", "Gateway Out2", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"462", "Gateway Out4", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"463", "Gateway Out5", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"464", "Gateway Out6", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"465", "Gateway Out7", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"466", "Gateway Out8", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"467", "Inverter3", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"468", "Logical1", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"469", "Logical7", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=OR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"470", "Register", "xbsIndex_r4/Register", "Ports=[3, 1];MultithreadedSim=auto;init=0;rst=on;en=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=register;block_version=10.1.3", 0⟩,
   ⟨"471", "Relational1", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a<=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"472", "Relational3", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a<=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"473", "Scope1", "Scope", "Ports=[7];NumInputPorts=7", 0⟩,
   ⟨"474", "element", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Free Running;cnt_to=demux_factor*num_elements+1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ceil(log2(ship_el_cnt+1));bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"475", "ship_element_delay", "xbsIndex_r4/Counter", "Ports=[1, 1];MultithreadedSim=auto;cnt_type=Free Running;cnt_to=1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ship_el_del_bits;bin_pt=0;load_pin=off;rst=on;en=off;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"476", "read_addr", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"477", "enable", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes456_exact : nodes456 =
  [⟨"457", "start", "Inport", "", 0⟩,
   ⟨"458", "Constant1", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=ship_el_cnt;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=ceil(log2(ship_el_cnt+1));bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01;sg_list_contents=\x7b'table'=>\x7b'carry'=>'popup(0|1|CIN|~SIGN(P or PCIN)|~SIGN(A*B or A:B)|~SIGND(A*B or A:B))','inp1'=>'popup(0|P|A:B|A*B|C|P+C|A:B+C)','inp2'=>'popup(0|PCIN|P|C|PCIN>>17|P>>17)','opselect'=>'popup(C + A*B|PCIN + A*B|P + A*B|A * B|C + A:B|C - A:B|C|Custom)','userSelections'=>\x7b'carry'=>'CIN','inp1'=>'P','inp2'=>'PCIN>>17','opselect'=>'C'}}}", 0⟩,
   ⟨"459", "Constant2", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=ship_el_del;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=ship_el_del_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01;sg_list_contents=\x7b'table'=>\x7b'carry'=>'popup(0|1|CIN|~SIGN(P or PCIN)|~SIGN(A*B or A:B)|~SIGND(A*B or A:B))','inp1'=>'popup(0|P|A:B|A*B|C|P+C|A:B+C)','inp2'=>'popup(0|PCIN|P|C|PCIN>>17|P>>17)','opselect'=>'popup(C + A*B|PCIN + A*B|P + A*B|A * B|C + A:B|C - A:B|C|Custom)','userSelections'=>\x7b'carry'=>'CIN','inp1'=>'P','inp2'=>'PCIN>>17','opselect'=>'C'}}}", 0⟩,
   ⟨"460", "Gateway Out1", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"461", "Gateway Out2", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"462", "Gateway Out4", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"463", "Gateway Out5", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"464", "Gateway Out6", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"465", "Gateway Out7", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"466", "Gateway Out8", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"467", "Inverter3", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"468", "Logical1", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"469", "Logical7", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=OR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"470", "Register", "xbsIndex_r4/Register", "Ports=[3, 1];MultithreadedSim=auto;init=0;rst=on;en=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=register;block_version=10.1.3", 0⟩,
   ⟨"471", "Relational1", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a<=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"472", "Relational3", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a<=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"473", "Scope1", "Scope", "Ports=[7];NumInputPorts=7", 0⟩,
   ⟨"474", "element", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Free Running;cnt_to=demux_factor*num_elements+1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ceil(log2(ship_el_cnt+1));bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"475", "ship_element_delay", "xbsIndex_r4/Counter", "Ports=[1, 1];MultithreadedSim=auto;cnt_type=Free Running;cnt_to=1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ship_el_del_bits;bin_pt=0;load_pin=off;rst=on;en=off;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"476", "read_addr", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"477", "enable", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires456 : List Wire :=
  [("457#out:1", "469#in:1"),
   ("457#out:1", "463#in:1"),
   ("457#out:1", "474#in:1"),
   ("457#out:1", "470#in:2"),
   ("474#out:1", "465#in:1"),
   ("474#out:1", "472#in:2"),
   ("474#out:1", "476#in:1"),
   ("474#out:1", "461#in:1"),
   ("458#out:1", "472#in:1"),
   ("459#out:1", "471#in:1"),
   ("475#out:1", "471#in:2"),
   ("475#out:1", "464#in:1"),
   ("469#out:1", "475#in:1"),
   ("471#out:1", "466#in:1"),
   ("471#out:1", "469#in:2"),
   ("471#out:1", "468#in:1"),
   ("465#out:1", "473#in:5"),
   ("462#out:1", "473#in:4"),
   ("463#out:1", "473#in:1"),
   ("464#out:1", "473#in:2"),
   ("466#out:1", "473#in:3"),
   ("460#out:1", "473#in:6"),
   ("461#out:1", "473#in:7"),
   ("468#out:1", "462#in:1"),
   ("468#out:1", "477#in:1"),
   ("468#out:1", "460#in:1"),
   ("468#out:1", "474#in:2"),
   ("470#out:1", "467#in:1"),
   ("467#out:1", "468#in:2"),
   ("472#out:1", "470#in:1"),
   ("472#out:1", "470#in:3")]

theorem wires456_exact : wires456 =
  [("457#out:1", "469#in:1"),
   ("457#out:1", "463#in:1"),
   ("457#out:1", "474#in:1"),
   ("457#out:1", "470#in:2"),
   ("474#out:1", "465#in:1"),
   ("474#out:1", "472#in:2"),
   ("474#out:1", "476#in:1"),
   ("474#out:1", "461#in:1"),
   ("458#out:1", "472#in:1"),
   ("459#out:1", "471#in:1"),
   ("475#out:1", "471#in:2"),
   ("475#out:1", "464#in:1"),
   ("469#out:1", "475#in:1"),
   ("471#out:1", "466#in:1"),
   ("471#out:1", "469#in:2"),
   ("471#out:1", "468#in:1"),
   ("465#out:1", "473#in:5"),
   ("462#out:1", "473#in:4"),
   ("463#out:1", "473#in:1"),
   ("464#out:1", "473#in:2"),
   ("466#out:1", "473#in:3"),
   ("460#out:1", "473#in:6"),
   ("461#out:1", "473#in:7"),
   ("468#out:1", "462#in:1"),
   ("468#out:1", "477#in:1"),
   ("468#out:1", "460#in:1"),
   ("468#out:1", "474#in:2"),
   ("470#out:1", "467#in:1"),
   ("467#out:1", "468#in:2"),
   ("472#out:1", "470#in:1"),
   ("472#out:1", "470#in:3")] := rfl

theorem links456_exact : children nodes456 = [] := rfl

def nodes478 : List Node :=
  [⟨"479", "sync", "Inport", "", 0⟩,
   ⟨"480", "data_in", "Inport", "Port=2", 0⟩,
   ⟨"481", "xeng_valid", "Inport", "Port=3", 0⟩,
   ⟨"482", "window_valid", "Inport", "Port=4", 0⟩,
   ⟨"483", "AddSub", "xbsIndex_r4/AddSub", "Ports=[2, 1];MultithreadedSim=auto;mode=Subtraction;use_carryin=off;use_carryout=off;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;quantization=Truncate;overflow=Wrap;use_behavioral_HDL=on;hw_selection=Fabric;pipelined=off;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=addsub;block_version=9.2.01", 0⟩,
   ⟨"484", "Constant", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=num_taps-1;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"485", "Constant3", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=ceil(num_validins*3/4);gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=validin_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"486", "Constant5", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=0;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"487", "Constant7", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=num_taps-1;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"488", "Convert", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits+1;bin_pt=0;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=convert;block_version=9.2.01", 0⟩,
   ⟨"489", "Counter2", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_elements-1;operation=Up;start_count=pivot_pnt;cnt_by_val=1;arith_type=Unsigned;n_bits=ceil(log2(num_elements));bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"490", "Counter3", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=pivot_pnt-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ceil(log2(num_elements));bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"491", "Delay", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"492", "Delay1", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"493", "Delay2", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"494", "Delay3", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"495", "Delay4", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"496", "Delay5", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"497", "Delay6", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"498", "From1", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"499", "From10", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"500", "From11", "From", "CloseFcn=tagdialog Close;GotoTag=rst", 0⟩,
   ⟨"501", "From12", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"502", "From13", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"503", "From14", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"504", "From15", "From", "CloseFcn=tagdialog Close;GotoTag=blank_it", 0⟩,
   ⟨"505", "From16", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"506", "From17", "From", "CloseFcn=tagdialog Close;GotoTag=blank_it", 0⟩,
   ⟨"507", "From18", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"508", "From19", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"509", "From2", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"510", "From20", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"511", "From21", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"512", "From22", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"513", "From23", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"514", "From24", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"515", "From25", "From", "CloseFcn=tagdialog Close;GotoTag=data_in", 0⟩,
   ⟨"516", "From3", "From", "CloseFcn=tagdialog Close;GotoTag=rst", 0⟩,
   ⟨"517", "From4", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"518", "From5", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"519", "From6", "From", "CloseFcn=tagdialog Close;GotoTag=pos_cnt", 0⟩,
   ⟨"520", "From7", "From", "CloseFcn=tagdialog Close;GotoTag=blank_it", 0⟩,
   ⟨"521", "From8", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"522", "From9", "From", "CloseFcn=tagdialog Close;GotoTag=rst", 0⟩,
   ⟨"523", "Gateway Out1", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"524", "Gateway Out2", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"525", "Gateway Out3", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"526", "Gateway Out4", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"527", "Gateway Out5", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"528", "Gateway Out6", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"529", "Gateway Out7", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"530", "Gateway Out8", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"531", "Goto1", "Goto", "GotoTag=blank_it", 0⟩,
   ⟨"532", "Goto2", "Goto", "GotoTag=rst_in", 0⟩,
   ⟨"533", "Goto3", "Goto", "GotoTag=pos_cnt", 0⟩,
   ⟨"534", "Goto4", "Goto", "GotoTag=last_triangle", 0⟩,
   ⟨"535", "Goto5", "Goto", "GotoTag=valid_in", 0⟩,
   ⟨"536", "Goto6", "Goto", "GotoTag=data_in", 0⟩,
   ⟨"537", "Goto7", "Goto", "GotoTag=valid", 0⟩,
   ⟨"538", "Goto8", "Goto", "GotoTag=rst", 0⟩,
   ⟨"539", "Inverter", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"540", "Inverter1", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"541", "Inverter2", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"542", "Inverter3", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"543", "Logical", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"544", "Logical1", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=OR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"545", "Logical2", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"546", "Logical3", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"547", "Logical4", "xbsIndex_r4/Logical", "Ports=[3, 1];MultithreadedSim=auto;logical_function=AND;inputs=3;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"548", "Logical5", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"549", "Logical6", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=OR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"550", "Logical7", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"551", "Mux", "xbsIndex_r4/Mux", "Ports=[3, 1];MultithreadedSim=auto;inputs=2;en=off;latency=0;precision=Full;arith_type=Signed  (2's comp);n_bits=8;bin_pt=2;quantization=Truncate;overflow=Wrap;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=mux;block_version=9.2.01", 0⟩,
   ⟨"552", "Relational", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"553", "Relational1", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a>=b;op_type=Bool;en=off;latency=1;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"554", "Relational3", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a=b;op_type=Bool;en=off;latency=1;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"555", "Relational4", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a=b;op_type=Bool;en=off;latency=1;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"556", "element_number", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_validins-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=validin_bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"557", "line_number", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_ants-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ant_bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"558", "negate1", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"559", "negate2", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"560", "negate3", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"561", "negate4", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"809", "negedge_delay", "casper_library_misc/negedge_delay", "Ports=[1, 1];RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;pulse_len=ceil(num_ants/2)*acc_len", 77⟩,
   ⟨"563", "posedge", "casper_library_misc/edge_detect", "Ports=[1, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_563;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;edge=Rising;polarity=Active High;x_in=[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4];y_in=[-1 -1  1  1  1  1  1  1  1  1];x_out=[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1];y_out=[-1 -1  1  1 -1 -1 -1 -1 -1 -1]", 56⟩,
   ⟨"564", "posedge1", "casper_library_misc/edge_detect", "Ports=[1, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_564;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;edge=Rising;polarity=Active High;x_in=[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4];y_in=[-1 -1  1  1  1  1  1  1  1  1];x_out=[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1];y_out=[-1 -1  1  1 -1 -1 -1 -1 -1 -1]", 56⟩,
   ⟨"565", "remux", "xbsIndex_r4/Concat", "Ports=[4, 1];MultithreadedSim=auto;num_inputs=4;dbl_ovrd=off;has_advanced_control=0;block_type=concat;block_version=11.4", 0⟩,
   ⟨"566", "repack1", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_566;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"567", "repack2", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_567;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"568", "repack3", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_568;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"569", "repack4", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_569;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"570", "sel_conj", "xbsIndex_r4/Mux", "Ports=[3, 1];MultithreadedSim=auto;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=14;quantization=Truncate;overflow=Wrap;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=mux;block_version=10.1.3;sg_list_contents=\x7b'table'=>\x7b'inputs'=>'popup(2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32)','userSelections'=>\x7b'inputs'=>'2'}}}", 0⟩,
   ⟨"571", "slice1", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=2*n_bits_xeng_out*3;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"572", "slice2", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=4*n_bits_xeng_out;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"573", "slice3", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=2*n_bits_xeng_out;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"574", "slice4", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=0;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"575", "tap_number", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_taps-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"576", "unpack1", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_576;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"577", "unpack2", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_577;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"578", "unpack3", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_578;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"579", "unpack4", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_579;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"580", "wr_ctl_debug", "Scope", "Ports=[8];NumInputPorts=8", 0⟩,
   ⟨"581", "start_readout", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"582", "write_addr", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"583", "data_out", "Outport", "Port=3;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"584", "enable", "Outport", "Port=4;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes478_exact : nodes478 =
  [⟨"479", "sync", "Inport", "", 0⟩,
   ⟨"480", "data_in", "Inport", "Port=2", 0⟩,
   ⟨"481", "xeng_valid", "Inport", "Port=3", 0⟩,
   ⟨"482", "window_valid", "Inport", "Port=4", 0⟩,
   ⟨"483", "AddSub", "xbsIndex_r4/AddSub", "Ports=[2, 1];MultithreadedSim=auto;mode=Subtraction;use_carryin=off;use_carryout=off;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;quantization=Truncate;overflow=Wrap;use_behavioral_HDL=on;hw_selection=Fabric;pipelined=off;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=addsub;block_version=9.2.01", 0⟩,
   ⟨"484", "Constant", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=num_taps-1;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"485", "Constant3", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=ceil(num_validins*3/4);gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=validin_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"486", "Constant5", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=0;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"487", "Constant7", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=num_taps-1;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=on;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.2.01", 0⟩,
   ⟨"488", "Convert", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=taps_bits+1;bin_pt=0;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=convert;block_version=9.2.01", 0⟩,
   ⟨"489", "Counter2", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_elements-1;operation=Up;start_count=pivot_pnt;cnt_by_val=1;arith_type=Unsigned;n_bits=ceil(log2(num_elements));bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"490", "Counter3", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=pivot_pnt-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ceil(log2(num_elements));bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"491", "Delay", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"492", "Delay1", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"493", "Delay2", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"494", "Delay3", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"495", "Delay4", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"496", "Delay5", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"497", "Delay6", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"498", "From1", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"499", "From10", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"500", "From11", "From", "CloseFcn=tagdialog Close;GotoTag=rst", 0⟩,
   ⟨"501", "From12", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"502", "From13", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"503", "From14", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"504", "From15", "From", "CloseFcn=tagdialog Close;GotoTag=blank_it", 0⟩,
   ⟨"505", "From16", "From", "CloseFcn=tagdialog Close;GotoTag=valid", 0⟩,
   ⟨"506", "From17", "From", "CloseFcn=tagdialog Close;GotoTag=blank_it", 0⟩,
   ⟨"507", "From18", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"508", "From19", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"509", "From2", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"510", "From20", "From", "CloseFcn=tagdialog Close;GotoTag=rst_in", 0⟩,
   ⟨"511", "From21", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"512", "From22", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"513", "From23", "From", "CloseFcn=tagdialog Close;GotoTag=valid_in", 0⟩,
   ⟨"514", "From24", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"515", "From25", "From", "CloseFcn=tagdialog Close;GotoTag=data_in", 0⟩,
   ⟨"516", "From3", "From", "CloseFcn=tagdialog Close;GotoTag=rst", 0⟩,
   ⟨"517", "From4", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"518", "From5", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"519", "From6", "From", "CloseFcn=tagdialog Close;GotoTag=pos_cnt", 0⟩,
   ⟨"520", "From7", "From", "CloseFcn=tagdialog Close;GotoTag=blank_it", 0⟩,
   ⟨"521", "From8", "From", "CloseFcn=tagdialog Close;GotoTag=last_triangle", 0⟩,
   ⟨"522", "From9", "From", "CloseFcn=tagdialog Close;GotoTag=rst", 0⟩,
   ⟨"523", "Gateway Out1", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"524", "Gateway Out2", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"525", "Gateway Out3", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"526", "Gateway Out4", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"527", "Gateway Out5", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"528", "Gateway Out6", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"529", "Gateway Out7", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"530", "Gateway Out8", "xbsIndex_r4/Gateway Out", "Ports=[1, 1];MultithreadedSim=auto;inherit_from_input=off;hdl_port=off;rows=1;columns=1;UseAsDAC=off;DACChannel='1';interface=None;automatic_assignment=on;address_offset=hex2dec('00');intf_name='';intf_description='';timing_constraint=None;locs_specified=off;LOCs=\x7b};io_standard=\x7b};xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=gatewayout;block_version=10.1.3", 0⟩,
   ⟨"531", "Goto1", "Goto", "GotoTag=blank_it", 0⟩,
   ⟨"532", "Goto2", "Goto", "GotoTag=rst_in", 0⟩,
   ⟨"533", "Goto3", "Goto", "GotoTag=pos_cnt", 0⟩,
   ⟨"534", "Goto4", "Goto", "GotoTag=last_triangle", 0⟩,
   ⟨"535", "Goto5", "Goto", "GotoTag=valid_in", 0⟩,
   ⟨"536", "Goto6", "Goto", "GotoTag=data_in", 0⟩,
   ⟨"537", "Goto7", "Goto", "GotoTag=valid", 0⟩,
   ⟨"538", "Goto8", "Goto", "GotoTag=rst", 0⟩,
   ⟨"539", "Inverter", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"540", "Inverter1", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"541", "Inverter2", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"542", "Inverter3", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=9.2.01", 0⟩,
   ⟨"543", "Logical", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"544", "Logical1", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=OR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"545", "Logical2", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"546", "Logical3", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"547", "Logical4", "xbsIndex_r4/Logical", "Ports=[3, 1];MultithreadedSim=auto;logical_function=AND;inputs=3;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"548", "Logical5", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"549", "Logical6", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=OR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"550", "Logical7", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=AND;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=9.2.01", 0⟩,
   ⟨"551", "Mux", "xbsIndex_r4/Mux", "Ports=[3, 1];MultithreadedSim=auto;inputs=2;en=off;latency=0;precision=Full;arith_type=Signed  (2's comp);n_bits=8;bin_pt=2;quantization=Truncate;overflow=Wrap;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=mux;block_version=9.2.01", 0⟩,
   ⟨"552", "Relational", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"553", "Relational1", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a>=b;op_type=Bool;en=off;latency=1;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"554", "Relational3", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a=b;op_type=Bool;en=off;latency=1;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"555", "Relational4", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a=b;op_type=Bool;en=off;latency=1;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.2.01", 0⟩,
   ⟨"556", "element_number", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_validins-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=validin_bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"557", "line_number", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_ants-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=ant_bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"558", "negate1", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"559", "negate2", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"560", "negate3", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"561", "negate4", "xbsIndex_r4/Negate", "Ports=[1, 1];MultithreadedSim=auto;precision=User Defined;arith_type=Signed  (2's comp);n_bits=n_bits_xeng_out;bin_pt=0;quantization=Truncate;overflow=Wrap;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=negate;block_version=11.4", 0⟩,
   ⟨"809", "negedge_delay", "casper_library_misc/negedge_delay", "Ports=[1, 1];RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;pulse_len=ceil(num_ants/2)*acc_len", 77⟩,
   ⟨"563", "posedge", "casper_library_misc/edge_detect", "Ports=[1, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_563;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;edge=Rising;polarity=Active High;x_in=[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4];y_in=[-1 -1  1  1  1  1  1  1  1  1];x_out=[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1];y_out=[-1 -1  1  1 -1 -1 -1 -1 -1 -1]", 56⟩,
   ⟨"564", "posedge1", "casper_library_misc/edge_detect", "Ports=[1, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_564;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;edge=Rising;polarity=Active High;x_in=[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4];y_in=[-1 -1  1  1  1  1  1  1  1  1];x_out=[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1];y_out=[-1 -1  1  1 -1 -1 -1 -1 -1 -1]", 56⟩,
   ⟨"565", "remux", "xbsIndex_r4/Concat", "Ports=[4, 1];MultithreadedSim=auto;num_inputs=4;dbl_ovrd=off;has_advanced_control=0;block_type=concat;block_version=11.4", 0⟩,
   ⟨"566", "repack1", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_566;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"567", "repack2", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_567;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"568", "repack3", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_568;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"569", "repack4", "casper_library_misc/ri_to_c", "Ports=[2, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_569;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off", 157⟩,
   ⟨"570", "sel_conj", "xbsIndex_r4/Mux", "Ports=[3, 1];MultithreadedSim=auto;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=14;quantization=Truncate;overflow=Wrap;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=mux;block_version=10.1.3;sg_list_contents=\x7b'table'=>\x7b'inputs'=>'popup(2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32)','userSelections'=>\x7b'inputs'=>'2'}}}", 0⟩,
   ⟨"571", "slice1", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=2*n_bits_xeng_out*3;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"572", "slice2", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=4*n_bits_xeng_out;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"573", "slice3", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=2*n_bits_xeng_out;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"574", "slice4", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=2*n_bits_xeng_out;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=0;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=11.4", 0⟩,
   ⟨"575", "tap_number", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Count Limited;cnt_to=num_taps-1;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=taps_bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=off;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.2.01", 0⟩,
   ⟨"576", "unpack1", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_576;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"577", "unpack2", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_577;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"578", "unpack3", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_578;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"579", "unpack4", "casper_library_misc/c_to_ri", "Ports=[1, 2];UserDataPersistent=on;UserData=bdmxdata:UserData_579;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;n_bits=n_bits_xeng_out;bin_pt=0", 4⟩,
   ⟨"580", "wr_ctl_debug", "Scope", "Ports=[8];NumInputPorts=8", 0⟩,
   ⟨"581", "start_readout", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"582", "write_addr", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"583", "data_out", "Outport", "Port=3;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"584", "enable", "Outport", "Port=4;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires478 : List Wire :=
  [("506#out:1", "528#in:1"),
   ("505#out:1", "530#in:1"),
   ("554#out:1", "564#in:1"),
   ("550#out:1", "525#in:1"),
   ("550#out:1", "584#in:1"),
   ("525#out:1", "580#in:8"),
   ("503#out:1", "550#in:2"),
   ("542#out:1", "550#in:1"),
   ("504#out:1", "542#in:1"),
   ("541#out:1", "548#in:2"),
   ("502#out:1", "548#in:1"),
   ("501#out:1", "547#in:3"),
   ("548#out:1", "490#in:2"),
   ("500#out:1", "490#in:1"),
   ("521#out:1", "541#in:1"),
   ("551#out:1", "524#in:1"),
   ("551#out:1", "582#in:1"),
   ("499#out:1", "551#in:1"),
   ("522#out:1", "489#in:1"),
   ("490#out:1", "551#in:2"),
   ("489#out:1", "529#in:1"),
   ("489#out:1", "551#in:3"),
   ("547#out:1", "489#in:2"),
   ("540#out:1", "547#in:2"),
   ("518#out:1", "547#in:1"),
   ("520#out:1", "540#in:1"),
   ("546#out:1", "531#in:1"),
   ("555#out:1", "546#in:1"),
   ("519#out:1", "523#in:1"),
   ("486#out:1", "555#in:1"),
   ("517#out:1", "526#in:1"),
   ("516#out:1", "527#in:1"),
   ("509#out:1", "556#in:1"),
   ("498#out:1", "557#in:1"),
   ("510#out:1", "575#in:1"),
   ("524#out:1", "580#in:7"),
   ("523#out:1", "580#in:6"),
   ("530#out:1", "580#in:3"),
   ("528#out:1", "580#in:2"),
   ("527#out:1", "580#in:1"),
   ("526#out:1", "580#in:4"),
   ("529#out:1", "580#in:5"),
   ("575#out:1", "488#in:1"),
   ("575#out:1", "555#in:2"),
   ("575#out:1", "552#in:2"),
   ("483#out:1", "553#in:2"),
   ("484#out:1", "552#in:1"),
   ("553#out:1", "539#in:1"),
   ("488#out:1", "553#in:1"),
   ("539#out:1", "534#in:1"),
   ("539#out:1", "546#in:2"),
   ("557#out:1", "483#in:2"),
   ("543#out:1", "557#in:2"),
   ("556#out:1", "554#in:1"),
   ("556#out:1", "493#in:1"),
   ("485#out:1", "554#in:2"),
   ("549#out:1", "575#in:2"),
   ("487#out:1", "483#in:1"),
   ("495#out:1", "537#in:1"),
   ("507#out:1", "496#in:1"),
   ("508#out:1", "495#in:1"),
   ("496#out:1", "538#in:1"),
   ("511#out:1", "556#in:2"),
   ("512#out:1", "543#in:2"),
   ("513#out:1", "549#in:2"),
   ("552#out:1", "549#in:1"),
   ("552#out:1", "543#in:1"),
   ("564#out:1", "581#in:1"),
   ("493#out:1", "533#in:1"),
   ("561#out:1", "569#in:2"),
   ("579#out:2", "561#in:1"),
   ("579#out:1", "569#in:1"),
   ("574#out:1", "579#in:1"),
   ("560#out:1", "568#in:2"),
   ("578#out:2", "560#in:1"),
   ("578#out:1", "568#in:1"),
   ("573#out:1", "578#in:1"),
   ("567#out:1", "565#in:2"),
   ("559#out:1", "567#in:2"),
   ("577#out:2", "559#in:1"),
   ("577#out:1", "567#in:1"),
   ("572#out:1", "577#in:1"),
   ("566#out:1", "565#in:1"),
   ("558#out:1", "566#in:2"),
   ("576#out:2", "558#in:1"),
   ("576#out:1", "566#in:1"),
   ("571#out:1", "576#in:1"),
   ("565#out:1", "570#in:3"),
   ("570#out:1", "583#in:1"),
   ("497#out:1", "574#in:1"),
   ("497#out:1", "573#in:1"),
   ("497#out:1", "572#in:1"),
   ("497#out:1", "571#in:1"),
   ("497#out:1", "570#in:2"),
   ("568#out:1", "565#in:4"),
   ("569#out:1", "565#in:3"),
   ("514#out:1", "570#in:1"),
   ("515#out:1", "497#in:1"),
   ("809#out:1", "545#in:1"),
   ("545#out:1", "492#in:1"),
   ("482#out:1", "809#in:1"),
   ("482#out:1", "563#in:1"),
   ("491#out:1", "544#in:1"),
   ("563#out:1", "544#in:2"),
   ("481#out:1", "545#in:2"),
   ("544#out:1", "532#in:1"),
   ("479#out:1", "491#in:1"),
   ("492#out:1", "535#in:1"),
   ("480#out:1", "494#in:1"),
   ("494#out:1", "536#in:1")]

theorem wires478_exact : wires478 =
  [("506#out:1", "528#in:1"),
   ("505#out:1", "530#in:1"),
   ("554#out:1", "564#in:1"),
   ("550#out:1", "525#in:1"),
   ("550#out:1", "584#in:1"),
   ("525#out:1", "580#in:8"),
   ("503#out:1", "550#in:2"),
   ("542#out:1", "550#in:1"),
   ("504#out:1", "542#in:1"),
   ("541#out:1", "548#in:2"),
   ("502#out:1", "548#in:1"),
   ("501#out:1", "547#in:3"),
   ("548#out:1", "490#in:2"),
   ("500#out:1", "490#in:1"),
   ("521#out:1", "541#in:1"),
   ("551#out:1", "524#in:1"),
   ("551#out:1", "582#in:1"),
   ("499#out:1", "551#in:1"),
   ("522#out:1", "489#in:1"),
   ("490#out:1", "551#in:2"),
   ("489#out:1", "529#in:1"),
   ("489#out:1", "551#in:3"),
   ("547#out:1", "489#in:2"),
   ("540#out:1", "547#in:2"),
   ("518#out:1", "547#in:1"),
   ("520#out:1", "540#in:1"),
   ("546#out:1", "531#in:1"),
   ("555#out:1", "546#in:1"),
   ("519#out:1", "523#in:1"),
   ("486#out:1", "555#in:1"),
   ("517#out:1", "526#in:1"),
   ("516#out:1", "527#in:1"),
   ("509#out:1", "556#in:1"),
   ("498#out:1", "557#in:1"),
   ("510#out:1", "575#in:1"),
   ("524#out:1", "580#in:7"),
   ("523#out:1", "580#in:6"),
   ("530#out:1", "580#in:3"),
   ("528#out:1", "580#in:2"),
   ("527#out:1", "580#in:1"),
   ("526#out:1", "580#in:4"),
   ("529#out:1", "580#in:5"),
   ("575#out:1", "488#in:1"),
   ("575#out:1", "555#in:2"),
   ("575#out:1", "552#in:2"),
   ("483#out:1", "553#in:2"),
   ("484#out:1", "552#in:1"),
   ("553#out:1", "539#in:1"),
   ("488#out:1", "553#in:1"),
   ("539#out:1", "534#in:1"),
   ("539#out:1", "546#in:2"),
   ("557#out:1", "483#in:2"),
   ("543#out:1", "557#in:2"),
   ("556#out:1", "554#in:1"),
   ("556#out:1", "493#in:1"),
   ("485#out:1", "554#in:2"),
   ("549#out:1", "575#in:2"),
   ("487#out:1", "483#in:1"),
   ("495#out:1", "537#in:1"),
   ("507#out:1", "496#in:1"),
   ("508#out:1", "495#in:1"),
   ("496#out:1", "538#in:1"),
   ("511#out:1", "556#in:2"),
   ("512#out:1", "543#in:2"),
   ("513#out:1", "549#in:2"),
   ("552#out:1", "549#in:1"),
   ("552#out:1", "543#in:1"),
   ("564#out:1", "581#in:1"),
   ("493#out:1", "533#in:1"),
   ("561#out:1", "569#in:2"),
   ("579#out:2", "561#in:1"),
   ("579#out:1", "569#in:1"),
   ("574#out:1", "579#in:1"),
   ("560#out:1", "568#in:2"),
   ("578#out:2", "560#in:1"),
   ("578#out:1", "568#in:1"),
   ("573#out:1", "578#in:1"),
   ("567#out:1", "565#in:2"),
   ("559#out:1", "567#in:2"),
   ("577#out:2", "559#in:1"),
   ("577#out:1", "567#in:1"),
   ("572#out:1", "577#in:1"),
   ("566#out:1", "565#in:1"),
   ("558#out:1", "566#in:2"),
   ("576#out:2", "558#in:1"),
   ("576#out:1", "566#in:1"),
   ("571#out:1", "576#in:1"),
   ("565#out:1", "570#in:3"),
   ("570#out:1", "583#in:1"),
   ("497#out:1", "574#in:1"),
   ("497#out:1", "573#in:1"),
   ("497#out:1", "572#in:1"),
   ("497#out:1", "571#in:1"),
   ("497#out:1", "570#in:2"),
   ("568#out:1", "565#in:4"),
   ("569#out:1", "565#in:3"),
   ("514#out:1", "570#in:1"),
   ("515#out:1", "497#in:1"),
   ("809#out:1", "545#in:1"),
   ("545#out:1", "492#in:1"),
   ("482#out:1", "809#in:1"),
   ("482#out:1", "563#in:1"),
   ("491#out:1", "544#in:1"),
   ("563#out:1", "544#in:2"),
   ("481#out:1", "545#in:2"),
   ("544#out:1", "532#in:1"),
   ("479#out:1", "491#in:1"),
   ("492#out:1", "535#in:1"),
   ("480#out:1", "494#in:1"),
   ("494#out:1", "536#in:1")] := rfl

theorem links478_exact : children nodes478 = [("809", 77),
   ("563", 56),
   ("564", 56),
   ("566", 157),
   ("567", 157),
   ("568", 157),
   ("569", 157),
   ("576", 4),
   ("577", 4),
   ("578", 4),
   ("579", 4)] := rfl

def nodes588 : List Node :=
  [⟨"589", "in", "Inport", "", 0⟩,
   ⟨"590", "Concat", "xbsIndex_r4/Concat", "Ports=[8, 1];MultithreadedSim=auto;num_inputs=8;dbl_ovrd=off;has_advanced_control=0;block_type=concat;block_version=9.2.01", 0⟩,
   ⟨"591", "Convert", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"592", "Convert1", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"593", "Convert2", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"594", "Convert3", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"595", "Convert4", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"596", "Convert5", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"597", "Convert6", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"598", "Convert7", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"599", "Slice", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(1)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"600", "Slice1", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(2)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"601", "Slice2", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(3)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"602", "Slice3", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(4)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"603", "Slice4", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(5)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"604", "Slice5", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(6)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"605", "Slice6", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(7)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"606", "Slice7", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(8)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"607", "force_re", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"608", "force_re1", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"609", "force_re10", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"610", "force_re11", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"611", "force_re12", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"612", "force_re13", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"613", "force_re14", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"614", "force_re15", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"615", "force_re2", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"616", "force_re3", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"617", "force_re4", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"618", "force_re5", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"619", "force_re6", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"620", "force_re7", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"621", "force_re8", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"622", "force_re9", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"623", "out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes588_exact : nodes588 =
  [⟨"589", "in", "Inport", "", 0⟩,
   ⟨"590", "Concat", "xbsIndex_r4/Concat", "Ports=[8, 1];MultithreadedSim=auto;num_inputs=8;dbl_ovrd=off;has_advanced_control=0;block_type=concat;block_version=9.2.01", 0⟩,
   ⟨"591", "Convert", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"592", "Convert1", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"593", "Convert2", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"594", "Convert3", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"595", "Convert4", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"596", "Convert5", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"597", "Convert6", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"598", "Convert7", "xbsIndex_r4/Convert", "Ports=[1, 1];MultithreadedSim=auto;gui_display_data_type=Fixed-point;arith_type=Signed  (2's comp);n_bits=n_bits_out;bin_pt=fix_pnt_pos;float_type=Single;exp_bits=8;fraction_bits=24;quantization=Truncate;overflow=Wrap;en=off;latency=0;pipeline=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=convert;block_version=10.1.3", 0⟩,
   ⟨"599", "Slice", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(1)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"600", "Slice1", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(2)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"601", "Slice2", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(3)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"602", "Slice3", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(4)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"603", "Slice4", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(5)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"604", "Slice5", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(6)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"605", "Slice6", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(7)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"606", "Slice7", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits_in;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=bit_offsets(8)*n_bits_in;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=10.1.3", 0⟩,
   ⟨"607", "force_re", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"608", "force_re1", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"609", "force_re10", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"610", "force_re11", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"611", "force_re12", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"612", "force_re13", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"613", "force_re14", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"614", "force_re15", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"615", "force_re2", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"616", "force_re3", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"617", "force_re4", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"618", "force_re5", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"619", "force_re6", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"620", "force_re7", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"621", "force_re8", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=fix_pnt_pos;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"622", "force_re9", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"623", "out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires588 : List Wire :=
  [("615#out:1", "590#in:1"),
   ("591#out:1", "615#in:1"),
   ("592#out:1", "616#in:1"),
   ("607#out:1", "591#in:1"),
   ("608#out:1", "592#in:1"),
   ("599#out:1", "607#in:1"),
   ("589#out:1", "599#in:1"),
   ("589#out:1", "605#in:1"),
   ("589#out:1", "606#in:1"),
   ("589#out:1", "604#in:1"),
   ("589#out:1", "603#in:1"),
   ("589#out:1", "602#in:1"),
   ("589#out:1", "601#in:1"),
   ("589#out:1", "600#in:1"),
   ("590#out:1", "623#in:1"),
   ("600#out:1", "608#in:1"),
   ("616#out:1", "590#in:2"),
   ("593#out:1", "618#in:1"),
   ("617#out:1", "593#in:1"),
   ("601#out:1", "617#in:1"),
   ("594#out:1", "620#in:1"),
   ("619#out:1", "594#in:1"),
   ("602#out:1", "619#in:1"),
   ("595#out:1", "622#in:1"),
   ("621#out:1", "595#in:1"),
   ("603#out:1", "621#in:1"),
   ("596#out:1", "610#in:1"),
   ("609#out:1", "596#in:1"),
   ("604#out:1", "609#in:1"),
   ("597#out:1", "612#in:1"),
   ("611#out:1", "597#in:1"),
   ("605#out:1", "611#in:1"),
   ("598#out:1", "614#in:1"),
   ("613#out:1", "598#in:1"),
   ("606#out:1", "613#in:1"),
   ("618#out:1", "590#in:3"),
   ("620#out:1", "590#in:4"),
   ("622#out:1", "590#in:5"),
   ("610#out:1", "590#in:6"),
   ("612#out:1", "590#in:7"),
   ("614#out:1", "590#in:8")]

theorem wires588_exact : wires588 =
  [("615#out:1", "590#in:1"),
   ("591#out:1", "615#in:1"),
   ("592#out:1", "616#in:1"),
   ("607#out:1", "591#in:1"),
   ("608#out:1", "592#in:1"),
   ("599#out:1", "607#in:1"),
   ("589#out:1", "599#in:1"),
   ("589#out:1", "605#in:1"),
   ("589#out:1", "606#in:1"),
   ("589#out:1", "604#in:1"),
   ("589#out:1", "603#in:1"),
   ("589#out:1", "602#in:1"),
   ("589#out:1", "601#in:1"),
   ("589#out:1", "600#in:1"),
   ("590#out:1", "623#in:1"),
   ("600#out:1", "608#in:1"),
   ("616#out:1", "590#in:2"),
   ("593#out:1", "618#in:1"),
   ("617#out:1", "593#in:1"),
   ("601#out:1", "617#in:1"),
   ("594#out:1", "620#in:1"),
   ("619#out:1", "594#in:1"),
   ("602#out:1", "619#in:1"),
   ("595#out:1", "622#in:1"),
   ("621#out:1", "595#in:1"),
   ("603#out:1", "621#in:1"),
   ("596#out:1", "610#in:1"),
   ("609#out:1", "596#in:1"),
   ("604#out:1", "609#in:1"),
   ("597#out:1", "612#in:1"),
   ("611#out:1", "597#in:1"),
   ("605#out:1", "611#in:1"),
   ("598#out:1", "614#in:1"),
   ("613#out:1", "598#in:1"),
   ("606#out:1", "613#in:1"),
   ("618#out:1", "590#in:3"),
   ("620#out:1", "590#in:4"),
   ("622#out:1", "590#in:5"),
   ("610#out:1", "590#in:6"),
   ("612#out:1", "590#in:7"),
   ("614#out:1", "590#in:8")] := rfl

theorem links588_exact : children nodes588 = [] := rfl

def nodes4 : List Node :=
  [⟨"4:1", "c", "Inport", "", 0⟩,
   ⟨"4:2", "force_im", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=bin_pt;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"4:3", "force_re", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=bin_pt;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"4:4", "slice_im", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=0;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=9.1.01", 0⟩,
   ⟨"4:5", "slice_re", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits;boolean_output=off;mode=Upper Bit Location + Width;bit1=0;base1=MSB of Input;bit0=0;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=9.1.01", 0⟩,
   ⟨"4:6", "re", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"4:7", "im", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes4_exact : nodes4 =
  [⟨"4:1", "c", "Inport", "", 0⟩,
   ⟨"4:2", "force_im", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=bin_pt;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"4:3", "force_re", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Signed  (2's comp);force_bin_pt=on;bin_pt=bin_pt;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"4:4", "slice_im", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits;boolean_output=off;mode=Lower Bit Location + Width;bit1=0;base1=MSB of Input;bit0=0;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=9.1.01", 0⟩,
   ⟨"4:5", "slice_re", "xbsIndex_r4/Slice", "Ports=[1, 1];MultithreadedSim=auto;nbits=n_bits;boolean_output=off;mode=Upper Bit Location + Width;bit1=0;base1=MSB of Input;bit0=0;base0=LSB of Input;dbl_ovrd=off;has_advanced_control=0;block_type=slice;block_version=9.1.01", 0⟩,
   ⟨"4:6", "re", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩,
   ⟨"4:7", "im", "Outport", "Port=2;VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires4 : List Wire :=
  [("4:1#out:1", "4:4#in:1"),
   ("4:1#out:1", "4:5#in:1"),
   ("4:2#out:1", "4:7#in:1"),
   ("4:3#out:1", "4:6#in:1"),
   ("4:4#out:1", "4:2#in:1"),
   ("4:5#out:1", "4:3#in:1")]

theorem wires4_exact : wires4 =
  [("4:1#out:1", "4:4#in:1"),
   ("4:1#out:1", "4:5#in:1"),
   ("4:2#out:1", "4:7#in:1"),
   ("4:3#out:1", "4:6#in:1"),
   ("4:4#out:1", "4:2#in:1"),
   ("4:5#out:1", "4:3#in:1")] := rfl

theorem links4_exact : children nodes4 = [] := rfl

def nodes56 : List Node :=
  [⟨"56:1", "in", "Inport", "", 0⟩,
   ⟨"56:2", "Delay", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"56:3", "Inverter", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=10.1.3", 0⟩,
   ⟨"56:4", "edge_op", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=NOR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"56:5", "out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes56_exact : nodes56 =
  [⟨"56:1", "in", "Inport", "", 0⟩,
   ⟨"56:2", "Delay", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=off;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"56:3", "Inverter", "xbsIndex_r4/Inverter", "Ports=[1, 1];MultithreadedSim=auto;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=inv;block_version=10.1.3", 0⟩,
   ⟨"56:4", "edge_op", "xbsIndex_r4/Logical", "Ports=[2, 1];MultithreadedSim=auto;logical_function=NOR;inputs=2;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=8;bin_pt=2;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"56:5", "out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires56 : List Wire :=
  [("56:2#out:1", "56:4#in:2"),
   ("56:1#out:1", "56:2#in:1"),
   ("56:1#out:1", "56:3#in:1"),
   ("56:4#out:1", "56:5#in:1"),
   ("56:3#out:1", "56:4#in:1")]

theorem wires56_exact : wires56 =
  [("56:2#out:1", "56:4#in:2"),
   ("56:1#out:1", "56:2#in:1"),
   ("56:1#out:1", "56:3#in:1"),
   ("56:4#out:1", "56:5#in:1"),
   ("56:3#out:1", "56:4#in:1")] := rfl

theorem links56_exact : children nodes56 = [] := rfl

def nodes77 : List Node :=
  [⟨"78", "in", "Inport", "", 0⟩,
   ⟨"79", "Constant5", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=pulse_len-2;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=off;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.1.01", 0⟩,
   ⟨"80", "Counter3", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Free Running;cnt_to=1023;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=on;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.1.01", 0⟩,
   ⟨"81", "Delay", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"82", "Logical", "xbsIndex_r4/Logical", "Ports=[3, 1];MultithreadedSim=auto;logical_function=OR;inputs=3;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=0;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"83", "Relational5", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a<=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.1.01", 0⟩,
   ⟨"551", "negedge", "$bdroot/edge_detect", "Ports=[1, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_551;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;edge=Falling;polarity=Active High;x_in=[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4];y_in=[-1 -1  1  1  1  1  1  1  1  1];x_out=[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1];y_out=[-1 -1  1  1 -1 -1 -1 -1 -1 -1]", 56⟩,
   ⟨"85", "out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes77_exact : nodes77 =
  [⟨"78", "in", "Inport", "", 0⟩,
   ⟨"79", "Constant5", "xbsIndex_r4/Constant", "Ports=[0, 1];MultithreadedSim=auto;const=pulse_len-2;gui_display_data_type=Fixed-point;arith_type=Unsigned;n_bits=bits;bin_pt=0;preci_type=Single;exp_width=8;frac_width=24;explicit_period=off;period=1;equ=P=C;opselect=C;inp2=PCIN>>17;opr=+;inp1=P;carry=CIN;dbl_ovrd=off;has_advanced_control=0;block_type=constant;block_version=9.1.01", 0⟩,
   ⟨"80", "Counter3", "xbsIndex_r4/Counter", "Ports=[2, 1];MultithreadedSim=auto;cnt_type=Free Running;cnt_to=1023;operation=Up;start_count=0;cnt_by_val=1;arith_type=Unsigned;n_bits=bits;bin_pt=0;load_pin=off;rst=on;en=on;explicit_period=on;period=1;use_behavioral_HDL=off;implementation=Fabric;use_rpm=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=counter;block_version=9.1.01", 0⟩,
   ⟨"81", "Delay", "xbsIndex_r4/Delay", "Ports=[1, 1];MultithreadedSim=auto;rst=off;en=off;latency=1;reg_retiming=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=delay;block_version=10.1.3", 0⟩,
   ⟨"82", "Logical", "xbsIndex_r4/Logical", "Ports=[3, 1];MultithreadedSim=auto;logical_function=OR;inputs=3;en=off;latency=0;precision=Full;arith_type=Unsigned;n_bits=16;bin_pt=0;align_bp=on;dbl_ovrd=off;xl_use_area=off;xl_area=[0,0,0,0,0,0,0];has_advanced_control=0;block_type=logical;block_version=10.1.3", 0⟩,
   ⟨"83", "Relational5", "xbsIndex_r4/Relational", "Ports=[2, 1];MultithreadedSim=auto;mode=a<=b;op_type=Bool;en=off;latency=0;dbl_ovrd=off;xl_use_area=off;xl_area=[0, 0, 0, 0, 0, 0, 0];has_advanced_control=0;block_type=relational;block_version=9.1.01", 0⟩,
   ⟨"551", "negedge", "$bdroot/edge_detect", "Ports=[1, 1];UserDataPersistent=on;UserData=bdmxdata:UserData_551;RTWMemSecFuncInitTerm=Inherit from model;RTWMemSecFuncExecute=Inherit from model;RTWMemSecDataConstants=Inherit from model;RTWMemSecDataInternal=Inherit from model;RTWMemSecDataParameters=Inherit from model;ContentPreviewEnabled=off;edge=Falling;polarity=Active High;x_in=[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4];y_in=[-1 -1  1  1  1  1  1  1  1  1];x_out=[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1];y_out=[-1 -1  1  1 -1 -1 -1 -1 -1 -1]", 56⟩,
   ⟨"85", "out", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires77 : List Wire :=
  [("551#out:1", "80#in:1"),
   ("78#out:1", "551#in:1"),
   ("78#out:1", "81#in:1"),
   ("78#out:1", "82#in:1"),
   ("83#out:1", "80#in:2"),
   ("83#out:1", "82#in:3"),
   ("79#out:1", "83#in:2"),
   ("80#out:1", "83#in:1"),
   ("82#out:1", "85#in:1"),
   ("81#out:1", "82#in:2")]

theorem wires77_exact : wires77 =
  [("551#out:1", "80#in:1"),
   ("78#out:1", "551#in:1"),
   ("78#out:1", "81#in:1"),
   ("78#out:1", "82#in:1"),
   ("83#out:1", "80#in:2"),
   ("83#out:1", "82#in:3"),
   ("79#out:1", "83#in:2"),
   ("80#out:1", "83#in:1"),
   ("82#out:1", "85#in:1"),
   ("81#out:1", "82#in:2")] := rfl

theorem links77_exact : children nodes77 = [("551", 56)] := rfl

def nodes157 : List Node :=
  [⟨"157:1", "re", "Inport", "", 0⟩,
   ⟨"157:2", "im", "Inport", "Port=2", 0⟩,
   ⟨"157:3", "concat", "xbsIndex_r4/Concat", "Ports=[2, 1];MultithreadedSim=auto;num_inputs=2;dbl_ovrd=off;has_advanced_control=0;block_type=concat;block_version=9.1.01", 0⟩,
   ⟨"157:4", "force_im", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"157:5", "force_re", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"157:6", "c", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩]

theorem nodes157_exact : nodes157 =
  [⟨"157:1", "re", "Inport", "", 0⟩,
   ⟨"157:2", "im", "Inport", "Port=2", 0⟩,
   ⟨"157:3", "concat", "xbsIndex_r4/Concat", "Ports=[2, 1];MultithreadedSim=auto;num_inputs=2;dbl_ovrd=off;has_advanced_control=0;block_type=concat;block_version=9.1.01", 0⟩,
   ⟨"157:4", "force_im", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"157:5", "force_re", "xbsIndex_r4/Reinterpret", "Ports=[1, 1];MultithreadedSim=auto;force_arith_type=on;arith_type=Unsigned;force_bin_pt=on;bin_pt=0;has_advanced_control=0;block_type=reinterpret;block_version=9.1.01", 0⟩,
   ⟨"157:6", "c", "Outport", "VectorParamsAs1DForOutWhenUnconnected=off", 0⟩] := rfl

def wires157 : List Wire :=
  [("157:2#out:1", "157:4#in:1"),
   ("157:3#out:1", "157:6#in:1"),
   ("157:1#out:1", "157:5#in:1"),
   ("157:4#out:1", "157:3#in:2"),
   ("157:5#out:1", "157:3#in:1")]

theorem wires157_exact : wires157 =
  [("157:2#out:1", "157:4#in:1"),
   ("157:3#out:1", "157:6#in:1"),
   ("157:1#out:1", "157:5#in:1"),
   ("157:4#out:1", "157:3#in:2"),
   ("157:5#out:1", "157:3#in:1")] := rfl

theorem links157_exact : children nodes157 = [] := rfl

structure System where
  nodes : List Node
  wires : List Wire

def system : Nat → System
  | 411 => ⟨nodes411,wires411⟩
  | 456 => ⟨nodes456,wires456⟩
  | 478 => ⟨nodes478,wires478⟩
  | 588 => ⟨nodes588,wires588⟩
  | 4 => ⟨nodes4,wires4⟩
  | 56 => ⟨nodes56,wires56⟩
  | 77 => ⟨nodes77,wires77⟩
  | 157 => ⟨nodes157,wires157⟩
  | _ => ⟨[],[]⟩

theorem system_exact :
    system 411 = ⟨nodes411,wires411⟩ ∧
    system 456 = ⟨nodes456,wires456⟩ ∧
    system 478 = ⟨nodes478,wires478⟩ ∧
    system 588 = ⟨nodes588,wires588⟩ ∧
    system 4 = ⟨nodes4,wires4⟩ ∧
    system 56 = ⟨nodes56,wires56⟩ ∧
    system 77 = ⟨nodes77,wires77⟩ ∧
    system 157 = ⟨nodes157,wires157⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Path-qualified instance traversal, including repeated library references.
The longest path is 411 → 478 → 77 → 56. -/
def expand (path : List String) (sid : Nat) : Nat → List (List String × Nat)
  | 0 => [(path,sid)]
  | k+1 => (path,sid) :: (children (system sid).nodes).flatMap
      (fun edge => expand (path ++ [edge.1]) edge.2 k)

theorem expand_zero (p : List String) (sid : Nat) : expand p sid 0 = [(p,sid)] := rfl
theorem expand_step (p : List String) (sid k : Nat) :
    expand p sid (k+1) = (p,sid) :: (children (system sid).nodes).flatMap
      (fun e => expand (p ++ [e.1]) e.2 k) := rfl

def instances := expand [] 411 3

theorem hierarchy_exact :
    instances =
      [([], 411),
       (["456"], 456),
       (["478"], 478),
       (["478", "809"], 77),
       (["478", "809", "551"], 56),
       (["478", "563"], 56),
       (["478", "564"], 56),
       (["478", "566"], 157),
       (["478", "567"], 157),
       (["478", "568"], 157),
       (["478", "569"], 157),
       (["478", "576"], 4),
       (["478", "577"], 4),
       (["478", "578"], 4),
       (["478", "579"], 4),
       (["588"], 588)] ∧
    expand [] 411 4 = instances := ⟨rfl,rfl⟩

def allNodes := instances.flatMap fun inst =>
  (system inst.2).nodes.map fun n => (inst.1,n)

def allWires := instances.flatMap fun inst =>
  (system inst.2).wires.map fun w => (inst.1,w)

private theorem length_flatMap_map {α β γ : Type} (xs : List α)
    (f : α → List β) (g : α → β → γ) :
    (xs.flatMap fun a => (f a).map (g a)).length = (xs.map fun a => (f a).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, List.length_map, ih]

theorem inventory_exact :
    allNodes = instances.flatMap (fun i => (system i.2).nodes.map fun n => (i.1,n)) ∧
    allWires = instances.flatMap (fun i => (system i.2).wires.map fun w => (i.1,w)) ∧
    allNodes.length = 289 ∧
    allWires.length = 313 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [allNodes, length_flatMap_map]
    decide
  · rw [allWires, length_flatMap_map]
    decide

/-- The general-branch call in xeng_init.m. The other branch is opaque. -/
def childSettings (c : Config) : List (String × String) :=
  let x := 275 + (c.antennas / 2) * 135
  [("Position","[" ++ toString (x + 100) ++ ",105," ++ toString (x + 200) ++ ",163]"),
   ("num_ants",toString c.antennas),
   ("n_bits",toString c.inputBits), ("demux_factor",toString c.demux),
   ("LinkStatus","inactive"), ("acc_len",toString c.accumulation)]

def boundaryWires (c : Config) : List Wire :=
  let last := "baseline_tap" ++ toString (c.antennas / 2)
  [("xeng_descramble/1","acc/1"), ("xeng_descramble/2","valid/1"),
   ("xeng_descramble/3","sync_out/1"), ("xeng_descramble/3","sample_and_hold3/1"),
   (last ++ "/4","xeng_descramble/1"), (last ++ "/5","xeng_descramble/2"),
   (last ++ "/7","xeng_descramble/3"), ("window_delay/1","xeng_descramble/4")]

def realize : Parent.Event → Option (String × List (String × String) × List Wire × System)
  | .general c => some ("casper_library_correlator/xeng_descramble",
      childSettings c, boundaryWires c, system 411)
  | _ => none

theorem general_exact (c : Config) (h : c.antennas ≠ 4) :
    let x := 275 + (c.antennas / 2) * 135
    let last := "baseline_tap" ++ toString (c.antennas / 2)
    realize (Parent.selectChild c) = some ("casper_library_correlator/xeng_descramble",
      [("Position","[" ++ toString (x + 100) ++ ",105," ++ toString (x + 200) ++ ",163]"),
       ("num_ants",toString c.antennas),
       ("n_bits",toString c.inputBits), ("demux_factor",toString c.demux),
       ("LinkStatus","inactive"), ("acc_len",toString c.accumulation)],
      [("xeng_descramble/1","acc/1"), ("xeng_descramble/2","valid/1"),
       ("xeng_descramble/3","sync_out/1"), ("xeng_descramble/3","sample_and_hold3/1"),
       (last ++ "/4","xeng_descramble/1"), (last ++ "/5","xeng_descramble/2"),
       (last ++ "/7","xeng_descramble/3"), ("window_delay/1","xeng_descramble/4")],
      ⟨nodes411,wires411⟩) := by
  rw [Parent.selectChild, ite_eq_right h]
  rfl

theorem general_reuse_preserves_omitted (c : Config) (parent : String)
    (hits : List (String × Nat)) (h : Nat) (hh : Mask.handles parent hits = [h])
    (cur : Mask.BlockState)
    (hsrc : (Mask.normalizeSource cur.source ==
      Mask.normalizeSource "casper_library_correlator/xeng_descramble") = true)
    (k v : String) (hmem : (k, v) ∈ cur.params)
    (homit : k ∉ ["Position", "num_ants", "n_bits", "demux_factor", "LinkStatus", "acc_len"]) :
    ∃ st, Mask.reuseBlock parent hits (some cur) "casper_library_correlator/xeng_descramble"
        (childSettings c) = .reused st ∧ (k, v) ∈ st.params := by
  apply Mask.reuse_preserves_omitted parent hits cur "casper_library_correlator/xeng_descramble"
    (childSettings c) h hh hsrc k v hmem
  simpa [childSettings] using homit

end CasperLean.Blocks.XengDescramble.Graph
