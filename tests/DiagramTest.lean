import CasperLean.Core.Diagram

namespace Casper.Simulink.Diagram.Test
open HW

abbrev byte := packed 8
abbrev word := single byte
abbrev trio := pins [byte, byte, flagTy]

/-! ## Physical pins, named lanes, sync presence and explicit conversions -/

inductive Tx where
  | data | valid

-- As in the Ethernet wrappers, none represents a separate debug reset.
def named : Ports := ⟨Option Tx, fun
  | some .data => byte
  | _ => flagTy, true⟩

def namedInputs : SimulinkBlock trio named :=
  adapt trio named (fun | some .data => 1 | some .valid => 2 | none => 2)
    (by rintro (_ | (_ | _)) <;> rfl)

def namedOutputs : SimulinkBlock named (pins [flagTy, byte]) :=
  adapt named _ ([some Tx.valid, some Tx.data] : List (Option Tx)).get (by decide)

theorem named_roundtrip (x : Stream trio) (t : Nat) :
    ((series namedInputs namedOutputs).run x t).tv 0 = (x t).tv 2 ∧
    ((series namedInputs namedOutputs).run x t).tv 1 = (x t).tv 1 ∧
    (namedInputs.run x t).tv none = (x t).tv 2 := ⟨rfl, rfl, rfl⟩

def route : SimulinkBlock trio (pins [flagTy, byte, flagTy]) :=
  pinRewire [byte, byte, flagTy] [flagTy, byte, flagTy]
    ([2, 0, 2] : List (Fin 3)).get (by decide)

theorem route_fanout (x : Stream trio) (t : Nat) :
    (route.run x t).tv 0 = (x t).tv 2 ∧ (route.run x t).tv 2 = (x t).tv 2 :=
  ⟨rfl, rfl⟩

theorem route_sync : SyncContract route 0 := adapt_sync _ (by decide) rfl rfl

def asBus : SimulinkBlock trio (bus (Fin 2) byte) :=
  adapt _ _ (fun i => i.castSucc) (by unfold bus; decide)

def fromBus : SimulinkBlock (bus (Fin 2) byte) (join word word) :=
  adapt _ _ (Sum.elim (fun _ => (1 : Fin 2)) (fun _ => (0 : Fin 2)))
    (by rintro (_ | _) <;> rfl)

theorem swapped (x : Stream trio) (t : Nat) :
    ((series asBus fromBus).run x t).tv (.inl ()) = (x t).tv 1 ∧
    ((series asBus fromBus).run x t).tv (.inr ()) = (x t).tv 0 := ⟨rfl, rfl⟩

def gather : SimulinkBlock trio (pins [byte, flagTy]) :=
  pinGather [byte, flagTy] (fun
    | ⟨0, _⟩ => pinProject [byte, byte, flagTy] 1
    | ⟨1, _⟩ => pinProject [byte, byte, flagTy] 2) pulses

theorem gather_sync : SyncContract gather 0 := pinGather_sync _ _ _ rfl (fun _ => rfl)

theorem gather_data (x : Stream trio) (t : Nat) :
    (gather.run x t).tv 0 = (x t).tv 1 ∧ (gather.run x t).tv 1 = (x t).tv 2 :=
  ⟨rfl, rfl⟩

def unpackOne (ty : Ty) : Pipeline (single ty) (single ty) 0 :=
  let start : Pipeline _ _ 0 := ⟨ofSingle ty, adapt_sync _ _ rfl rfl⟩
  start.next (toSingle ty) (adapt_sync _ _ rfl rfl)

theorem single_roundtrip (ty : Ty) : Spec (unpackOne ty).block id := fun _ => rfl

def drop : SimulinkBlock word (noSync word) := adapt _ _ id (fun _ => rfl)
def restore : SimulinkBlock (noSync word) word := adapt _ _ id (fun _ => rfl)

theorem sync_absent (x : Stream word) (t : Nat) :
    ((series drop restore).run x t).sync = false ∧
    ((series drop restore).run x t).tv () = (x t).tv () := ⟨rfl, rfl⟩

def noData : SimulinkBlock empty (pins [] false) :=
  adapt _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

def markerOnly : SimulinkBlock (pins []) syncOnly :=
  adapt _ _ Empty.elim (fun i => Empty.elim i)

theorem marker_only (sync : Nat → Bool) :
    pulses (drive markerOnly pinNil sync) = sync ∧
    pulses (drive noData (fun i => Empty.elim i) sync) = fun _ => false :=
  ⟨rfl, rfl⟩

theorem explicit_adapters (x : Stream (single flagTy)) (t : Nat) :
    (series boolToPacked1 packed1ToBool).run x = x ∧
    (((series boolToPacked1 (zeroExt 1 8 (by decide))).run x t).tv ()).bits =
      ((x t).tv ()).bits :=
  ⟨rfl, zeroExt_bits (a := 1) (b := 8) (by decide) (boolToPacked1.run x) t⟩

theorem signed_bits (x : Stream word) (t : Nat) :
    (((reinterpretTy byte (signedTy 8 3) rfl).run x t).tv ()).bits = ((x t).tv ()).bits :=
  reinterpretTy_bits (u := byte) (v := signedTy 8 3) rfl x t

def busArgs : Inputs (pins [byte, byte]) → Inputs (bus (Fin 2) byte) :=
  reindex _ _ id (by unfold bus; decide)

theorem bus_args (x y : Stream word) (t : Nat) :
    (busArgs (pinCons x (pinCons y pinNil)) (1 : Fin 2) t).tv () = (y t).tv () :=
  reindex_tv (p := pins [byte, byte]) (q := bus (Fin 2) byte)
    id (by unfold bus; decide) (pinCons x (pinCons y pinNil)) (1 : Fin 2) t

theorem tie_off (x : Stream word) (t : Nat) :
    ((assemble (pins [byte, flagTy]) (pinCons x (pinCons (constZero flagTy) pinNil))
      (pulses x) t).tv 1).bits = 0 := rfl

def extended := step (init trio) (fun _ => 2) (fun _ => rfl) boolToPacked1

theorem extended_data (x : Stream trio) (t : Nat) :
    (extended.run x t).tv (.inl 0) = (x t).tv 0 ∧
    ((extended.run x t).tv (.inr ())).bits = ((x t).tv 2).bits := ⟨rfl, rfl⟩

theorem extended_sync : SyncContract extended 0 :=
  appendOut_sync (idBlock_sync (p := trio) rfl) _

/-! ## Ten scheduled nodes. The two sums share both a flag and a partial sum. -/

def delay (p : Ports) (d : Nat) : SimulinkBlock p p :=
  finish fun x => shift d (zeroFrame p) x

theorem delay_sync {p : Ports} (hp : p.hasSync = true) (d : Nat) :
    SyncContract (delay p d) d := by
  refine finish_sync hp hp fun x => ?_
  funext t
  simp only [pulses, shift]
  split <;> simp [zeroFrame, PortFrame.sync]

def add : SimulinkBlock (join word word) word :=
  finish fun x t =>
    ⟨fun _ => BitVec.add ((x t).data (.inl ())) ((x t).data (.inr ())), (x t).sync⟩

def two (x y : Stream word) : Inputs (join word word) :=
  sumCase (fun _ => x) (fun _ => y)

def dag : SimulinkBlock trio trio := finish fun x =>
  let clk := pulses x
  let s0 := drive boolToPacked1 (fun _ => lane x 2) clk
  let s1 := drive (zeroExt 1 8 (by decide)) (fun _ => s0) (pulses s0)
  let s2 := drive add (two (lane x 0) (lane x 1)) clk
  let s3 := drive add (two (lane x 0) s1) clk
  let s4 := drive add (two (lane x 1) s1) clk
  let s5 := drive add (two s2 s3) (pulses s2)
  let s6 := drive add (two s2 s4) (pulses s2)
  let s7 := drive add (two s5 s6) (pulses s5)
  let s8 := drive packed1ToBool (fun _ => s0) (pulses s0)
  let s9 := drive (delay trio 2) (pinCons s7 (pinCons s2 (pinCons s8 pinNil))) (pulses s7)
  s9

def dagModel (x : Stream trio) : Stream trio :=
  shift 2 (zeroFrame trio) fun t =>
    let a : BitVec 8 := (x t).data 0
    let b : BitVec 8 := (x t).data 1
    let c : BitVec 8 := ((x t).data 2).zeroExtend 8
    ⟨fun
      | ⟨0, _⟩ => ((a + b) + (a + c)) + ((a + b) + (b + c))
      | ⟨1, _⟩ => a + b
      | ⟨2, _⟩ => (x t).data 2, (x t).sync⟩

theorem dag_shape : ShapeContract dag := typed _

theorem dag_sync : SyncContract dag 2 := by
  refine finish_sync rfl rfl fun x => ?_
  apply drive_sync (delay_sync (p := trio) rfl 2)

theorem dag_spec : Spec dag dagModel := by
  intro x
  apply congrArg (shift 2 (zeroFrame trio))
  funext t
  apply congrArg (fun data => PortFrame.mk (p := trio) data (x t).sync)
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-! ## Two levels of hierarchy. The child has an Inport, a parent-scoped
From enable, and a single registered Outport. -/

abbrev childIn := join word (single flagTy)

def gate : SimulinkBlock childIn word := finish fun x t =>
  ⟨fun _ => if ((x t).data (.inr ())).getLsbD 0 then (x t).data (.inl ()) else 0,
    (x t).sync⟩

theorem gate_sync : SyncContract gate 0 := ⟨rfl, rfl, fun _ => rfl⟩

def child : SyncSubsystem childIn word 1 where
  name := "enabled_register"
  block := series gate (delay word 1)
  sync := series_sync gate_sync (delay_sync rfl 1)

def childModel (x : Stream childIn) : Stream word
  | 0 => zeroFrame word
  | t + 1 =>
    ⟨fun _ => if ((x t).data (.inr ())).getLsbD 0 then (x t).data (.inl ()) else 0,
      (x t).sync⟩

theorem child_spec : Spec child.block childModel := by
  intro x
  funext t
  cases t <;> rfl

def childArgs (y : Stream trio) : Inputs childIn :=
  sumCase (fun _ => lane y 0) (fun _ => lane y 2)

def prepare : SimulinkBlock trio childIn := finish fun x =>
  let y := (delay trio 2).run x
  assemble childIn (childArgs y) (pulses y)

theorem prepare_sync : SyncContract prepare 2 := by
  refine finish_sync rfl rfl fun x => ?_
  exact (assemble_sync (p := childIn) rfl _ _).trans ((delay_sync (p := trio) rfl 2).2.2 x)

def parentWith (sub : SimulinkBlock childIn word) : SimulinkBlock trio word := finish fun x =>
  let y := (delay trio 2).run x
  drive sub (childArgs y) (pulses y)

def parent : SyncSubsystem trio word 3 where
  name := "parent"
  block := parentWith child.block
  sync := child.toSubsystem.sync_comp prepare prepare_sync child.sync

theorem parent_shape : ShapeContract parent.block := parent.shape

theorem parent_sync : SyncContract parent.block (2 + 1) := parent.sync

theorem parent_spec : Spec parent.block (childModel ∘ prepare.run) :=
  child.toSubsystem.spec_comp child_spec parentWith (fun _ => rfl)

theorem parent_outport (x : Stream trio) (t : Nat) :
    (parent.block.run x (t + 3)).data () =
      if ((x t).data 2).getLsbD 0 then (x t).data 0 else 0 := by
  rw [parent_spec x]
  rfl

-- A child can also be used directly in a Pipeline or an aligned parallel pair.
def chain : Pipeline trio word 3 :=
  (Pipeline.mk prepare prepare_sync).next child.block child.sync

theorem alongside : SyncContract (parallel chain.block parent.block) 3 :=
  (parallel_sync chain.sync parent.sync).1

/-! ## Multi-pin self-loop. The visible pins read the previous accumulator
and valid flag. The body independently delays its external marker by one. -/

abbrev status := join word (single flagTy)

def advance (x reg : PortFrame status) : PortFrame status :=
  ⟨sumCase (fun _ => BitVec.add (reg.data (.inl ())) (x.data (.inl ())))
      (fun _ => x.data (.inr ())), x.sync⟩

def selfBody : SimulinkBlock (join status status) (join status status) := finish fun x t =>
  let (ext, reg) := splitFrame (x t)
  ⟨sumCase reg.data (advance ext reg).data, shift 1 false (pulses x) t⟩

theorem self_causal : Causal selfBody := by
  intro x y t h
  simp only [selfBody, finish, shift, pulses, h t (Nat.le_refl t), h (t - 1) (Nat.sub_le t 1)]

theorem self_shape : ShapeContract (feedback selfBody) := feedback_shape _

theorem self_sync : SyncContract (feedback selfBody) 1 :=
  feedback_sync selfBody ⟨rfl, rfl, fun _ => rfl⟩

theorem self_state (x : Stream status) (t : Nat) :
    ((feedback selfBody).run x t).data = (feedbackState selfBody x t).data := by
  have he := feedback_eq selfBody self_causal x t
  exact congrArg (fun y => y.1.data) he

theorem self_zero (x : Stream status) : (feedback selfBody).run x 0 = zeroFrame status := by
  have hd := self_state x 0
  rw [feedback_zero] at hd
  exact congr (congrArg (PortFrame.mk (p := status)) hd) (congrFun (self_sync.2.2 x) 0)

theorem self_succ (x : Stream status) (t : Nat) :
    (feedback selfBody).run x (t + 1) = advance (x t) ((feedback selfBody).run x t) := by
  have hd : ((feedback selfBody).run x (t + 1)).data =
      (advance (x t) ((feedback selfBody).run x t)).data := by
    rw [self_state, feedback_succ]
    change (advance (through x t t) (through (feedbackState selfBody x) t t)).data = _
    simp only [through, Nat.le_refl, ↓reduceIte, advance, self_state]
    rfl
  have hp := self_sync.delivery x t
  exact congr (congrArg (PortFrame.mk (p := status)) hd) hp

def count (x : Stream status) : Stream status
  | 0 => zeroFrame status
  | t + 1 => advance (x t) (count x t)

theorem self_spec : Spec (feedback selfBody) count := by
  intro x
  funext t
  induction t with
  | zero => exact self_zero x
  | succ t ih => rw [self_succ, ih, count]

def localLoop : SimulinkBlock word word :=
  feedback1 (fb := word) fun _ x reg => (reg, x)

theorem local_samples (x : Stream word) :
    localLoop.run x 0 = zeroFrame word ∧ localLoop.run x 1 = x 0 ∧ localLoop.run x 2 = x 1 :=
  ⟨rfl, rfl, rfl⟩

-- The body can inspect an older registered sample, but attempts to see
-- future external or feedback values see zero, even for a noncausal body.
def lookback : LoopStep word (join word (join word word)) word := fun t x reg =>
  (joinStreams reg (joinStreams (fun k => x (k + 2)) (fun k => reg (k + 2))) (t - 1), x t)

theorem masked_history (x : Stream word) :
    ((causalLoop lookback).run x 4).data (.inl ()) = (x 2).data () ∧
    ((causalLoop lookback).run x 4).data (.inr (.inl ())) = 0 ∧
    ((causalLoop lookback).run x 4).data (.inr (.inr ())) = 0 :=
  ⟨rfl, rfl, rfl⟩

-- Exercise the compiled dependent matches, including nonzero data and fill.
def stimulus : Stream trio := fun t =>
  ⟨fun
    | ⟨0, _⟩ => BitVec.ofNat 8 (t + 1)
    | ⟨1, _⟩ => 3#8
    | ⟨2, _⟩ => 1#1, t == 0⟩

#guard ((dag.run stimulus 1).tv 0).bits == 0
#guard ((dag.run stimulus 2).tv 0).bits == 14
#guard (dag.run stimulus 2).sync
#guard ((parent.block.run stimulus 3).tv ()).bits == 1
#guard ((namedInputs.run stimulus 0).tv (some .data)).bits == 3
#guard (((feedback selfBody).run (assemble status (childArgs stimulus) (pulses stimulus)) 8).tv
  (.inl ())).bits == 36

-- Audit every public theorem in the core and every proof in this client.
#print axioms idBlock_sync
#print axioms adapt_tv
#print axioms adapt_sync
#print axioms reinterpretTy_bits
#print axioms reinterpretTy_sync
#print axioms zeroExt_bits
#print axioms zeroExt_sync
#print axioms lane_tv
#print axioms castLane_tv
#print axioms reindex_tv
#print axioms assemble_tv
#print axioms assemble_sync
#print axioms drive_spec
#print axioms drive_sync
#print axioms finish_sync
#print axioms pinGather_sync
#print axioms appendOut_sync
#print axioms Subsystem.spec_comp
#print axioms Subsystem.sync_comp
#print axioms causalLoop_step
#print axioms causalLoop_causal
#print axioms feedback_shape
#print axioms feedback_causal
#print axioms feedback_zero
#print axioms feedback_run
#print axioms feedback_succ
#print axioms feedback_eq
#print axioms feedback_sync

#print axioms named_roundtrip
#print axioms route_fanout
#print axioms route_sync
#print axioms swapped
#print axioms gather_sync
#print axioms gather_data
#print axioms single_roundtrip
#print axioms sync_absent
#print axioms marker_only
#print axioms explicit_adapters
#print axioms signed_bits
#print axioms bus_args
#print axioms tie_off
#print axioms extended_data
#print axioms extended_sync
#print axioms delay_sync
#print axioms dag_shape
#print axioms dag_sync
#print axioms dag_spec
#print axioms gate_sync
#print axioms child_spec
#print axioms prepare_sync
#print axioms parent_shape
#print axioms parent_sync
#print axioms parent_spec
#print axioms parent_outport
#print axioms alongside
#print axioms self_causal
#print axioms self_shape
#print axioms self_sync
#print axioms self_state
#print axioms self_zero
#print axioms self_succ
#print axioms self_spec
#print axioms local_samples
#print axioms masked_history

end Casper.Simulink.Diagram.Test
