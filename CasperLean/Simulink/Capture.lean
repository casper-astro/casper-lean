import CasperLean.Core.Ports
import CasperLean.Blocks.DelayBramFamilyContract
import CasperLean.Blocks.BusConvertContract
import CasperLean.Blocks.SnapshotFamilyContract

/-! Native fixed-point acquisition path wired directly from each block's own
`Simulink` namespace (`delay_bram → bus_convert → snapshot`), with no separate
adapter layer and no external wiring premises. -/
namespace Casper.Simulink.Capture
open Casper.Simulink Casper.HW
open Casper.DelayBram Casper.BusConvertFamily Casper.Blocks

def delayCfg : DelayBram.Config :=
  { delayLen := 4, bramLatency := 2, async := false }

theorem delay_has_output : DelayBram.HasOutput delayCfg :=
  ⟨by decide, by decide, by decide, by decide⟩

def convCfg : BusConvertFamily.Configuration :=
  ⟨[⟨16, 8, 4, 0, .unsigned, false, .roundEven, .saturate⟩], 2, false, false, false⟩

theorem conv_valid : BusConvertFamily.Valid convCfg := by decide

def convBusTy : BusConvertFamily.BusType :=
  { width := 16, miscWidth := 1, miscArithmetic := .boolean, miscBinaryPoint := 0 }

def snapCfg : SnapshotFamily.CircuitConfig :=
  { raw := { nsamples := 4, dataWidth := 8, offset := false, circap := false, provideOutputs := true } }

def source : Ports := DelayBram.Simulink.inputs (packed 16) false

/-- Wire `delay_bram`'s 16-bit output into `bus_convert` (misc disabled). -/
def toConvert :
    SimulinkBlock (DelayBram.Simulink.outputs (packed 16) false)
      (BusConvertFamily.Simulink.inputs convCfg convBusTy) :=
  ⟨fun x t => ⟨sumCase (fun _ => (x t).data ()) (fun i => Fin.elim0 i), (x t).sync⟩⟩

theorem toConvert_sync : SyncContract toConvert 0 := ⟨rfl, rfl, fun _ => rfl⟩

/-- Wire `bus_convert`'s 8-bit data output into `snapshot` with always-armed trigger/write. -/
def toSnapshot :
    SimulinkBlock (BusConvertFamily.Simulink.outputs convCfg convBusTy)
      (SnapshotFamily.Simulink.inputs snapCfg (packed 8)) :=
  ⟨fun x t =>
    ⟨fun
      | .din => (x t).data (.inl ())
      | .we => 1
      | .trig => 1
      | .stop h => absurd h (by decide)
      | .vin h => absurd h (by decide)
      | .arm h => absurd h (by decide)
      | .circ h => absurd h (by decide),
     (x t).sync⟩⟩

theorem toSnapshot_sync : SyncContract toSnapshot 0 := ⟨rfl, rfl, fun _ => rfl⟩

def totalLatency : Nat :=
  (((delayCfg.delayLen.toNat + 0) + convCfg.latency) + 0) + SnapshotFamily.publicLatency snapCfg

/-- Full 3-stage acquisition pipeline built directly from native block ports. -/
def chain (g : Nat → SnapshotFamily.Simulink.Gateways) :
    Pipeline source (SnapshotFamily.Simulink.outputs snapCfg) totalLatency :=
  let s0 : Pipeline source (DelayBram.Simulink.outputs (packed 16) false) delayCfg.delayLen.toNat :=
    ⟨DelayBram.Simulink.block (packed 16) delayCfg delay_has_output,
     DelayBram.Simulink.sync (packed 16) delayCfg delay_has_output rfl⟩
  let s1 := s0.next toConvert toConvert_sync
  let s2 := s1.next (BusConvertFamily.Simulink.block convCfg convBusTy)
    (BusConvertFamily.Simulink.sync convCfg convBusTy conv_valid)
  let s3 := s2.next toSnapshot toSnapshot_sync
  s3.next (SnapshotFamily.Simulink.block snapCfg (packed 8) g)
    (SnapshotFamily.Simulink.sync snapCfg (packed 8) g rfl)

def circuit (g : Nat → SnapshotFamily.Simulink.Gateways) :
    SimulinkBlock source (SnapshotFamily.Simulink.outputs snapCfg) :=
  (chain g).block

theorem sync (g : Nat → SnapshotFamily.Simulink.Gateways) :
    SyncContract (circuit g) totalLatency :=
  (chain g).sync

theorem latency_value : totalLatency = 7 := by decide

theorem types (g : Nat → SnapshotFamily.Simulink.Gateways) (x : Stream source) :
    let delayed := (DelayBram.Simulink.block (packed 16) delayCfg delay_has_output).run x
    let converted := (BusConvertFamily.Simulink.block convCfg convBusTy).run (toConvert.run delayed)
    Shape delayed ∧ Shape converted ∧ Shape ((circuit g).run x) :=
  ⟨typed _ x, typed _ _, typed _ x⟩

/-- End-to-end composition theorem invoking the native `DelayBram`, `BusConvertFamily`,
and `SnapshotFamily` contracts directly. -/
theorem spec (g : Nat → SnapshotFamily.Simulink.Gateways) (x : Stream source) (t : Nat) :
    let delayed := fun k => DelayBram.Simulink.decode (packed 16) delayCfg x k
      (DelayBram.specification delayCfg (DelayBram.Simulink.encode (packed 16) false x k) k)
    let convIn := toConvert.run delayed
    ∃ out, BusConvertFamily.SampleContract convCfg convBusTy
        (BusConvertFamily.Simulink.encode convCfg convBusTy convIn) t out ∧
      (BusConvertFamily.Simulink.block convCfg convBusTy).run convIn t =
        BusConvertFamily.Simulink.decode convCfg convBusTy convIn out ∧
      (circuit g).run x t =
        let snapIn := toSnapshot.run ((BusConvertFamily.Simulink.block convCfg convBusTy).run convIn)
        SnapshotFamily.Simulink.frame snapCfg (pulses snapIn)
          (SnapshotFamily.observationSpec snapCfg t
            (SnapshotFamily.Simulink.pins g snapIn t)
            (SnapshotFamily.equationRun snapCfg (SnapshotFamily.Simulink.pins g snapIn) t)) := by
  intro delayed convIn
  have hd : (DelayBram.Simulink.block (packed 16) delayCfg delay_has_output).run x = delayed :=
    DelayBram.Simulink.spec (packed 16) delayCfg delay_has_output x
  obtain ⟨out, hout, hconv⟩ :=
    BusConvertFamily.Simulink.spec convCfg convBusTy conv_valid (by decide) convIn t
  refine ⟨out, hout, hconv, ?_⟩
  have hrun : (circuit g).run x t =
      (SnapshotFamily.Simulink.block snapCfg (packed 8) g).run
        (toSnapshot.run ((BusConvertFamily.Simulink.block convCfg convBusTy).run
          (toConvert.run ((DelayBram.Simulink.block (packed 16) delayCfg delay_has_output).run x)))) t := rfl
  rw [hrun, hd]
  exact congrFun (SnapshotFamily.Simulink.spec snapCfg (packed 8) g _) t

end Casper.Simulink.Capture
