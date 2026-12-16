import CasperLean.Core.Ports
import CasperLean.Blocks.DblBufferConfig
import CasperLean.Blocks.DblBufferStructure
import CasperLean.Blocks.DblBufferState
import CasperLean.Blocks.DblBufferWitnesses

/-! Public family suite. The source-graph interpreter is the proof subject. -/

namespace Casper.DblBuffer

/-- Principal result for the actual represented source graph and every clock. -/
theorem sourceCircuit_contract (zero : α) (latency : Nat)
    (input : Nat → Input depth α) (clock : Nat) :
    sourceCircuit zero latency input clock = contract zero latency input clock := by
  rw [sourceCircuit_eq_run, run_eq_contract]

/-- Full supported resolved configurations, arbitrary histories and all read events. -/
theorem sourceCircuit_delivery (c : Config) (zero : α)
    (input : Nat → Input c.depth α) (event : Nat) :
    sourceCircuit zero c.cspLatency input (event + c.cspLatency + 2) =
      some (readSpec zero input event) := by
  rw [sourceCircuit_eq_run, run_delivery]

/-- Configuration coverage and execution are independent parts of the same suite. -/
theorem resolved_family_complete (p : RawConfig) (c : Config)
    (h : resolveConfig p = .ok c) (zero : α)
    (input : Nat → Input c.depth α) (clock : Nat) :
    (c.depth : Int) = p.depth ∧ (c.cspLatency : Int) = p.cspLatency ∧
      sourceCircuit zero c.cspLatency input clock = contract zero c.cspLatency input clock := by
  obtain ⟨hd, hl⟩ := resolveConfig_exact_parameters p c h
  exact ⟨hd, hl, sourceCircuit_contract zero c.cspLatency input clock⟩

/-- Any continuation of a finite legal input prefix leaves its read results fixed. -/
theorem sourceCircuit_prefix (zero : α) (latency : Nat)
    (input other : Nat → Input depth α) (event : Nat)
    (h : ∀ k, k ≤ event → input k = other k) :
    sourceCircuit zero latency input (event + latency + 2) =
      sourceCircuit zero latency other (event + latency + 2) := by
  rw [sourceCircuit_eq_run, sourceCircuit_eq_run, run_delivery, run_delivery,
    readSpec_prefix zero input other event h]

/-- Width and signed/unsigned decoders are preserved by the same polymorphic proof. -/
theorem finite_word_exact (width depth latency : Nat)
    (input : Nat → Input depth (BitVec width)) (event : Nat) :
    (output (0 : BitVec width) latency input (event + latency + 2)).map BitVec.toNat =
      some (expectedCell (0 : BitVec width) input (!(input event).rwMode)
        (input event).rdAddr event).value.toNat ∧
    (output (0 : BitVec width) latency input (event + latency + 2)).map BitVec.toInt =
      some (expectedCell (0 : BitVec width) input (!(input event).rwMode)
        (input event).rdAddr event).value.toInt := by
  simp [output_delivery]

/-- All data/metadata in an arbitrary word representation is retained exactly.
Choosing `decode` as a fixed-point or complex unpacker gives zero numerical error. -/
theorem arbitrary_decode_exact (c : Config) (zero : α) (decode : α → β)
    (input : Nat → Input c.depth α) (event writer : Nat)
    (hbefore : writer < event)
    (hwrite : Writes input (!(input event).rwMode) (input event).rdAddr writer)
    (hretain : ∀ k, writer < k → k < event →
      ¬ Writes input (!(input event).rwMode) (input event).rdAddr k) :
    (output zero c.cspLatency input (event + c.cspLatency + 2)).map decode =
      some (decode (input writer).din) := by
  have hc := serviced_write_delivery zero c.cspLatency input event writer hbefore hwrite hretain
  have hv := congrArg (Option.map (fun cell : Cell α => decode cell.value)) hc
  simpa [output, Option.map_map, Function.comp_def] using hv

end Casper.DblBuffer

namespace Casper.DblBuffer
namespace Simulink
open Casper.Simulink

inductive Pin
  | rwMode | wrAddr | rdAddr | din | we

def inputs (c : Config) (ty : Casper.HW.Ty) : Ports :=
  ⟨Pin, (fun
    | .rwMode | .we => flagTy
    | .wrAddr | .rdAddr => unsignedTy (Nat.clog 2 c.depth)
    | .din => ty), true⟩

def outputs (ty : Casper.HW.Ty) : Ports := single ty

variable (c : Config) (ty : Casper.HW.Ty)

/-- Address pins wrap at the resolved depth, including non-power-of-two depths. -/
def encode (x : Stream (inputs c ty)) (t : Nat) : Input c.depth (BitVec ty.w) :=
  let addr (n : Nat) : Fin c.depth := ⟨n % c.depth, Nat.mod_lt _ c.depth_positive⟩
  ⟨((x t).data Pin.rwMode).getLsbD 0, addr ((x t).data Pin.wrAddr).toNat,
    addr ((x t).data Pin.rdAddr).toNat, (x t).data Pin.din, ((x t).data Pin.we).getLsbD 0⟩

/-- Sync identifies the read request, independently of the last write to its cell. -/
def decode (x : Stream (inputs c ty)) (y : Option (Observation c.depth (BitVec ty.w))) :
    PortFrame (outputs ty) :=
  ⟨fun _ => (y.map (·.cell.value)).getD 0, (y.map (fun r => (x r.readEvent).sync)).getD false⟩

def block : SimulinkBlock (inputs c ty) (outputs ty) :=
  ⟨fun x t => decode c ty x (sourceCircuit 0 c.cspLatency (encode c ty x) t)⟩

theorem spec (p : RawConfig) (hp : resolveConfig p = .ok c) :
    Spec (block c ty) (fun x t => decode c ty x (contract 0 c.cspLatency (encode c ty x) t)) := by
  intro x
  funext t
  exact congrArg (decode c ty x) (resolved_family_complete p c hp 0 (encode c ty x) t).2.2

theorem sync : SyncContract (block c ty) (c.cspLatency + 2) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (decode c ty x (sourceCircuit 0 c.cspLatency (encode c ty x) t)).sync = _
  rw [sourceCircuit_contract]
  unfold contract shift
  repeat (first | split | rfl | omega)

end Simulink
end Casper.DblBuffer
