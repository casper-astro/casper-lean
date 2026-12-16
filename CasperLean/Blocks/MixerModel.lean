import CasperLean.Blocks.MixerConfig
import CasperLean.Blocks.DdsResolved
import CasperLean.Blocks.RcmultContract

/-!
# Executable source-wired mixer composition

Each lane executes the accepted mixer-owned `rcmult` seven-node `Netlist.run`
(`Casper.Rcmult.generate true c.latency`, supporting both combinational
`mult_latency = 0` and pipelined `mult_latency > 0`). Its operands pass through
executable word-delay chains (`din_delay<i>` of depth `dataDelay` and
`dds_coefficient_delay<port>` of depth `coeffDelay`) matching `xbsIndex_r4/Delay`
(`Prim.delay`), with coefficients produced by the accepted DDS interpreter.
The sync path executes a zero-initialized Boolean register chain of depth
`syncLatency = latency + dataDelay` (direct wire when `0`).
-/

namespace Casper.Mixer

open Casper.HW

abbrev Waveform := Casper.Dds.Waveform
abbrev ChildConfig := Casper.Rcmult.ChildConfig

inductive Component where
  | real
  | imag
  deriving DecidableEq, Repr

def waveform : Component → Waveform
  | .real => .cosine
  | .imag => .sine

def outputIndex : Component → Nat
  | .real => 0
  | .imag => 1

def coefficientIndex : Component → Nat
  | .real => 2
  | .imag => 1

inductive Port where
  | sync
  | data (lane : Nat) (component : Component)
  deriving DecidableEq, Repr

def portNumber : Port → Nat
  | .sync => 1
  | .data lane .real => 2 * lane + 2
  | .data lane .imag => 2 * lane + 3

def portName : Port → String
  | .sync => "sync_out"
  | .data lane .real => "real" ++ toString (lane + 1)
  | .data lane .imag => "imag" ++ toString (lane + 1)

def publicPorts (lanes : Nat) : List Port :=
  .sync :: (List.range lanes).flatMap (fun lane =>
    [.data lane .real, .data lane .imag])

def inputPorts (lanes : Nat) : List Nat := List.range' 1 (lanes + 1)

/-- A legal sync history is total Boolean; optional typed data describes the
repository's absence convention, not a physical valid or ready signal. -/
structure Inputs where
  sync : Nat → Bool
  data : Nat → Nat → Option TV

inductive Value where
  | sync (bit : Bool)
  | data (word : TV)
  deriving DecidableEq, Repr

/-- Explicit format conversion at the child interface, preserving all bits,
signedness and the signed binary point. It performs no rounding or resizing. -/
def wordTV (word : Casper.Blocks.SincosFamily.DataWord) : TV :=
  match word with
  | ⟨bits, width, bp, signed⟩ =>
      ⟨{ w := width, bp := bp, arith := if signed then .signed else .unsigned }, bits⟩

def sampleWord : Casper.Dds.Sample → Option TV
  | .constant _ _ value => some value
  | .oscillator _ ⟨.data word, _⟩ => some (wordTV word)
  | .oscillator _ _ => none

/-- Resolved descriptor data. Actual inherited multiplier policies are explicit
and independent for each component and lane; `dataDelay` and `coeffDelay` record
the `xbsIndex_r4/Delay` depths inserted on data and DDS coefficient lines. -/
structure Resolved where
  lanes : Nat
  latency : Nat
  dataDelay : Nat
  coeffDelay : Nat
  ddsSync : Option Nat
  children : Nat → Casper.Dds.Child
  realConfig : Nat → ChildConfig
  imagConfig : Nat → ChildConfig

def Resolved.syncLatency (c : Resolved) : Nat := c.latency + c.dataDelay

def childConfig (c : Resolved) (lane : Nat) : Component → ChildConfig
  | .real => c.realConfig lane
  | .imag => c.imagConfig lane

def ddsCircuit (c : Resolved) : Casper.Dds.Circuit :=
  Casper.Dds.generate c.lanes c.ddsSync c.children

def coefficientAt (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) : Option TV :=
  (Casper.Dds.outputAt (ddsCircuit c) (Casper.Dds.portInputs ins.sync)
    ⟨lane, w⟩ t).bind sampleWord

def coefficientSpec (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) : Option TV :=
  (Casper.Dds.publicSpec c.lanes c.children
    (Casper.Dds.sourceReset c.ddsSync (Casper.Dds.portInputs ins.sync))
    ⟨lane, w⟩ t).bind sampleWord

/-- Executable word shift-register stage: `none` denotes an unpopulated startup
register cell; `some v` holds the optional sample admitted `stage` cycles ago. -/
def wordShift (x : Nat → Option TV) : Nat → Nat → Option (Option TV)
  | 0, t => some (x t)
  | _ + 1, 0 => none
  | stage + 1, t + 1 => wordShift x stage t

/-- Executable word-delay chain matching `xbsIndex_r4/Delay` (`Prim.delay`):
zero depth is a direct wire; positive depth gates on current presence and
emits typed zero `{ now with bits := 0 }` during startup. -/
def wordDelay (L : Nat) (x : Nat → Option TV) (t : Nat) : Option TV :=
  if L = 0 then x t
  else do
    let now ← x t
    match wordShift x L t with
    | none => pure { now with bits := 0 }
    | some delayed => delayed

/-- Closed-form delay specification matching `Casper.HW.Netlist` `.delay L _`. -/
def wordDelaySpec (L : Nat) (x : Nat → Option TV) (t : Nat) : Option TV := do
  let now ← x t
  if L ≤ t then x (t - L) else pure { now with bits := 0 }

def alignedDataAt (c : Resolved) (ins : Inputs) (lane t : Nat) : Option TV :=
  wordDelay c.dataDelay (ins.data lane) t

def alignedDataSpec (c : Resolved) (ins : Inputs) (lane t : Nat) : Option TV :=
  wordDelaySpec c.dataDelay (ins.data lane) t

def alignedCoefficientAt (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) : Option TV :=
  wordDelay c.coeffDelay (coefficientAt c ins lane w) t

def alignedCoefficientSpec (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) : Option TV :=
  wordDelaySpec c.coeffDelay (coefficientSpec c ins lane w) t

/-- Stage zero is the input wire; every further stage is one initialized
register. The recursive transition is independent of the closed delay formula. -/
def syncRegister (sync : Nat → Bool) : Nat → Nat → Bool
  | 0, t => sync t
  | _ + 1, 0 => false
  | stage + 1, t + 1 => syncRegister sync stage t

def syncSpec (latency : Nat) (sync : Nat → Bool) (t : Nat) : Bool :=
  if t < latency then false else sync (t - latency)

def syncState (latency : Nat) (sync : Nat → Bool) (t : Nat) : Fin latency → Bool :=
  fun stage => syncRegister sync (stage.val + 1) t

/-- The order is aligned real data, aligned negative sine, aligned positive
cosine, matching the actual numbered `rcmult` input ports 1, 2, 3. -/
def multiplierInputs (c : Resolved) (ins : Inputs) (lane horizon : Nat) :=
  Casper.Rcmult.streamInputs (alignedDataAt c ins lane)
    (alignedCoefficientAt c ins lane .sine)
    (alignedCoefficientAt c ins lane .cosine) horizon

/-- Executes the accepted mixer-owned `rcmult` seven-node `Netlist.run`
(`owned = true`), covering both combinational `c.latency = 0` (`Mult0_comb` /
`Mult1_comb`, `CASPER-274`) and pipelined `0 < c.latency` (`Mult0` / `Mult1`). -/
def multiplierOutput (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (t : Nat) : Option TV :=
  Casper.Rcmult.sample
    ((Casper.Rcmult.generate true c.latency (c.realConfig lane) (c.imagConfig lane)).run
      (multiplierInputs c ins lane t) t) (outputIndex component) t

inductive Driver where
  | delay
  | multiplier (lane : Nat) (component : Component)
  deriving DecidableEq, Repr

def routing (lanes : Nat) : Port → Option Driver
  | .sync => some .delay
  | .data lane component =>
      if lane < lanes then some (.multiplier lane component) else none

structure Circuit where
  config : Resolved
  ports : List Port
  driver : Port → Option Driver

def generate (c : Resolved) : Circuit :=
  ⟨c, publicPorts c.lanes, routing c.lanes⟩

def inertConfig (latency : Nat) : Resolved :=
  ⟨0, latency, 0, 0, none, fun _ => .emptyOscillator, fun _ => {}, fun _ => {}⟩

def emptyCircuit : Circuit := ⟨inertConfig 0, [], fun _ => none⟩

/-- The executable parent follows its actual driver, executes the selected
child, and retains the public output kind. No specification is called here. -/
def outputAt (g : Circuit) (ins : Inputs) (port : Port) (t : Nat) : Option Value :=
  (g.driver port).bind fun source => match source with
    | .delay => some (.sync (syncRegister ins.sync g.config.syncLatency t))
    | .multiplier lane component =>
        (multiplierOutput g.config ins lane component t).map Value.data

def run (g : Circuit) (ins : Inputs) (horizon : Nat) : List (Port × List (Option Value)) :=
  g.ports.map fun port => (port, (List.range (horizon + 1)).map (outputAt g ins port))

/-- Independent per-lane multiplier contract covering both combinational
(`c.latency = 0`) and pipelined (`0 < c.latency`) mixer-owned `rcmult`. -/
def laneSpec (c : Resolved) (ins : Inputs) (lane : Nat)
    (component : Component) (t : Nat) : Option TV :=
  if c.latency = 0 then do
    let d ← alignedDataSpec c ins lane t
    let k ← alignedCoefficientSpec c ins lane (waveform component) t
    pure (Casper.Rcmult.product (childConfig c lane component) d k)
  else
    Casper.Rcmult.streamLane c.latency (childConfig c lane component)
      (alignedDataSpec c ins lane)
      (alignedCoefficientSpec c ins lane (waveform component)) t

/-- Independent public contract: no circuit generation, Netlist execution,
counter recurrence, ROM interpreter or recursive register chain is called. -/
def publicSpec (c : Resolved) (ins : Inputs) (port : Port) (t : Nat) : Option Value :=
  match port with
  | .sync => some (.sync (syncSpec c.syncLatency ins.sync t))
  | .data lane component =>
      if lane < c.lanes then
        (laneSpec c ins lane component t).map Value.data
      else none

def specRun (c : Resolved) (ins : Inputs) (horizon : Nat) :=
  (publicPorts c.lanes).map fun port =>
    (port, (List.range (horizon + 1)).map (publicSpec c ins port))

theorem waveform_routing :
    waveform .real = .cosine ∧ waveform .imag = .sine ∧
    coefficientIndex .real = 2 ∧ coefficientIndex .imag = 1 ∧
    outputIndex .real = 0 ∧ outputIndex .imag = 1 := by decide

theorem public_port_numbers (lane : Nat) :
    portNumber .sync = 1 ∧ portNumber (.data lane .real) = 2 * (lane + 1) ∧
    portNumber (.data lane .imag) = 2 * (lane + 1) + 1 := by
  simp [portNumber]; omega

theorem publicPorts_length (lanes : Nat) : (publicPorts lanes).length = 2 * lanes + 1 := by
  induction lanes with
  | zero => simp [publicPorts]
  | succ n ih =>
      simp only [publicPorts, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
        List.length_append, List.length_nil] at *
      omega

theorem publicPorts_mem (lanes : Nat) (port : Port) :
    port ∈ publicPorts lanes ↔ port = .sync ∨ ∃ lane component,
      port = .data lane component ∧ lane < lanes := by
  cases port with
  | sync => simp [publicPorts]
  | data lane component => cases component <;> simp [publicPorts]

theorem portNumber_injective : Function.Injective portNumber := by
  intro a b h
  cases a with
  | sync =>
      cases b with
      | sync => rfl
      | data lane component =>
          cases component <;> simp [portNumber] at h
  | data lane component =>
      cases b with
      | sync =>
          cases component <;> simp [portNumber] at h
      | data other otherComponent =>
          cases component <;> cases otherComponent <;>
            simp only [portNumber] at h
          · have he : lane = other := by omega
            subst other
            rfl
          · omega
          · omega
          · have he : lane = other := by omega
            subst other
            rfl

theorem publicPorts_nodup (lanes : Nat) : (publicPorts lanes).Nodup := by
  induction lanes with
  | zero => simp [publicPorts]
  | succ n ih =>
      rw [publicPorts, List.range_succ, List.flatMap_append]
      change (publicPorts n ++ [Port.data n .real, Port.data n .imag]).Nodup
      rw [List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      have ha' := (publicPorts_mem n a).1 ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases ha' with rfl | ⟨lane, component, rfl, hl⟩
      · rcases hb with rfl | rfl <;> simp
      · rcases hb with rfl | rfl <;> intro heq <;> cases heq <;>
          exact (Nat.lt_irrefl _) hl

theorem wordShift_eq (x : Nat → Option TV) (L t : Nat) :
    wordShift x L t = if t < L then none else some (x (t - L)) := by
  induction L generalizing t with
  | zero => simp [wordShift]
  | succ L ih =>
      cases t with
      | zero => simp [wordShift]
      | succ t => simpa [wordShift] using ih t

theorem wordDelaySpec_zero (x : Nat → Option TV) (t : Nat) :
    wordDelaySpec 0 x t = x t := by
  cases hx : x t <;> simp [wordDelaySpec, hx]

theorem wordDelay_refinement (L : Nat) (x : Nat → Option TV) (t : Nat) :
    wordDelay L x t = wordDelaySpec L x t := by
  by_cases hL : L = 0
  · subst hL
    simp [wordDelay, wordDelaySpec_zero]
  · unfold wordDelay wordDelaySpec
    simp only [hL, ↓reduceIte, wordShift_eq]
    cases hx : x t with
    | none => rfl
    | some now =>
        by_cases ht : L ≤ t
        · simp [show ¬ t < L by omega, ht]
        · simp [show t < L by omega, ht]

theorem coefficient_refinement (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) :
    coefficientAt c ins lane w t = coefficientSpec c ins lane w t := by
  unfold coefficientAt coefficientSpec ddsCircuit
  rw [Casper.Dds.outputAt_eq_publicSpec]

theorem alignedData_refinement (c : Resolved) (ins : Inputs) (lane t : Nat) :
    alignedDataAt c ins lane t = alignedDataSpec c ins lane t :=
  wordDelay_refinement c.dataDelay (ins.data lane) t

theorem alignedCoefficient_refinement (c : Resolved) (ins : Inputs) (lane : Nat)
    (w : Waveform) (t : Nat) :
    alignedCoefficientAt c ins lane w t = alignedCoefficientSpec c ins lane w t := by
  have hc : coefficientAt c ins lane w = coefficientSpec c ins lane w := by
    funext k
    exact coefficient_refinement c ins lane w k
  unfold alignedCoefficientAt alignedCoefficientSpec
  rw [hc]
  exact wordDelay_refinement c.coeffDelay (coefficientSpec c ins lane w) t

theorem sync_refinement (sync : Nat → Bool) (latency t : Nat) :
    syncRegister sync latency t = syncSpec latency sync t := by
  induction latency generalizing t with
  | zero => simp [syncRegister, syncSpec]
  | succ latency ih =>
      cases t with
      | zero => simp [syncRegister, syncSpec]
      | succ t => simpa [syncRegister, syncSpec] using ih t

theorem sync_state_initial (latency : Nat) (sync : Nat → Bool) :
    syncState latency sync 0 = fun _ => false := by
  funext k
  simp [syncState, syncRegister]

theorem sync_state_transition (latency : Nat) (sync : Nat → Bool)
    (t k : Nat) (hk : k < latency) :
    syncState latency sync (t + 1) ⟨k, hk⟩ = syncRegister sync k t := by
  rfl

theorem sync_state_closed (latency : Nat) (sync : Nat → Bool) (t : Nat) (k : Fin latency) :
    syncState latency sync t k = if t < k.val + 1 then false else sync (t - (k.val + 1)) := by
  exact sync_refinement sync (k.val + 1) t

end Casper.Mixer
