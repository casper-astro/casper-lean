import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.DelayTreeResolvedPlan
import CasperLean.Blocks.DelayTreeResolvedComplete

/-! The complete resolved-family entry point, including construction histories
and distinguishing source-phase witnesses. -/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- For every cache decision, finite rational parameter pair, old family
graph, and resolved expression plan, the actual constructor meets the
independent operational specification and every returned graph meets the
independent stream contract. This includes all successful and failed outcomes.
The only premise is a structural invariant of the old graph, proved from
`empty` and preserved through arbitrary construction histories below. -/
theorem family_contract (cacheHit : Bool) (params : Params) (old : Netlist Node)
    (plan : Plan) (wf : WellFormed old) :
    Initialization cacheHit params old plan (initializeResolved cacheHit params old plan) ∧
      WellFormed (initializeResolved cacheHit params old plan).graph ∧
        ∀ x T, execute (initializeResolved cacheHit params old plan).graph x T =
          contract (initializeResolved cacheHit params old plan).graph x T := by
  have hw := initialize_wellFormed cacheHit params old plan wf
  exact ⟨(initialization_exact cacheHit params old plan _).mpr rfl,hw,
    fun x T => execute_contract _ hw x T⟩

/-- No environmental structural premise is needed for a new drawing. -/
theorem from_empty_contract (cacheHit : Bool) (params : Params) (plan : Plan) :
    Initialization cacheHit params empty plan (initializeResolved cacheHit params empty plan) ∧
      WellFormed (initializeResolved cacheHit params empty plan).graph ∧
        ∀ x T, execute (initializeResolved cacheHit params empty plan).graph x T =
          contract (initializeResolved cacheHit params empty plan).graph x T :=
  family_contract cacheHit params empty plan empty_wellFormed

structure Invocation where
  cacheHit : Bool
  params : Params
  plan : Plan

/-- Repeated mask callbacks retain exactly the graph returned by the previous
callback, including cached, rejected and partially failed construction states. -/
def redraws (old : Netlist Node) : List Invocation → Netlist Node
  | [] => old
  | i :: is => redraws (initializeResolved i.cacheHit i.params old i.plan).graph is

theorem redraws_wellFormed (old : Netlist Node) (wf : WellFormed old) (is : List Invocation) :
    WellFormed (redraws old is) := by
  induction is generalizing old with
  | nil => exact wf
  | cons i is ih =>
      exact ih _ (initialize_wellFormed i.cacheHit i.params old i.plan wf)

/-- Arbitrarily many callbacks and arbitrarily long input histories are covered
without assuming any generated child, topology or output law. -/
theorem construction_history_contract (is : List Invocation) (x : ℕ → Option TV) (T : ℕ) :
    execute (redraws empty is) x T = contract (redraws empty is) x T :=
  execute_contract _ (redraws_wellFormed empty empty_wellFormed is) x T

theorem redraws_keys_nodup (old : Netlist Node)
    (unique : (old.blocks.map Prod.fst).Nodup) (is : List Invocation) :
    ((redraws old is).blocks.map Prod.fst).Nodup := by
  induction is generalizing old with
  | nil => exact unique
  | cons i is ih =>
      exact ih _ (initialize_keys_nodup i.cacheHit i.params old i.plan unique)

theorem construction_history_unique (is : List Invocation) :
    ((redraws empty is).blocks.map Prod.fst).Nodup :=
  redraws_keys_nodup empty empty_keys_nodup is

/-- Finite parameter errors retain signed values and their source priority. -/
theorem early_integer_partition (f b : ℤ) (old : Netlist Node) (plan : Plan) :
    initializeResolved false ⟨f,b⟩ old plan =
      if f < 1 then .earlyRejected .fanoutBelowOne old
      else if b < 2 then .earlyRejected .branchingBelowTwo old
      else if f < b then .earlyRejected .branchingExceedsFanout old
      else construct old plan := by
  by_cases hf : f < 1
  · simp [initializeResolved,hf,show (f : ℚ) < 1 by exact_mod_cast hf]
  by_cases hb : b < 2
  · simp [initializeResolved,hf,hb,show ¬ (f : ℚ) < 1 by exact_mod_cast hf,
      show (b : ℚ) < 2 by exact_mod_cast hb]
  by_cases he : f < b
  · simp [initializeResolved,hf,hb,he,show ¬ (f : ℚ) < 1 by exact_mod_cast hf,
      show ¬ (b : ℚ) < 2 by exact_mod_cast hb,show (f : ℚ) < b by exact_mod_cast he]
  simp [initializeResolved,hf,hb,he,show ¬ (f : ℚ) < 1 by exact_mod_cast hf,
    show ¬ (b : ℚ) < 2 by exact_mod_cast hb,show ¬ (f : ℚ) < b by exact_mod_cast he]

end Casper.Blocks.DelayTree.Resolved

namespace Casper.Blocks.DelayTree.Resolved
namespace Simulink
open Casper.Simulink

open Casper.HW

def inputs (ty : Ty) (aligned : Bool) : Ports := { single ty with hasSync := aligned }

def outputs (ty : Ty) (g : Netlist Node) (aligned : Bool) : Ports :=
  { bus (Fin (outputPorts g).size) ty with hasSync := aligned }

variable (ty : Ty) (aligned : Bool)

def encode (x : Stream (inputs ty aligned)) (t : Nat) : Option TV := some ((x t).tv ())

/-- A common sync can be taken from the first path of a balanced drawing.
For partial graphs, leave alignment off and observe just the data pins. -/
def decode (g : Netlist Node) (t : Nat) (ys tags : Bridge.Bank) :
    PortFrame (outputs ty g aligned) :=
  ⟨fun i => Bridge.unpack ty (Bridge.read ys i.val t),
    aligned && ((Bridge.read tags 0 t).map TV.bits).getD 0 == 1⟩

def marker (x : Stream (inputs ty aligned)) (t : Nat) : TV := ⟨flagTy, (x t).sync.toNat⟩

def block (g : Netlist Node) : SimulinkBlock (inputs ty aligned) (outputs ty g aligned) :=
  ⟨fun x t => decode ty aligned g t (execute g (encode ty aligned x) t)
    (execute g (fun k => some (marker ty aligned x k)) t)⟩

theorem spec (old : Netlist Node) (wf : WellFormed old) (i : Invocation) :
    let g := (initializeResolved i.cacheHit i.params old i.plan).graph
    Spec (block ty aligned g) (fun x t =>
      decode ty aligned g t (contract g (encode ty aligned x) t)
        (contract g (fun k => some (marker ty aligned x k)) t)) := by
  intro g x
  funext t
  have h : ∀ u, execute g u t = contract g u t :=
    fun u => (family_contract i.cacheHit i.params old i.plan wf).2.2 u t
  simp only [block, h]

theorem sync (g : Netlist Node) (wf : WellFormed g) (d : Nat)
    (h : 0 < (outputPorts g).size)
    (paths : ∀ i, origin g (outputNode g i) = some d) :
    SyncContract (block ty true g) d := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change (((sample g (fun k => some (marker ty true x k)) t 0 t).map TV.bits).getD 0 == 1) = _
  rw [total_value g wf (marker ty true x) t 0 t d h le_rfl (paths ⟨0, h⟩)]
  unfold shift pulses
  split
  · simp only [marker, Option.map_some, Option.getD_some]
    cases (x (t - d)).sync <;> rfl
  · rfl

end Simulink
end Casper.Blocks.DelayTree.Resolved
