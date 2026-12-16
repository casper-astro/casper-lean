import CasperLean.Blocks.EdgeDetectRunCorrectness
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Independent per-bit truth table, after width-limited complement of the
current input. This also specifies actual arithmetic on noncanonical model
words; canonical hardware words have bits below 2^width. -/
def edgeWordPredicate (kind : EdgeKind) (high : Bool) (inv past : Bool) : Bool :=
  let detected := match kind with
    | .rising => !(inv || past)
    | .falling => inv && past
    | .both => !(xor inv past)
  if high then detected else !detected

def edgeWordValue (kind : EdgeKind) (high : Bool) (now past : TV) : TV :=
  ⟨now.ty, (List.range now.ty.w).foldl (fun a i => a +
    if edgeWordPredicate kind high
      (decide ((2^now.ty.w-1-now.bits) / 2^i % 2 = 1))
      (decide (past.bits / 2^i % 2 = 1)) then 2^i else 0) 0⟩

/-- Exact word-level interface, including absence, startup and metadata changes.
The static logical node rejects unequal input types; no silent coercion occurs. -/
def EdgeWordContract (kind : EdgeKind) (high : Bool) (x : ℕ → Option TV)
    (t : ℕ) : Option TV := do
  let now ← x t
  let past ← if t=0 then some {now with bits:=0} else x (t-1)
  if past.ty = now.ty then some (edgeWordValue kind high now past) else none

private theorem edgeDigit_zero (n : ℕ) : n % 2 = 0 ↔ n % 2 ≠ 1 := by omega

private theorem edgeWord_comb (kind : EdgeKind) (high : Bool) (now past : TV)
    (hty : past.ty = now.ty) :
    (Prim.logical (edgeDetectLogic kind high) 2 0).evalComb
      [⟨now.ty,2^now.ty.w-1-now.bits⟩,past] = some (edgeWordValue kind high now past) := by
  cases kind <;> cases high <;>
    simp [Prim.evalComb,edgeDetectLogic,edgeWordValue,edgeWordPredicate,hty,
      Bool.or_comm,Bool.and_comm,Bool.xor_comm]

/-- Every optional word history, every natural width, metadata and source mode.
This is the actual optimized scheduler, not a reference evaluator substitute. -/
theorem edgeDetect_word_complete (kind : EdgeKind) (high : Bool)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    (((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity high)) ins T)[0]?.bind
      (·[t]?)).getD none) =
      EdgeWordContract kind high (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  rw [edgeDetect_sem]
  change (edgeDetectRunStream kind high ins T)[t]?.getD none = _
  have ht' : t < T+1 := by omega
  have hp : t-1 < T+1 := by omega
  cases hn : (ins[0]?.bind (·[t]?)).getD none with
  | none =>
    exact (by
      simpa [EdgeWordContract,hn] using
        edgeDetectRunStream_missing_current kind high ins T t ht hn)
  | some now =>
    have hin : (edgeDetectRunInput ins T)[t]?.getD none = some now := by
      rw [edgeDetectRunInput_sample ins T t ht,hn]
    have hi : (edgeDetectRunInvert ins T)[t]?.getD none =
        some (⟨now.ty,2^now.ty.w-1-now.bits⟩ : TV) := by
      unfold edgeDetectRunInvert
      rw [run_sample_default]
      simp [runBlockStreams,Prim.stateful,Prim.latency,ht',hin,Prim.evalComb]
    have hd : (edgeDetectRunDelay ins T)[t]?.getD none =
        if 1 ≤ t then (ins[0]?.bind (·[t-1]?)).getD none else some {now with bits:=0} := by
      unfold edgeDetectRunDelay
      rw [run_sample_default]
      have hprev : (edgeDetectRunInput ins T)[t-1]?.getD none =
          (ins[0]?.bind (·[t-1]?)).getD none :=
        edgeDetectRunInput_sample ins T (t-1) (by omega)
      simp [runBlockStreams,Prim.stateful,Prim.latency,ht',hin,hprev]
    unfold edgeDetectRunStream
    rw [run_sample_default]
    by_cases hz : t=0
    · subst t
      cases kind <;> cases high <;>
        simp [runBlockStreams,Prim.stateful,Prim.latency,ht',hi,hd,
          Prim.evalComb,edgeDetectLogic,EdgeWordContract,hn,edgeWordValue,edgeWordPredicate,-Nat.mod_two_not_eq_one,edgeDigit_zero]
    · cases hpv : (ins[0]?.bind (·[t-1]?)).getD none with
      | none =>
        simp [runBlockStreams,Prim.stateful,Prim.latency,ht',hi,hd,hz,
          show 1 ≤ t by omega,hpv,EdgeWordContract,hn]
      | some past =>
        cases kind <;> cases high <;>
          simp [runBlockStreams,Prim.stateful,Prim.latency,ht',hi,hd,hz,
            show 1 ≤ t by omega,hpv,Prim.evalComb,edgeDetectLogic,
            EdgeWordContract,hn,edgeWordValue,edgeWordPredicate,-Nat.mod_two_not_eq_one,edgeDigit_zero]

/-- Each arbitrary-width canonical data bit follows the independently stated
transition predicate, rather than a Boolean-only restriction on the input port. -/
theorem edgeDetect_bit_transition (kind : EdgeKind) (high : Bool) (w now past i : ℕ)
    (hn : now < 2^w) (hi : i < w) :
    edgeWordPredicate kind high
      (decide ((2^w-1-now) / 2^i % 2 = 1)) (decide (past / 2^i % 2 = 1)) =
      edgeSpec kind high (decide (now / 2^i % 2 = 1))
        (decide (past / 2^i % 2 = 1)) := by
  have hb := Nat.testBit_two_pow_sub_succ hn i
  have hc : (decide ((2^w-1-now) / 2^i % 2 = 1) : Bool) =
      !decide (now / 2^i % 2 = 1) := by
    simpa [Nat.sub_sub,Nat.add_comm,Nat.testBit_eq_decide_div_mod_eq,hi] using hb
  rw [hc]
  cases kind <;> cases high <;>
    cases decide (now / 2^i % 2 = 1) <;> cases decide (past / 2^i % 2 = 1) <;> rfl

/-- Boolean transition corollary, for all six source cases and every history. -/
theorem edgeDetect_event_complete (kind : EdgeKind) (high : Bool)
    (fuel T t : ℕ) (x : ℕ → Bool) (ht : t ≤ T) :
    (((Netlist.sem fuel (edgeDetect kind.mask (edgePolarity high))
      #[(List.range (T+1)).toArray.map (fun u => some (edgeBit (x u)))] T)[0]?.bind
      (·[t]?)).getD none) =
      some (edgeBit (edgeSpec kind high (x t) (edgePrevious x t))) := by
  apply edgeDetect_sem_value kind high fuel _ T x
  · intro u hu
    simp [show u < T+1 by omega]
  · exact ht

/-- Startup and every event clock are productive on a present Boolean trace. -/
theorem edgeDetect_productive (kind : EdgeKind) (high : Bool) (fuel t : ℕ)
    (x : ℕ → Bool) :
    ∃ y, (edgeDetectRaw kind high).out (fun _ u => some (edgeBit (x u))) fuel 1 t = some y := by
  obtain ⟨nl,hgen,hval⟩ := edgeDetect_out_sample kind high
    (fun _ u => some (edgeBit (x u))) fuel t x (by rfl) (by intros; rfl)
  rw [edgeDetect_generate] at hgen
  cases hgen
  exact ⟨_,hval⟩

/-- A falling edge is absent on rising-only detection; both-edge detection
reports it, independently of every earlier clock. -/
theorem edgeDetect_nonidentity :
    edgeSpec .rising true false true = false ∧
    edgeSpec .falling true false true = true ∧
    edgeSpec .both true false true = true ∧
    edgeSpec .both false false true = false := by decide

/-- Every positive finite width has canonical nonzero words; the semantic
contract also quantifies every metadata choice rather than selecting one type. -/
theorem edgeDetect_admissible (ty : Ty) (hw : 0 < ty.w) :
    (1 : ℕ) < 2^ty.w := Nat.one_lt_two_pow (by omega)

end Casper.Blocks

namespace Casper.Blocks.EdgeDetect.Simulink
open Casper.Simulink Casper.HW

/-- Edge events are data. The drawing has no separate sync pins. -/
def inputs (ty : Ty) : Ports := noSync (single ty)
def outputs (ty : Ty) : Ports := noSync (single ty)

def encode (ty : Ty) (x : Stream (inputs ty)) (t : Nat) : Bridge.Bank :=
  #[Bridge.history (fun k => (x k).tv ()) t]

def decode (ty : Ty) (v : Option TV) : PortFrame (outputs ty) :=
  ⟨fun _ => Bridge.unpack ty v, false⟩

def block (ty : Ty) (kind : EdgeKind) (high : Bool) :
    SimulinkBlock (inputs ty) (outputs ty) :=
  Bridge.lift (edgeDetect kind.mask (edgePolarity high)) (encode ty)
    (fun _ _ y => decode ty (y 0))

theorem spec (ty : Ty) (kind : EdgeKind) (high : Bool) :
    Spec (block ty kind high) (fun x t => decode ty
      (EdgeWordContract kind high (Bridge.read (encode ty x t) 0) t)) := by
  intro x
  funext t
  exact congrArg (decode ty)
    (edgeDetect_word_complete kind high 0 t t (encode ty x t) le_rfl)

end Casper.Blocks.EdgeDetect.Simulink
