/- Public complete contract, source structure, and model-boundary witnesses. -/
import CasperLean.Blocks.SyncDelayProgCompleteCore
import CasperLean.Blocks.SyncDelayProgProgress
import CasperLean.Fixed.SyncDelay.Timing

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- SID 239. The public generator, names and primitive records are checked
together. Spell out even the type and counter fields with default values. -/
theorem syncDelayProg_saved_nodes (w : ℕ) :
    syncDelay "sync_delay_prog" w = .ok (syncDelayProgDrawing w) ∧
    (syncDelayProgDrawing w).blocks.map (fun b => (b.1, (syncDelayProgDrawing w).name b.1, b.2)) =
      [(.inp, "sync", .inport 1), (.delay, "delay", .inport 2),
       (.c0, "Constant", .constant ⟨w, .unsigned, 0, false⟩ 1 "1"),
       (.c1, "Constant1", .constant ⟨w, .unsigned, 0, false⟩ 0 "0"),
       (.counter, "Counter", .counter ⟨w, false, 1, 0, true, false, true⟩),
       (.logical, "Logical", .logical .or 2 0), (.rel, "Relational", .relational "a=b" 0),
       (.rel1, "Relational1", .relational "a!=b" 0), (.out, "sync_out", .outport 1)] := by
  exact ⟨rfl, rfl⟩

/-- Complete wire records and an independent destination-ordered driver
query. There are two fanouts and no external enable, reset or bypass. -/
theorem syncDelayProg_saved_routes (w : ℕ) :
    (syncDelayProgDrawing w).wires =
      [⟨.c0,1,.rel,1⟩, ⟨.c1,1,.rel1,2⟩, ⟨.counter,1,.rel,2⟩, ⟨.counter,1,.rel1,1⟩,
       ⟨.inp,1,.counter,1⟩, ⟨.inp,1,.logical,1⟩, ⟨.rel1,1,.logical,2⟩,
       ⟨.delay,1,.counter,2⟩, ⟨.logical,1,.counter,3⟩, ⟨.rel,1,.out,1⟩] ∧
    ([(.counter,1), (.counter,2), (.counter,3), (.logical,1), (.logical,2),
      (.rel,1), (.rel,2), (.rel1,1), (.rel1,2), (.out,1)] : List (SyncV × ℕ)).map
        (fun p => (syncDelayProgDrawing w).driver p.1 p.2) =
      [some (.inp,1), some (.delay,1), some (.logical,1), some (.inp,1), some (.rel1,1),
       some (.c0,1), some (.counter,1), some (.counter,1), some (.c1,1), some (.rel,1)] := by
  exact ⟨rfl, rfl⟩

/-- The maximum delay is attainable, including at width one. -/
theorem syncDelayProg_maximum (w : ℕ) (hw : 0 < w) (u fuel : ℕ) :
    (∀ v, syncProgLoad w v ≤ 2^w - 1) ∧
    (syncDelayProgDrawing w).out
      (fun p t => if p = 1 then some (syncTV (syncImpulse u t))
        else some (⟨{w := w}, 2^w - 1⟩ : TV)) fuel 1 (u + (2^w - 1)) = some (syncTV true) := by
  have h : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨fun v => ?_, syncDelayProg_productive w hw _ _ _ (by omega) (by omega)⟩
  have := sdpSpecLoad_lt w v
  rw [sdpSpecLoad_eq] at this
  omega

/-- The primitive feedback trace samples only on sync. A present idle word
can even have a nonzero binary point. The next state is independent of the
previous count on reload, and otherwise decrements down to zero. -/
theorem syncDelayProg_saved_step (w : ℕ) (s : ℕ → Bool) (d : ℕ → TV)
    (t : ℕ) (valid : ∀ j ≤ t, s j = true → (d j).ty.bp = 0) :
    sdpCountTrace w (fun j => some (syncTV (s j))) (fun j => some (d j)) (t+1) =
      some ⟨⟨w, .unsigned, 0, false⟩,
        if s t then ((d t).val % (2^w : ℤ)).toNat else syncProgCount w s d t - 1⟩ := by
  have hc (n : ℕ) (hn : n ≤ t+1) :
      sdpSpecCount w (fun j => some (syncTV (s j))) (fun j => some (d j)) n =
        some (syncProgCount w s d n) := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [sdpSpecCount, ih (by omega)]
      cases hs : s i
      · rw [syncProgCount_decrement w s d i hs]
        simp [sdpSpecStep, syncTV, sdpSpecSyncTy]
      · simp [sdpSpecStep, syncTV, sdpSpecSyncTy, valid i (by omega) hs, syncProgCount,
          hs, sdpSpecLoad_eq]
  rw [sdpCountTrace_eq_spec, hc _ (by omega)]
  cases hs : s t
  · rw [syncProgCount_decrement w s d t hs]
    rfl
  · rw [syncProgCount, hs]
    rfl

/-- Exhaustive resolved configuration partition, including the degenerate
width-zero extension. Raw MATLAB expression evaluation is a separate boundary. -/
theorem syncDelayProg_configuration_partition (w : ℕ) :
    (w = 0 ∨ 0 < w) ∧
    syncDelay "sync_delay_prog" w = .ok (syncDelayProgDrawing w) := by
  exact ⟨by omega,syncDelayProg_eq w⟩

/-- The arbitrary-history arithmetic specification specializes to the independent
sampled-event contract on the documented canonical-control integer-load domain. -/
theorem syncDelayProg_contracts_agree (w : ℕ) (hw : 0 < w)
    (s : ℕ → Bool) (d : ℕ → TV) (t : ℕ)
    (hbp : ∀ u < t, (d u).ty.bp = 0) :
    sdpSpecOutput w (fun u => some (syncTV (s u))) (fun u => some (d u)) t =
      some (syncTV (SyncDelayProgContract w s d t)) := by
  rw [sdpSpecOutput,sdpSpecCount_present w t _ _ s d
    (by intros; rfl) (by intros; rfl) hbp]
  simp only [Option.map_some,sdpSpecOne,show w ≠ 0 by omega,↓reduceIte]
  rw [← syncProgOutput, syncProgOutput_contract]

/-- Width zero is not silently excluded: its present state is zero and its
saturated comparison constant is zero, so it produces true on valid histories. -/
theorem syncDelayProg_zero_width_productive (s : ℕ → Bool) (d : ℕ → TV)
    (hbp : ∀ t, (d t).ty.bp = 0) (fuel t : ℕ) :
    (syncDelayProgDrawing 0).out (syncProgInputs s d) fuel 1 t = some (syncTV true) := by
  rw [syncDelayProg_out_complete 0 _ fuel t _ (syncDelayProg_eq 0)]
  rw [sdpSpecOutput_width_zero]
  rw [sdpSpecCount_present 0 t _ _ s d
    (by intro u hu; exact syncProgInputs_sync s d u)
    (by intro u hu; exact syncProgInputs_delay s d u)
    (by intro u hu; exact hbp u)]
  rfl

/-- On an idle clock a present fractional programming word is ignored; on a
sync clock its nonzero binary point makes the next modeled state absent. -/
theorem syncDelayProg_fractional_program_witness :
    let v : TV := ⟨{w := 4,bp := 1},3⟩
    sdpSpecStep 4 (some 3) (some (syncTV false)) (some v) = some 2 ∧
    sdpSpecStep 4 (some 3) (some (syncTV true)) (some v) = none := by decide

/-- Missing programming is not a stall or an ignored don't-care in the total
Lean model: the counter requires every input present before its branch choice. -/
theorem syncDelayProg_missing_delay_witness :
    sdpSpecStep 4 (some 0) (some (syncTV false)) none = none ∧
    sdpSpecStep 4 none (some (syncTV true)) (some (⟨{w := 4},1⟩ : TV)) = none := by decide

/-- The OR gate first checks full Boolean type metadata and uses bit parity;
noncanonical bits are not treated as a generic nonzero Boolean. -/
theorem syncDelayProg_control_metadata_witness :
    sdpSpecStep 4 (some 3) (some (⟨{w := 1,bool := true},2⟩ : TV))
      (some (⟨{w := 4},7⟩ : TV)) = some 2 ∧
    sdpSpecStep 4 (some 3) (some (⟨{w := 1},1⟩ : TV))
      (some (⟨{w := 4},7⟩ : TV)) = none := by decide

/-- An absent current input does not erase a pulse already due on that clock;
the next counter state is poisoned, and subsequent reload cannot repair it. -/
theorem syncDelayProg_due_absence_witness :
    let x := fun t => if t = 0 then some (syncTV true) else none
    let d := fun _ => some (⟨{w := 4},1⟩ : TV)
    sdpSpecOutput 4 x d 1 = some (syncTV true) ∧
    sdpSpecOutput 4 x d 2 = none ∧ sdpSpecOutput 4 x d 3 = none := by decide

/-- Missing input ports preserve initialized output at clock zero only. This
witness distinguishes the width-zero extension from bypass or always-absence. -/
theorem syncDelayProg_empty_inputs_witness (fuel : ℕ) :
    Netlist.sem fuel (syncDelay "sync_delay_prog" 0) #[] 1 =
      #[#[some (syncTV true),none]] ∧
    Netlist.sem fuel (syncDelay "sync_delay_prog" 4) #[] 1 =
      #[#[some (syncTV false),none]] := by
  rw [syncDelayProg_sem_complete,syncDelayProg_sem_complete]
  simp [sdpSpecStream, sdpSpecOutput, sdpSpecCount, sdpSpecStep, sdpSpecInput, sdpSpecOne, List.range_succ]

/-- No wall-clock pulse-width-one guarantee exists under arbitrary legal
triggers: unit loads and held sync produce adjacent high output clocks. -/
theorem syncDelayProg_adjacent_pulses_witness :
    let s := fun _ => true
    let d := fun _ => (⟨{w := 1},1⟩ : TV)
    SyncDelayProgContract 1 s d 0 = false ∧
    SyncDelayProgContract 1 s d 1 = true ∧
    SyncDelayProgContract 1 s d 2 = true := by decide

/- The text fix is in a separate programmable xBlock construction. SID 239
has no initializer. Reuse the existing evaluator, with a local pin-by-pin
specification specialized to prog_delay=true, including DelayLen=0. -/
namespace ProgrammableInit
open Casper.Fixed.SyncDelay

def config (k : Storage) (n : ℕ) (e : Bool) : Config := ⟨k,n,e,true⟩

theorem nodes (k : Storage) (n : ℕ) (e : Bool) :
    let w := max 2 (n.log2+1)
    (generate (config k n e)).nodes =
      ([(.In, .input 1)] : List Node) ++
      (if e then [(.en, .input 2)] else []) ++
      [(.delay, .input (2 + e.toNat)), (.Out, .output 1),
       (.Constant, .constant 1 w true 0 true), (.Constant1, .constant 0 w true 0 true),
       (.Constant2, .constant n w true 0 true), (.Constant3, .constant 1 1 true 0 true)] ++
      (if e then [(.QualifySync, .logical true 0), (.Logical1, .logical true 0)] else []) ++
      [(.Counter, .counter w true true true true 0 1), (.Logical, .logical false 0)] ++
      (if e then [(.CounterAdvanced, .delay 1 false), (.DueSync, .logical true 0)] else []) ++
      [(.DelayIsZero, .relational true 0), (.ZeroDelaySync, .logical true 0),
       (.ProgrammableSync, .logical false 0), (.Mux, .mux true 8 2 0),
       (.Relational, .relational true 0), (.Relational1, .relational false 0)] := by
  have h : bitWidth (config k n e) = max 2 (n.log2+1) := exact_width _
  rw [← h]
  cases e <;> cases n <;> rfl

theorem routes (k : Storage) (n : ℕ) (e : Bool) :
    let load := if e then Id.QualifySync else Id.In
    (generate (config k n e)).wires =
      ([⟨.Mux,1,.Out,1⟩] : List SyncDelay.Wire) ++
      (if e then [⟨.In,1,.QualifySync,1⟩, ⟨.en,1,.QualifySync,2⟩,
        ⟨.Logical,1,.Logical1,1⟩, ⟨.en,1,.Logical1,2⟩] else []) ++
      [⟨load,1,.Counter,1⟩, ⟨.delay,1,.Counter,2⟩,
       ⟨if e then .Logical1 else .Logical,1,.Counter,3⟩, ⟨load,1,.Logical,1⟩,
       ⟨.Relational1,1,.Logical,2⟩] ++
      (if e then [⟨.Logical1,1,.CounterAdvanced,1⟩, ⟨.Relational,1,.DueSync,1⟩,
        ⟨.CounterAdvanced,1,.DueSync,2⟩] else []) ++
      [⟨.delay,1,.DelayIsZero,1⟩, ⟨.Constant1,1,.DelayIsZero,2⟩,
       ⟨load,1,.ZeroDelaySync,1⟩, ⟨.DelayIsZero,1,.ZeroDelaySync,2⟩,
       ⟨if e then .DueSync else .Relational,1,.ProgrammableSync,1⟩,
       ⟨.ZeroDelaySync,1,.ProgrammableSync,2⟩, ⟨.Constant3,1,.Mux,1⟩,
       ⟨.In,1,.Mux,2⟩, ⟨.ProgrammableSync,1,.Mux,3⟩,
       ⟨.Constant,1,.Relational,1⟩, ⟨.Counter,1,.Relational,2⟩,
       ⟨.Counter,1,.Relational1,1⟩, ⟨.Constant1,1,.Relational1,2⟩] := by
  cases e <;> cases n <;> rfl

/-- Direct port and register equations for any state, including a stalled
one. Zero detection reads the original input before counter truncation. -/
theorem transition (k : Storage) (n : ℕ) (e : Bool) (s : State) (x : Input) :
    let c := config k n e
    let a := x.sync && (!e || x.en)
    let ce := (a || decide (s.count ≠ 0)) && (!e || x.en)
    let m := 2 ^ (max 2 (n.log2+1))
    clock (generate c) s (ports c x) =
      (⟨if a then x.delay % m else if ce then (s.count + m - 1) % m else s.count,
        e && ce⟩,
       .bit ((decide (s.count = 1) && (!e || s.advanced)) || (a && decide (x.delay = 0)))) := by
  dsimp only
  rw [routed_clock]
  cases e <;>
    simp [nextState, pulse, advance, due, accepted, sample, gated, useCounter, counterUpdate,
      exact_width, config, show (1 = s.count) = (s.count = 1) from propext eq_comm]

/-- Input-only history. The qualifying edge for a delayed pulse is the
previous clock. Its delay counts services strictly after the latest load. -/
def serviceAt (e : Bool) (x : SyncDelay.Stream) (t : ℕ) : Bool := !e || (x t).en

def trigger (e : Bool) (x : SyncDelay.Stream) (t : ℕ) : Bool :=
  (x t).sync && serviceAt e x t

def elapsed (e : Bool) (x : SyncDelay.Stream) : ℕ → ℕ
  | 0 => 0
  | t+1 => elapsed e x t + (serviceAt e x t).toNat

def priorDue (e : Bool) (x : SyncDelay.Stream) (t : ℕ) : Bool :=
  match syncLast (trigger e x) t with
  | none => false
  | some u => serviceAt e x (t-1) &&
      decide ((x u).delay = elapsed e x t - elapsed e x (u+1) + 1)

theorem history (k : Storage) (n : ℕ) (e : Bool) (x : SyncDelay.Stream)
    (fits : ∀ j, (x j).delay < 2 ^ (max 2 (n.log2+1))) (t : ℕ) :
    let c := config k n e
    (SyncDelay.run c x t).count =
      (match syncLast (trigger e x) t with
       | none => 0
       | some u => (x u).delay - (elapsed e x t - elapsed e x (u+1))) ∧
    output c x t = .bit (priorDue e x t || (trigger e x t && decide ((x t).delay = 0))) := by
  let c := config k n e
  have legal : Legal c x := by
    intro _ j
    rw [exact_width]
    exact fits j
  have a (i : ℕ) : accepted c (x i) = trigger e x i := by
    cases e <;> simp [c, config, trigger, serviceAt, accepted, gated, useCounter]
  have b (i : ℕ) : service c (x i) = serviceAt e x i := by
    cases e <;> rfl
  have l (i : ℕ) : latest c x i = syncLast (trigger e x) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [latest, syncLast, ih, a]
  have z (i : ℕ) : ticks c x i = elapsed e x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [ticks, elapsed, ih, b]
  have p : c.programmable = true := rfl
  change (SyncDelay.run c x t).count = _ ∧ output c x t = _
  rw [count_history c x legal, output_history c x legal]
  simp only [remaining, contract, expiry, p, ↓reduceIte, a, l, z, sample, priorDue]
  cases t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t =>
    simp only [moved, b, Nat.add_sub_cancel, Bool.and_comm]
    exact ⟨rfl, rfl⟩

/-- CASPER-124. An accepted zero clears any pending count and emits now,
including when DelayLen itself is zero and when a previous pulse is due. -/
theorem zero_reload (k : Storage) (n : ℕ) (e : Bool) (x : SyncDelay.Stream) (t : ℕ)
    (sync : (x t).sync = true) (enabled : e = true → (x t).en = true)
    (zero : (x t).delay = 0) :
    output (config k n e) x t = .bit true ∧
    (SyncDelay.run (config k n e) x (t+1)).count = 0 := by
  rw [output, SyncDelay.run, transition]
  cases e <;> simp_all

/-- With an enable port, a disabled trigger cannot load or bypass. The
advance register clears, so even a frozen one cannot repeat its pulse. -/
theorem stall (k : Storage) (n : ℕ) (x : SyncDelay.Stream) (t : ℕ)
    (off : (x t).en = false) :
    let c := config k n true
    SyncDelay.run c x (t+1) = ⟨(SyncDelay.run c x t).count, false⟩ ∧
    output c x (t+1) = .bit ((x (t+1)).sync && (x (t+1)).en && decide ((x (t+1)).delay = 0)) := by
  dsimp only
  rw [output, SyncDelay.run, transition, transition]
  simp [off]

/-- On a common clock and fitting unsigned programs, isolate the exact
difference between the two executable outputs. In particular an immediate
pulse and an already due pulse coalesce into a single Boolean high. -/
theorem compare_saved (k : Storage) (n : ℕ) (x : SyncDelay.Stream)
    (fits : ∀ j, (x j).delay < 2 ^ (max 2 (n.log2+1))) (fuel t : ℕ) :
    let w := max 2 (n.log2+1)
    let s := fun j => (x j).sync
    let d := fun j => (⟨{w := w}, (x j).delay⟩ : TV)
    let oldDue := SyncDelayProgContract w s d t
    (syncDelayProgDrawing w).out (syncProgInputs s d) fuel 1 t = some (syncTV oldDue) ∧
    output (config k n false) x t =
      .bit (oldDue || ((x t).sync && decide ((x t).delay = 0))) := by
  dsimp only
  refine ⟨syncDelayProg_total_productive _ (by omega) _ _ (by intro j; rfl) _ _, ?_⟩
  have ticksAll (j : ℕ) : elapsed false x j = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [elapsed, ih, serviceAt]
  have tr : trigger false x = (fun j => (x j).sync) := by
    funext j
    simp [trigger, serviceAt]
  rw [(history k n false x fits t).2, priorDue, tr, SyncDelayProgContract]
  cases hl : syncLast (fun j => (x j).sync) t with
  | none => rfl
  | some u =>
    have := syncLast_bound _ _ _ hl
    have dueEq : ((x u).delay = t - (u+1) + 1) ↔ (t = u + (x u).delay) := by omega
    simp [ticksAll, syncProgLoad_unsigned, Nat.mod_eq_of_lt (fits u), serviceAt, dueEq]

end ProgrammableInit
end Casper.Blocks
