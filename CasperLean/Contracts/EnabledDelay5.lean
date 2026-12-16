import CasperLean.Program.EventHistory

namespace Casper.Contracts.EnabledDelay5
open Casper.Blocks Casper.HW Casper.Program

/-- Selected formal model: unsigned12 data, delay5, BRAM latency2, common enable.
The formal RAM/register semantics initialize to zero. External uninitialized
hardware may use only the separately qualified post-fill relation. -/
def dataType : Ty := {w := 12}

def inputs (x : Nat → Nat) (en : Nat → Bool) (T : Nat) :
    Array (Array (Option TV)) :=
  #[(Array.range (T+1)).map (fun t => some ⟨dataType,x t⟩),
    (Array.range (T+1)).map (fun t => some ⟨{w:=1,bool:=true},if en t then 1 else 0⟩)]

def output (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat) : Option TV :=
  ((Netlist.sem fuel (delayBram (delayBramEnabledParams 5 2 false))
    (inputs x en T) T)[0]?.bind (·[t]?)).getD none

theorem runner_value (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat)
    (ht : t ≤ T) : output x en fuel T t = some ⟨dataType,enabledPipeline 5 x en t⟩ := by
  apply delayBramEnabled_sem_value 5 2 false (by decide) (by decide)
    fuel T t (inputs x en T) dataType x en
  · intro s hs
    simp [inputs, show s < T+1 by omega]
  · intro s hs
    simp [inputs, show s < T+1 by omega]
  · exact ht

/-- Complete value/identity/order/timing/presence relation: the fifth most recent
admitted clock identifies the output. Every present model clock returns a word;
wall-clock stalls do not consume events. -/
theorem complete_contract (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat)
    (ht : t ≤ T) :
    output x en fuel T t =
      some ⟨dataType, (((accepted en t)[4]?).map x).getD 0⟩ := by
  rw [runner_value x en fuel T t ht]
  congr 2
  exact pipeline_history 4 x en t

/-- Each source identity denotes a genuinely admitted earlier input clock. -/
theorem source_identity (en : Nat → Bool) (t : Nat) :
    ∀ s ∈ accepted en t, s < t ∧ en s = true := by
  induction t with
  | zero => simp [accepted]
  | succ t ih =>
    intro s hs
    cases he : en t with
    | false =>
      have h := ih s (by simpa [accepted,he] using hs)
      exact ⟨by omega,h.2⟩
    | true =>
      have h : s=t ∨ s ∈ accepted en t := by simpa [accepted,he] using hs
      rcases h with rfl | h
      · exact ⟨by omega,he⟩
      · have p := ih s h
        exact ⟨by omega,p.2⟩

/-- Event identities are strictly ordered, so delay selection neither invents
an input identity nor permutes the admitted history. -/
theorem source_order (en : Nat → Bool) (t : Nat) :
    (accepted en t).Pairwise (fun newer older => older < newer) := by
  induction t with
  | zero => simp [accepted]
  | succ t ih =>
    cases he : en t with
    | false => simpa [accepted,he] using ih
    | true =>
      simp only [accepted,he,ite_true,List.pairwise_cons]
      exact ⟨fun s hs => (source_identity en t s hs).1,ih⟩

/-- No output-valid premise is used: after five admissions the model guarantees
a present word with the exact source-clock identity, even if clocks have stalled. -/
theorem progress (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat)
    (ht : t ≤ T) (filled : 5 ≤ enabledCount en t) :
    ∃ s, s < t ∧ en s = true ∧ (accepted en t)[4]? = some s ∧
      output x en fuel T t = some ⟨dataType,x s⟩ := by
  have hl : 4 < (accepted en t).length := by rw [accepted_count]; omega
  let s := (accepted en t)[4]
  have hs : (accepted en t)[4]? = some s := by simp [s,hl]
  have hi := source_identity en t s (List.getElem_mem hl)
  refine ⟨s,hi.1,hi.2,hs,?_⟩
  rw [complete_contract x en fuel T t ht,hs]
  rfl

/-- Model startup is zero until five enabled transitions, not five wall clocks. -/
theorem startup (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat)
    (ht : t ≤ T) (cold : enabledCount en t < 5) :
    output x en fuel T t = some ⟨dataType,0⟩ := by
  rw [runner_value x en fuel T t ht,enabledPipeline_startup_count 5 x en t cold]

/-- A disabled transition holds both output value and source history. -/
theorem stalled (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat)
    (ht : t+1 ≤ T) (stop : en t = false) :
    output x en fuel T (t+1) = output x en fuel T t ∧
      accepted en (t+1) = accepted en t := by
  constructor
  · rw [runner_value x en fuel T (t+1) ht, runner_value x en fuel T t (by omega),
      enabledPipeline_hold 5 x en (by decide) t stop]
  · simp [accepted,stop]

/-- No numerical rounding or overflow occurs for fitted unsigned12 inputs. -/
theorem output_fits (x : Nat → Nat) (en : Nat → Bool) (fuel T t : Nat)
    (ht : t ≤ T) (fits : ∀ s, x s < 4096) :
    ∃ word < 4096, output x en fuel T t = some ⟨dataType,word⟩ := by
  exact ⟨enabledPipeline 5 x en t,
    enabledPipeline_lt 5 x en 4096 (by decide) fits t,runner_value x en fuel T t ht⟩


/-- Admitted source identities in one wall-clock interval, newest first. -/
def window (en : Nat → Bool) (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if en (start+n) then (start+n) :: window en start n else window en start n

theorem history_split (en : Nat → Bool) (start n : Nat) :
    accepted en (start+n) = window en start n ++ accepted en start := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [show start+(n+1)=start+n+1 by omega,accepted]
    cases he : en (start+n) <;> simp [window,he,ih]

/-- Per-input progress: the word admitted at s is delivered after exactly four
further enabled transitions, independently of all intervening wall-clock stalls.
This is an input-side service condition, not an assumed output-production fact. -/
theorem admitted_word_delivered (x : Nat → Nat) (en : Nat → Bool)
    (fuel T s t : Nat) (ht : t ≤ T) (hst : s < t) (hs : en s = true)
    (service : enabledCount en t = enabledCount en (s+1) + 4) :
    (accepted en t)[4]? = some s ∧ output x en fuel T t = some ⟨dataType,x s⟩ := by
  let n := t-(s+1)
  have clock : s+1+n=t := by dsimp [n]; omega
  have split : accepted en t = window en (s+1) n ++ accepted en (s+1) := by
    rw [←clock]
    exact history_split en (s+1) n
  have lengths := congrArg List.length split
  simp only [List.length_append,accepted_count] at lengths
  have len : (window en (s+1) n).length = 4 := by omega
  have tag : (accepted en t)[4]? = some s := by
    rw [split, List.getElem?_append_right (by omega), len]
    simp [accepted,hs]
  refine ⟨tag,?_⟩
  rw [complete_contract x en fuel T t ht,tag]
  rfl

end Casper.Contracts.EnabledDelay5
