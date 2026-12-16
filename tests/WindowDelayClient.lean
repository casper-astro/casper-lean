import CasperLean.Candidates

/- Public consumption through the generated pending-family API. These examples
   exercise configuration resolution, generic arithmetic/primitive facts, every
   observation field, and the source-preserved retrigger counterexample. -/
namespace Casper.WindowDelay.Client

example (delay : Int) :
    delay ≤ 0 ∨ delay = 1 ∨ delay = 2 ∨ 3 ≤ delay :=
  configurations_exhaustive delay

example : resolveDelay (-3) = none :=
  resolveDelay_nonpositive (-3) (by decide)

example : resolveDelay 1 = some 0 ∧ resolveDelay 2 = some 1 ∧
    resolveDelay 3 = some 2 ∧ resolveDelay 10 = some 9 := by decide

example (lag : Nat) : resolveDelay (Int.ofNat lag + 1) = some lag :=
  resolveDelay_of_lag lag

example (lag : Nat) : lag < 2 ^ counterWidth lag :=
  by
    have h := (counter_width_capacity lag true).2.2
    rwa [generator_width_exact] at h

example (lag : Nat) (cls en : Bool) :
    let g := generateTimer cls lag en false
    g.delayLen % (2 ^ g.bitWidth) = lag :=
  (fixed_load_fits cls lag en).2.2.2.1

example : generatorWidth true (2 ^ 63) = 64 :=
  generator_power_of_two 63 true

example (lag : Nat) (hash : HashCell) (r f : Bool) (input : Nat → Bool) (t : Nat) :
    (compileParent parentSystem hash (Int.ofNat lag + 1)).map
      (fun c => runCircuit c r f input t) = some (specificationState lag r f input t) := by
  rw [compiled_run, run_complete]

example (hash : HashCell) (old : UserData) :
    edgeInit (.text "edge_detect") false (fun _ => .evaluated (number 1)) hash old "NOR"
      {edgeDefaults with edge := .numeric .double [3,0,2] []} = .error .emptyMaskParam :=
  evaluated_empty_rejected hash old _ rfl

example (lib : Bool) (probe : ProbeAt) (hash : HashCell) (old : UserData) (stored : String)
    (m : EdgeMask) :
    edgeInit (.text "wrong_mask") lib probe hash old stored m = .error .maskType :=
  edge_mask_type_first (.text "wrong_mask") lib probe hash old stored m rfl

example (g : SystemGraph) (hash : HashCell) (delay : Int)
    (h : parameter g 6 "rst" ≠ some "on") :
    compileParent g hash delay = none :=
  compile_parent_parameter_failure g hash delay (Or.inr (Or.inr (Or.inl h)))

example (g : SystemGraph) (hash : HashCell) (delay : Int)
    (h : feeding g 12 1 ≠ some 6) :
    compileParent g hash delay = none :=
  compile_parent_routing_failure g hash delay (Or.inl h)

example (g : SystemGraph) (hash : HashCell) (delay : Int)
    (h : resolveOperator g 15 hash = none) :
    compileParent g hash delay = none :=
  compile_parent_topology_failure g hash delay (Or.inl h)

example (lag count : Nat) (pulse : Bool) (h : count ≤ lag) :
    wordCounterStep (counterWidth lag) lag pulse count =
      counterStep lag pulse count :=
  counter_word_refinement lag count pulse h

example (current prevRise prevFall : Bool) :
    (rise current prevRise && fall current prevFall) = false :=
  edges_exclusive current prevRise prevFall

example (q data enable : Bool) : registerNext q data true enable = false :=
  register_reset_priority q data enable

example (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) :
    run lag riseInit fallInit input 0 = ⟨riseInit, fallInit, 0, 0, false⟩ :=
  run_zero lag riseInit fallInit input

example (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    run lag riseInit fallInit input t =
      specificationState lag riseInit fallInit input t :=
  run_complete lag riseInit fallInit input t

example (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    (observe lag (run lag riseInit fallInit input t) (input t)).out =
      contractOutput lag (risingEvents riseInit input)
        (fallingEvents fallInit input) t := by
  rw [observations_complete]

example (lag : Nat) (input : Nat → Bool)
    (hr : WellSpaced lag (risingEvents false input))
    (hf : WellSpaced lag (fallingEvents false input)) (k : Nat) :
    (run lag false false input (k + lag + 1)).q = input k :=
  ideal_delay lag input hr hf k

example (lag : Nat) (riseInit fallInit : Bool) :
    (run lag riseInit fallInit primedHigh (lag+2)).q = true :=
  productive_all_initializations lag riseInit fallInit

example (lag : Nat) (events : Nat → Bool) (origin t u : Nat)
    (ht : Delivered lag events origin t) (hu : Delivered lag events origin u) :
    t = u := event_no_duplication lag events origin t u ht hu

example (lag : Nat) (riseInit fallInit : Bool)
    (input other : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → input k = other k) :
    run lag riseInit fallInit input t = run lag riseInit fallInit other t :=
  run_prefix_consistency lag riseInit fallInit input other t h

example : (run 0 false false (fun _ => true) 1).q = true := by decide
example : (run 1 false false (fun _ => true) 2).q = true := by decide
example : (run 2 false false (fun _ => true) 3).q = true := by decide

/-- Two one-sample input windows separated by one low sample. -/
def twoWindows (t : Nat) : Bool := t == 0 || t == 2

example : twoWindows 0 = true ∧ (run 3 false false twoWindows 4).q = false := by
  decide

example : (run 3 false false twoWindows 6).q = true ∧
    (run 3 false false twoWindows 7).q = false := by decide

example : (run 9 false false twoWindows 10).q = false ∧
    (run 9 false false twoWindows 12).q = true ∧
    (run 9 false false twoWindows 13).q = false := by decide

example : observe 3 (run 3 false false twoWindows 5) (twoWindows 5) =
    { out := false, gatewayInput := false, gatewaySet := true,
      gatewayReset := false, gatewayOutput := false } := by decide

example : observe 3 (run 3 false false twoWindows 6) (twoWindows 6) =
    { out := true, gatewayInput := false, gatewaySet := false,
      gatewayReset := true, gatewayOutput := true } := by decide

end Casper.WindowDelay.Client
