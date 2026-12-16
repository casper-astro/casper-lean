import CasperLean.Candidates

/- External client for the pending triggered_counter API. These declarations use
   the public import, not family-file imports or a private capture environment. -/
namespace TriggeredCounterClient

open Casper.HW
open Casper.Blocks.TriggeredCounter

-- Principal Netlist.eval contract on the represented 7-node drawing (composing edgeDetect).
example (len : Int) (input : Nat → Bool) (t f : Nat) (hf : 2 * t + 3 ≤ f) :
    (drawing len).eval (trigInputs input) f t .edgeDetect 1 = some (bit (rising input t)) ∧
    (drawing len).eval (trigInputs input) f t .counter 1 =
      some (counterWord len.natAbs (signedStateSpecification len input t).counter) ∧
    #[(drawing len).eval (trigInputs input) f t .count 1,
      (drawing len).eval (trigInputs input) f t .valid 1] = signedSpecification len input t ∧
    executeOutput len input t = signedRunOutput len input t :=
  drawing_eval_contract len input t f hf

example (len : Int) (input : Nat → Bool) (t : Nat) :
    executeOutput len input t = signedSpecification len input t :=
  executeOutput_eq_spec len input t

example (len : Int) : (drawing len).clean = drawing len :=
  drawing_clean len

example : ∃ child : Netlist Casper.Blocks.EdgeV,
    Casper.Blocks.edgeDetect "Rising" "Active High" = .ok child ∧
    child.blocks =
      [(.inp, .inport 1), (.delay, .delay 1 false),
       (.inverter, .inverter 0), (.edgeOp, .logical .nor 2 0), (.out, .outport 1)] ∧
    child.wires =
      [⟨.inp, 1, .delay, 1⟩, ⟨.inp, 1, .inverter, 1⟩,
       ⟨.inverter, 1, .edgeOp, 1⟩, ⟨.delay, 1, .edgeOp, 2⟩, ⟨.edgeOp, 1, .out, 1⟩] ∧
    child.name .inp = "in" ∧ child.name .delay = "Delay" ∧
    child.name .inverter = "Inverter" ∧ child.name .edgeOp = "edge_op" ∧
    child.name .out = "out" :=
  edgeDetect_child_structure

-- IEEE-754 binary64 exactness qualification and 1-clock counterexample witness.
example (len : Int) (h0 : 0 ≤ len) (hhi : len ≤ 2 ^ 52) : Binary64ExactStart len :=
  binary64ExactStart_of_nonneg_le len h0 hhi

example (len : Int) (h : len.natAbs ≤ 2 ^ 51) : Binary64ExactStart len :=
  binary64ExactStart_of_abs_le len h

example :
    binary64CounterexampleLen = 6755399441055745 ∧
    Binary64ExactInt binary64CounterexampleLen ∧
    countBits binary64CounterexampleLen.natAbs = 53 ∧
    countBits binary64CounterexampleLen.natAbs + 1 = 54 ∧
    modulus binary64CounterexampleLen.natAbs = 2 ^ 54 ∧
    signedStart binary64CounterexampleLen = 11258999068426239 ∧
    2 ^ 53 < signedStart binary64CounterexampleLen ∧
    signedStart binary64CounterexampleLen < 2 ^ 54 ∧
    signedStart binary64CounterexampleLen % 2 = 1 ∧
    ¬ Binary64ExactStart binary64CounterexampleLen ∧
    binary64CounterexampleRoundedStart = signedStart binary64CounterexampleLen + 1 ∧
    binary64CounterexampleRoundedStart = 11258999068426240 ∧
    binary64CounterexampleRoundedStart = 2 * (5 * 2 ^ 50) ∧
    (5 * 2 ^ 50) % 2 = 0 ∧
    signedStart binary64CounterexampleLen - 1 = 2 * (5 * 2 ^ 50 - 1) ∧
    (5 * 2 ^ 50 - 1) % 2 = 1 ∧
    modulus binary64CounterexampleLen.natAbs - signedStart binary64CounterexampleLen = 6755399441055745 ∧
    modulus binary64CounterexampleLen.natAbs - binary64CounterexampleRoundedStart = 6755399441055744 :=
  binary64Counterexample_arithmetic

example :
    Binary64ExactInt binary64NegativeCounterexampleLen ∧
    countBits binary64NegativeCounterexampleLen.natAbs = 52 ∧
    signedStart binary64NegativeCounterexampleLen = 2 ^ 53 + 2 ^ 51 + 1 ∧
    ¬ Binary64ExactStart binary64NegativeCounterexampleLen :=
  binary64NegativeCounterexample_not_exact

example :
    signedCfg (3 * 2 ^ 51) =
      { signedCfg binary64CounterexampleLen with start := binary64CounterexampleRoundedStart } ∧
    executeOutput binary64CounterexampleLen lowInput (3 * 2 ^ 51) =
      #[some (countWord binary64CounterexampleLen.natAbs (2 ^ 53 - 1)), some (bit true)] ∧
    executeOutput (3 * 2 ^ 51) lowInput (3 * 2 ^ 51) =
      #[some (countWord (3 * 2 ^ 51) 0), some (bit false)] ∧
    executeOutput binary64CounterexampleLen lowInput (3 * 2 ^ 51 + 1) =
      #[some (countWord binary64CounterexampleLen.natAbs 0), some (bit false)] :=
  binary64Counterexample_burst_divergence

-- The principal family API retains every resolved integer configuration.
example (len : Int) (input : Nat → Bool) (t : Nat) :
    signedRunOutput len input t = signedSpecification len input t :=
  signed_output_eq_spec len input t

example (len : Int) (input : Nat → Bool) (t : Nat) :
    signedRun len input t = signedStateSpecification len input t ∧
    signedRunOutput len input t = signedSpecification len input t ∧
    (signedRun len input t).counter < modulus len.natAbs ∧
    (signedRunOutput len input t).size = 2 :=
  signed_run_contract len input t

example (len : Int) (input : Nat → Bool) (t : Nat) :
    (signedRunOutput len input t)[0]? = some none ↔ len.natAbs ≤ 1 :=
  signed_count_absent_iff len input t

example (len : Int) (input : Nat → Bool) (t : Nat) (v : TV)
    (hv : ((signedRunOutput len input t)[0]?).bind id = some v) :
    v.ty = ({ w := countBits len.natAbs } : Ty) ∧ v.bits < capacity len.natAbs :=
  signed_count_metadata len input t v hv

example (L : Nat) (hL : 0 < L) (input : Nat → Bool) (t : Nat) :
    runOutput L input t = specification L input t :=
  run_output_eq_spec L hL input t

example (input : Nat → Bool) (t : Nat) :
    (runOutput 1 input t)[0]? = some none :=
  count_one_absent input t

-- A separately named positive-only helper is intentionally more restrictive.
example : resolveLength (-3) =
    .error "triggered_counter resolved length must be positive" :=
  resolveLength_reject (-3) (by decide)

example : resolveLength 3 = .ok 3 := resolveLength_accept 3 (by decide)

example (input : Nat → Bool) (t s : Nat) :
    latestTrigger input t = some s ↔
      s < t ∧ rising input s = true ∧
      ∀ u, s < u → u < t → rising input u = false :=
  latestTrigger_some_iff input t s

-- The source counter begins a burst even without a trigger. A non-power-of-two
-- length starts at the offset H-L, rather than silently changing the sequence.
example : runOutput 3 (fun _ => false) 0 =
    #[some (countWord 3 1), some (bit true)] := by decide

-- Startup completes and the feedback holds the counter at zero.
example : runOutput 3 (fun _ => false) 3 =
    #[some (countWord 3 0), some (bit false)] := by decide

-- Nonpositive source parameters are executed by the principal signed runner.
example (input : Nat → Bool) (t : Nat) :
    signedRunOutput 0 input t = #[none, some (bit false)] :=
  zero_length_witness input t

example (input : Nat → Bool) (t : Nat) :
    signedRunOutput (-3) input t =
      #[some (countWord 3 3), some (bit false)] :=
  negative_three_witness input t

example (input : Nat → Bool) (t : Nat) :
    signedRunOutput (-2) input t = runOutput 2 input t :=
  signedRunOutput_neg_power 2 (by decide) input t

example (k : Nat) (input : Nat → Bool) (t : Nat) :
    signedRun (-((2 ^ k : Nat) : Int)) input t = run (2 ^ k) input t :=
  negative_power_family k input t

example :
    [signedRunOutput (-1) (fun _ => false) 0,
     signedRunOutput (-1) (fun _ => false) 1] =
      [#[none, some (bit true)], #[none, some (bit false)]] :=
  negative_one_witness

end TriggeredCounterClient
