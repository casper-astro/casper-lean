import CasperLean.Blocks.XpsAdcConvSource

namespace CasperLean.XpsAdcConv

/- Optional events describe the formal trace domain. They do not add a valid,
ready, enable, or reset port to the pinned one-input/one-output circuit. Tokens
and origin ticks are ghost observations, independent of the payload bits. -/
structure TraceInput (c : Config) where
  token : Nat
  word : Input c

structure TraceOutput where
  originTick : Nat
  token : Nat
  word : Word
  deriving DecidableEq

abbrev TraceState := Unit

def traceInit : TraceState := ()

def runAt (c : Config) (t : Nat) (input : Option (TraceInput c)) : Option TraceOutput :=
  match input with
  | none => none
  | some e => some { originTick := t, token := e.token, word := run c e.word }

def publicAt (c : Config) (t : Nat) (input : Option (TraceInput c)) : Option TraceOutput :=
  match input with
  | none => none
  | some e => some { originTick := t, token := e.token, word := publicSpec c e.word }

def traceStep (c : Config) (_state : TraceState) (t : Nat)
    (input : Option (TraceInput c)) : TraceState × Option TraceOutput :=
  (traceInit, runAt c t input)

def runTrace (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) : Option TraceOutput :=
  (traceStep c traceInit t (inputs t)).2

def publicTrace (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) : Option TraceOutput :=
  publicAt c t (inputs t)

theorem runAt_eq_publicAt (c : Config) (t : Nat) (input : Option (TraceInput c)) :
    runAt c t input = publicAt c t input := by
  cases input with
  | none => rfl
  | some e => simp only [runAt, publicAt, run_eq_publicSpec]

theorem trace_step_contract (c : Config) (state : TraceState) (t : Nat)
    (input : Option (TraceInput c)) :
    traceStep c state t input = (traceInit, publicAt c t input) := by
  simp only [traceStep, runAt_eq_publicAt]

theorem trace_state_constant (c : Config) (state : TraceState) (t : Nat)
    (input : Option (TraceInput c)) :
    (traceStep c state t input).1 = traceInit := by
  rfl

theorem trace_state_independent (c : Config) (a b : TraceState) (t : Nat)
    (input : Option (TraceInput c)) :
    traceStep c a t input = traceStep c b t input := by
  rfl

theorem arbitrary_trace_contract (c : Config) (inputs : Nat → Option (TraceInput c)) :
    runTrace c inputs = publicTrace c inputs := by
  funext t
  exact runAt_eq_publicAt c t (inputs t)

theorem trace_present_exact (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) (e : TraceInput c) (h : inputs t = some e) :
    runTrace c inputs t =
      some { originTick := t, token := e.token, word := run c e.word } := by
  simp only [runTrace, traceStep, h, runAt]

theorem trace_absent_iff (c : Config) (inputs : Nat → Option (TraceInput c)) (t : Nat) :
    runTrace c inputs t = none ↔ inputs t = none := by
  cases h : inputs t <;> simp [runTrace, traceStep, runAt, h]

theorem trace_present_iff (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) (o : TraceOutput) :
    runTrace c inputs t = some o ↔
      ∃ e, inputs t = some e ∧
        o = { originTick := t, token := e.token, word := run c e.word } := by
  cases h : inputs t <;> simp [runTrace, traceStep, runAt, h, eq_comm]

theorem trace_origin_exact (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) (o : TraceOutput) (h : runTrace c inputs t = some o) :
    o.originTick = t := by
  obtain ⟨e, _, rfl⟩ := (trace_present_iff c inputs t o).mp h
  rfl

theorem trace_no_loss (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) (e : TraceInput c) (h : inputs t = some e) :
    ∃ o, runTrace c inputs t = some o ∧ o.originTick = t ∧ o.token = e.token ∧
      o.word = publicSpec c e.word := by
  refine ⟨{ originTick := t, token := e.token, word := run c e.word },
    trace_present_exact c inputs t e h, rfl, rfl, ?_⟩
  exact run_eq_publicSpec c e.word

theorem trace_first_tick (c : Config) (inputs : Nat → Option (TraceInput c))
    (e : TraceInput c) (h : inputs 0 = some e) :
    runTrace c inputs 0 = some { originTick := 0, token := e.token, word := run c e.word } := by
  exact trace_present_exact c inputs 0 e h

theorem trace_no_spurious_output (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) (o : TraceOutput) (h : runTrace c inputs t = some o) :
    ∃ e, inputs t = some e ∧ o.token = e.token ∧ o.word = run c e.word := by
  obtain ⟨e, he, rfl⟩ := (trace_present_iff c inputs t o).mp h
  exact ⟨e, he, rfl, rfl⟩

theorem trace_no_duplicated_origin (c : Config) (inputs : Nat → Option (TraceInput c))
    (a b : Nat) (oa ob : TraceOutput)
    (ha : runTrace c inputs a = some oa) (hb : runTrace c inputs b = some ob)
    (sameOrigin : oa.originTick = ob.originTick) : a = b := by
  calc
    a = oa.originTick := (trace_origin_exact c inputs a oa ha).symm
    _ = ob.originTick := sameOrigin
    _ = b := trace_origin_exact c inputs b ob hb

theorem trace_strict_order (c : Config) (inputs : Nat → Option (TraceInput c))
    (a b : Nat) (oa ob : TraceOutput)
    (ha : runTrace c inputs a = some oa) (hb : runTrace c inputs b = some ob)
    (hab : a < b) : oa.originTick < ob.originTick := by
  rw [trace_origin_exact c inputs a oa ha, trace_origin_exact c inputs b ob hb]
  exact hab

theorem trace_current_event_locality (c : Config)
    (xs ys : Nat → Option (TraceInput c)) (t : Nat) (h : xs t = ys t) :
    runTrace c xs t = runTrace c ys t := by
  simp only [runTrace, h]

theorem trace_numerical_contract (c : Config) (inputs : Nat → Option (TraceInput c))
    (t : Nat) (e : TraceInput c) (o : TraceOutput)
    (hi : inputs t = some e) (ho : runTrace c inputs t = some o) :
    signedNumerator o.word = publicNumerator c e.word := by
  have he := trace_present_exact c inputs t e hi
  rw [he] at ho
  cases Option.some.inj ho
  exact numerical_contract c e.word

/- The finite-prefix interpreter retains every clock position, including absent
events. The extension theorem applies for arbitrary additional prefix lengths. -/
def tracePrefix (c : Config) (inputs : Nat → Option (TraceInput c)) :
    Nat → List (Option TraceOutput)
  | 0 => []
  | n + 1 => tracePrefix c inputs n ++ [runTrace c inputs n]

theorem trace_empty_prefix (c : Config) (inputs : Nat → Option (TraceInput c)) :
    tracePrefix c inputs 0 = [] := by
  rfl

theorem trace_prefix_length (c : Config) (inputs : Nat → Option (TraceInput c)) (n : Nat) :
    (tracePrefix c inputs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tracePrefix, ih]

theorem trace_prefix_consistency (c : Config) (inputs : Nat → Option (TraceInput c))
    (n extra : Nat) :
    ∃ tail, tracePrefix c inputs (n + extra) = tracePrefix c inputs n ++ tail := by
  induction extra with
  | zero => exact ⟨[], by simp⟩
  | succ extra ih =>
      obtain ⟨tail, htail⟩ := ih
      refine ⟨tail ++ [runTrace c inputs (n + extra)], ?_⟩
      change tracePrefix c inputs (n + extra) ++ [runTrace c inputs (n + extra)] =
        tracePrefix c inputs n ++ (tail ++ [runTrace c inputs (n + extra)])
      rw [htail, List.append_assoc]

theorem trace_prefix_locality (c : Config) (xs ys : Nat → Option (TraceInput c))
    (n : Nat) (h : ∀ t, t < n → xs t = ys t) :
    tracePrefix c xs n = tracePrefix c ys n := by
  revert h
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      have hp : tracePrefix c xs n = tracePrefix c ys n :=
        ih (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self n)))
      have he : runTrace c xs n = runTrace c ys n :=
        trace_current_event_locality c xs ys n (h n (Nat.lt_succ_self n))
      simp only [tracePrefix, hp, he]

def zeroInput (c : Config) : Input c :=
  ⟨0, pow2_pos _⟩

theorem all_configurations_productive (c : Config) (token t : Nat) :
    ∃ o, runTrace c (fun _ => some { token := token, word := zeroInput c }) t = some o ∧
      o.originTick = t ∧ o.token = token ∧ o.word = publicSpec c (zeroInput c) := by
  exact trace_no_loss c (fun _ => some { token := token, word := zeroInput c }) t
    { token := token, word := zeroInput c } rfl

theorem parameterized_zero_boundary (c : Config) :
    signedNumerator (run c (zeroInput c)) = -(Int.ofNat (2 ^ c.outputPred)) := by
  rw [numerical_contract]
  have hp : 0 < 2 ^ c.inputPred := pow2_pos _
  simp [publicNumerator, inputHalf, outputHalf, zeroInput, hp]

def midpointInput (p : Nat) : Input ⟨p, p⟩ :=
  ⟨2 ^ p, by
    have hp : 0 < 2 ^ p := pow2_pos _
    change 2 ^ p < 2 ^ (p + 1)
    rw [Nat.pow_succ]
    omega⟩

theorem parameterized_matching_midpoint (p : Nat) :
    signedNumerator (run ⟨p, p⟩ (midpointInput p)) = 0 := by
  rw [numerical_contract]
  simp [publicNumerator, inputHalf, outputHalf, midpointInput]

theorem default_boundaries :
    signedNumerator (run ⟨7, 7⟩ ⟨0, by decide⟩) = -128 ∧
    signedNumerator (run ⟨7, 7⟩ ⟨127, by decide⟩) = -1 ∧
    signedNumerator (run ⟨7, 7⟩ ⟨128, by decide⟩) = 0 ∧
    signedNumerator (run ⟨7, 7⟩ ⟨255, by decide⟩) = 127 := by
  decide

theorem default_raw_words :
    (run ⟨7, 7⟩ ⟨0, by decide⟩).raw = 128 ∧
    (run ⟨7, 7⟩ ⟨127, by decide⟩).raw = 255 ∧
    (run ⟨7, 7⟩ ⟨128, by decide⟩).raw = 0 ∧
    (run ⟨7, 7⟩ ⟨255, by decide⟩).raw = 127 := by
  decide

theorem wider_input_payload_alias :
    (0 : Nat) ≠ 128 ∧
    run ⟨8, 7⟩ ⟨0, by decide⟩ = run ⟨8, 7⟩ ⟨128, by decide⟩ ∧
    signedNumerator (run ⟨8, 7⟩ ⟨128, by decide⟩) = -128 := by
  decide

theorem narrower_input_sign_witness :
    signedNumerator (run ⟨6, 7⟩ ⟨0, by decide⟩) = -128 ∧
    signedNumerator (run ⟨6, 7⟩ ⟨64, by decide⟩) = 64 := by
  decide

/- These two results concern explicitly declared algebraic extensions; they do
not assert that the vendor admits a zero-width or oversized low Slice. -/
theorem empty_slice_algebraic_extension :
    signedNumerator (run ⟨0, 0⟩ ⟨0, by decide⟩) = -1 ∧
    signedNumerator (run ⟨0, 0⟩ ⟨1, by decide⟩) = 0 := by
  decide

theorem oversized_slice_algebraic_extension :
    signedNumerator (run ⟨1, 9⟩ ⟨0, by decide⟩) = -512 ∧
    signedNumerator (run ⟨1, 9⟩ ⟨3, by decide⟩) = 3 := by
  decide

theorem equal_payloads_keep_distinct_tokens :
    runAt ⟨8, 7⟩ 10 (some { token := 41, word := ⟨0, by decide⟩ }) ≠
    runAt ⟨8, 7⟩ 11 (some { token := 42, word := ⟨128, by decide⟩ }) := by
  decide

def distinguishingTrace (t : Nat) : Option (TraceInput ⟨8, 7⟩) :=
  if t = 0 then some { token := 41, word := ⟨0, by decide⟩ }
  else if t = 2 then some { token := 42, word := ⟨128, by decide⟩ }
  else none

theorem distinguishing_trace_prefix :
    tracePrefix ⟨8, 7⟩ distinguishingTrace 3 =
      [some { originTick := 0, token := 41, word := ⟨128, 8, true, 7⟩ },
       none,
       some { originTick := 2, token := 42, word := ⟨128, 8, true, 7⟩ }] := by
  decide

end CasperLean.XpsAdcConv
