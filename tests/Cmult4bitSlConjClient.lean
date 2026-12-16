import CasperLean.Candidates

namespace Casper.Cmult4bitSlConj.PublicClient
open Casper.Cmult4bitSlConj

example (f : Formats) (c : Config) (xs : Trace Input) (t : Nat) :
    runOut f c xs t = if totalLatency c ≤ t then
      (xs (t - totalLatency c)).map (specSample f (t - totalLatency c)) else none :=
  run_contract f c xs t

example (f : Formats) (c : Config) (xs : Trace Input) (t : Nat) :
    runState f c xs t = stateAt f c xs t := run_state_contract f c xs t

example (f : Formats) (c : Config) (xs : Trace Input) (t : Nat)
    (x : Input) (hx : xs t = some x) :
    runOut f c xs (t + totalLatency c) = some (specSample f t x) :=
  input_delivery f c xs t x hx

example (f : Formats) (x : Values) :
    addChildren f (mulChildren x) = publicSpec f x := arithmetic_contract f x

example (f : PortFormat) (x : BitVec f.width) :
    BitVec.ofInt f.width (decodeWord f x) = x := decode_roundtrip f x

example (point : Int) (x : Values) (hx : signedFourbit x) (p : OutputPort) :
    (BitVec.ofInt 9 (publicSpec (uniformFormats 4 true point) x p)).toInt =
      publicSpec (uniformFormats 4 true point) x p := fourbit_nine_bit_packing point x hx p

example (f : Formats) (c : Config) (x : Input) (t u : Nat) (h : t ≠ u) :
    runOut f c (fun _ => some x) (t + totalLatency c) ≠
      runOut f c (fun _ => some x) (u + totalLatency c) :=
  equal_payload_distinct_events f c x t u h

example (f : Formats) (c : Config) (tokens : Nat → Nat)
    (xs : Trace (Words f)) (t : Nat) :
    runOut f c (wordInputs f tokens xs) t =
      if totalLatency c ≤ t then
        (xs (t - totalLatency c)).map (fun w =>
          Tagged.mk (t - totalLatency c) (tokens (t - totalLatency c))
            (publicSpec f (decodeWords f w)))
      else none := word_run_contract f c tokens xs t

example (point : Int) (c : Config) (tokens : Nat → Nat)
    (xs : Trace (Words (uniformFormats 4 true point))) (t : Nat)
    (w : Words (uniformFormats 4 true point)) (hw : xs t = some w) :
    ∃ y, runOut (uniformFormats 4 true point) c
      (wordInputs (uniformFormats 4 true point) tokens xs) (t + totalLatency c) = some y ∧
      y.origin = t ∧ y.token = tokens t ∧
      (∀ p, (BitVec.ofInt 9 (y.payload p)).toInt = y.payload p) :=
  signed_fourbit_word_delivery point c tokens xs t w hw

example (f : Formats) (c : Config) (t : Nat) :
    ∃ y, runOut f c (wordInputs f (fun k => k) (fun _ => some (zeroWords f)))
      (t + totalLatency c) = some y ∧
      y.origin = t ∧ y.token = t ∧ y.payload = (fun _ => 0) :=
  encoded_zero_productive f c t

example : routedWires = sourceWires := routing_matches_source
example : resolve (-1) (-2) = .error .negativeMultLatency := by rfl
example : resolve 0 (-2) = .error .negativeAddLatency := by rfl
example : resolve 0 0 = .ok ⟨0, 0⟩ := by rfl
example : resolve 0 3 = .ok ⟨0, 3⟩ := by rfl
example : resolve 4 0 = .ok ⟨4, 0⟩ := by rfl
example : resolve 4 3 = .ok ⟨4, 3⟩ := by rfl

end Casper.Cmult4bitSlConj.PublicClient
