import CasperLean.Candidates

namespace Casper.Polynomial.Client

example (r : Casper.Polynomial.Resolved) (p : Casper.Polynomial.Profile)
    (i : Casper.Polynomial.Inputs α) (h : Casper.Polynomial.WellTypedInputs i)
    (t : Int) :
    Casper.Polynomial.executeTyped r p i t = Casper.Polynomial.publicSpec r p i t :=
  Casper.Polynomial.executeTyped_contract r p i h t

example (c : Casper.Polynomial.ActiveConfig) (p : Casper.Polynomial.Profile)
    (i : Casper.Polynomial.Inputs α) (f : Casper.Polynomial.InputFormats)
    (h : Casper.Polynomial.InputsHaveFormats i f)
    (node : Casper.Polynomial.Circuit) (t : Int) (w : Casper.Polynomial.Word)
    (hw : Casper.Polynomial.evaluateWord c p i node t = some w) :
    w.format = Casper.Polynomial.circuitFormat c p f node :=
  Casper.Polynomial.evaluateWord_format c p i f h node t w hw

example (r : Casper.Polynomial.Resolved) (p : Casper.Polynomial.Profile)
    (i : Casper.Polynomial.Inputs α) (t : Int) :
    Casper.Polynomial.execute r p i t = Casper.Polynomial.publicSpec r p i t :=
  Casper.Polynomial.execute_contract r p i t

example (c : Casper.Polynomial.ActiveConfig) (p : Casper.Polynomial.Profile)
    (i : Casper.Polynomial.Inputs α) (t : Int) :
    (Casper.Polynomial.executeActive c p i t).values.length = c.nPolys :=
  Casper.Polynomial.public_output_shape c p i t

example : Casper.Polynomial.resolve Casper.Polynomial.maskDefaults =
    .ok .bypass := Casper.Polynomial.mask_default_bypass

example (c : ActiveConfig) (p : Profile) (i : Inputs α) (h : WellTypedInputs i)
    (j : Nat) (e : Int) :
    executeValueTyped c p i j (e + ((activeDegree c + 1) * c.multLatency + c.convLatency : Nat)) =
      eventValue c p i j (activeDegree c) e :=
  typed_event_delivery c p i h j e

example :
    [quantPopup .truncate, quantPopup .nearestAway, quantPopup .nearestEven] =
      ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: even values)"] ∧
    [overflowPopup .wrap, overflowPopup .saturate, overflowPopup .error] =
      ["Wrap", "Saturate", "Error"] := by decide

example : convertOptions .nearestEven .error =
    ("Round  (unbiased: Even Values)", "Flag as error") := by decide

example (args : List Argument) (old : Cache) (hash : Key → Nat) :
    initializeBlock {} old hash (.degree "double" .fractional :: args) = (.degreeError, old) :=
  invalid_degree_unchanged _ _ _ _ rfl (by intro n; simp [readDegree])

example (p : Params) (h : p.degree < 0) :
    resolve p = .error .invalidDegree ∧ plan p = none := negative_degree_rejected p h

example (c : ActiveConfig) (p q n m : Nat) (hn : n ≤ activeDegree c) (hm : m ≤ activeDegree c)
    (he : coefficientPort c.degree p n = coefficientPort c.degree q m) : p = q ∧ n = m :=
  active_ports_unique c p q n m hn hm he

example (args : List Argument) (hash : Key → Nat) :
    sameState (saveState false hash (stateArgs (.degree "single" (.integer 3) :: args))) hash
      (stateArgs (.degree "double" (.integer 3) :: args)) = false := by
  apply Bool.eq_false_iff.mpr
  simp [ne_eq, saved_hit_iff]

end Casper.Polynomial.Client
