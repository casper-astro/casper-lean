import CasperLean.Candidates

namespace Casper.ComplexConvert.PublicClient

example (q : Quant) (o : Overflow) (n : Nat) (hn : 0 < n)
    (bi bo x : Int) : ScalarContract q o n bi bo x (convertBits q o n bi bo x) :=
  convertBits_contract q o n hn bi bo x

example (c : Configuration) (h : Valid c) : c.toRaw.resolve = .ok c :=
  resolve_roundtrip c h

example (c : Configuration) (h : VendorDomain c) : c.nOut ≤ 4096 :=
  ((vendor_domain_exact c).mp h).2.2.1

example :
    VendorDomain { maskDefault with nOut := 17 } ∧
    VendorDomain { maskDefault with nOut := 4096 } ∧
    ¬ VendorDomain { maskDefault with nOut := 4097 } :=
  vendor_output_width_boundary

example (c : Configuration) (hc : Valid c) (ty : InputType)
    (hslice : c.nIn ≤ ty.width) (input : Nat → Word ty.width) (time : Nat) :
    SampleContract c ty.width input time (outputAt (sourceCircuit c ty) input time) :=
  complete_contract c hc ty hslice input time

example (c : Configuration) (hc : Valid c) (ty : InputType)
    (input : Nat → Word ty.width) (time : Nat) (i : Fin c.latency) :
    StateCellContract c ty.width input time i.val
      ((stateAt (sourceCircuit c ty) input time).1 i,
       (stateAt (sourceCircuit c ty) input time).2 i) :=
  state_contract c hc ty input time i

example (c : Configuration) (ty : InputType)
    (input : Nat → Word ty.width) (time event : Nat) :
    (outputAt (sourceCircuit c ty) input time).1.origin = some event ↔
      time = event + c.latency :=
  event_iff_delivery_time c ty input time event

example (c : Configuration) (hc : Valid c) (ty : InputType)
    (input : Nat → Word ty.width) (event : Nat) :
    EventContract c ty.width event (input event)
      (outputAt (sourceCircuit c ty) input (event + c.latency)) :=
  delivery c hc ty input event

example (latency event time : Nat) :
    Witnesses.publicBits (Witnesses.pulseConfig latency) Witnesses.pulseType
      (Witnesses.pulseInput event) time =
      if time = event + latency then 14 else 0 :=
  Witnesses.pulse_exact latency event time

example (width : Nat) (input : Word (width + width)) :
    input.val = (splitWord width (width + width) input).1.val * pow2 width +
      (splitWord width (width + width) input).2.val :=
  (intended_packed_input width input).2.2

example (c : Configuration) (hc : Valid c) :
    validate (readArgs (callback (evaluated c))) = .ok c := typed_roundtrip c hc

example (c : Configuration) (hc : Valid c) (ho : c.overflow = .flagError)
    (fs : Fields) (h : Hash) (lib : Bool) (old : Cache) :
    (converterParameters c).overflow = "Flag as error" :=
  (error_selection_contract fs h lib old c hc ho).2.2.1

example (fs : Fields) (h : Hash) (old : Cache) (lib : Bool) (a : Args) (e : Reject)
    (hr : validate (readArgs a) = .error e) :
    sourceInit "complex_convert" fs h lib old a = .rejected e :=
  rejection_before_cache fs h lib old a e hr

example (fs : Fields) (h : Hash) (a : Args) (hv : validateEmpty fs a = none) :
    sameState fs h ⟨some (storedData h false (rowCell a) a),true⟩ a = .ok true :=
  (save_roundtrip fs h a hv).1

end Casper.ComplexConvert.PublicClient
