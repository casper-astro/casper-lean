import CasperLean.Candidates

/- Public-client compile target; no private or implementation-only import. -/
namespace Casper.PfbCoeffGen.PublicClient

open Casper.PfbCoeffGen
open Casper.PfbCoeffGen.Runtime

theorem graph_has_public_contract (c : Config) (convert : CoeffExpr → BitVec c.width)
    (initial : α) (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    Bridge.executeGraph c (Bridge.sourceGraph c) convert initial din sync t =
      some (publicSpec c (resolvedROM c convert) initial din sync t) :=
  Bridge.execute_source_refines_publicSpec c convert initial din sync t

theorem all_clock_outputs (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    run c rom initial din sync t = publicSpec c rom initial din sync t :=
  run_eq_publicSpec c rom initial din sync t

theorem every_input_is_delivered (c : Config) (rom : ROM c) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    (run c rom initial din sync (t + c.latency)).dout = din t :=
  (delivery c rom initial din sync t).1

theorem coefficients_decode (c : Config) (rom : ROM c) (address : Nat) :
    unpackWords c.width c.taps (packed c (tapWords c rom address)).toNat =
      tapWords c rom address :=
  packed_output_decodes c rom address

theorem raw_domain_is_explicit (r : RawConfig) :
    resolveRaw r = some r.toConfig ↔ r.modelAdmissible :=
  resolve_raw_exact_domain r

theorem exact_public_ports : publicInputs = [("din", 1), ("sync", 2)] ∧
    publicOutputs = [("dout", 1), ("sync_out", 2), ("coeff", 3)] :=
  source_public_interface

theorem sample_origin : coordinate maskDefaults 0 = -15/8 := first_default_coordinate

theorem sample_center (c : Config) (j : Nat) :
    coordinate c j = ((c.fwidthNumerator : Rat) / c.fwidthDenominator) *
      (((j : Rat) + 1/2) / (2 ^ c.pfbSize : Nat) - (c.taps : Rat) / 2) :=
  coordinate_half_sample c j

theorem legacy_window_on_matlab_success (o : Window.Math) (custom : Window.Custom)
    (native : String → Nat → Window.Attempt (List Rat)) (m : Nat)
    (win s : List Rat) (ix : List Nat) (py : Unit → Option (List Rat))
    (ok : native "bohmanwin" m = .ok win) :
    Window.calculate o custom "bohamwin" m native (.ok s) py false ix =
      .ok (ix.map (fun i => if i = 0 then none else (win.zipWith (· * ·) s)[i-1]?)) :=
  Window.native_window_success o custom "bohamwin" m native win s py ix ok

theorem creation_order (ctx : Mask.Context) (c : Config) (p : Period) :
    (Mask.trace ctx c p).filterMap Mask.creation =
      (Bridge.graphFor c p).blocks.map (fun b => (b, Mask.reuse ctx.drawing b)) :=
  Mask.trace_creations ctx c p

theorem per_tap_requests (d : Mask.Drawing) (c : Config) (i : Nat) :
    (Mask.tapEvents d c i).filterMap Mask.creation =
      [SourceNode.fanDelay i, .rom i, .reinterpret i].map (fun n =>
        (child c n, Mask.reuse d (child c n))) :=
  Mask.tap_creations d c i

theorem zero_axis_validation (ctx : Mask.Context) (args : Mask.Args)
    (hs : (ctx.env "PFBSize").expression ≠ "")
    (he : (ctx.env "PFBSize").reeval = .ok (Mask.scalar 2)) :
    Mask.initializeBlock ctx (Mask.text "PFBSize" :: Mask.empty .single 0 2 :: args) =
      .invalid "PFBSize" "casper:emptyMaskParamError" :=
  Mask.empty_field_rechecked ctx .single 0 2 (Or.inl rfl) args hs he

theorem empty_arrays (v : Mask.Value) :
    Mask.isEmpty v = true ↔ 0 ∈ Mask.size v :=
  Mask.empty_iff_zero_axis v

theorem empty_columns (k : Mask.Numeric) (n : Nat) :
    Mask.isEmpty (Mask.empty k n 0) = true :=
  (Mask.empty_matrix k n 0).mpr (Or.inr rfl)

theorem opposite_infinities_miss :
    Mask.sameValues (Mask.snapshot [.numeric .double [1,1] [⟨.posInf, none⟩]])
      (Mask.snapshot [.numeric .double [1,1] [⟨.negInf, none⟩]]) = false :=
  Mask.signed_infinities.2.2.2.2

theorem unique_direct_handles (p n : String) (hits : List Mask.Hit) :
    (Mask.handles p n hits).Nodup :=
  Mask.handles_nodup p n hits

theorem repeated_child (p n : String) (h : Nat) :
    Mask.handles p n [⟨p,n,true,h⟩, ⟨p,n,true,h⟩] = [h] :=
  Mask.repeated_hit p n h

end Casper.PfbCoeffGen.PublicClient
