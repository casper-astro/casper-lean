import CasperLean.Blocks.BusConvertProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- The explicit vectors with complex duplication enabled. -/
def busConvertComplexParams (lanes : List BusConvertLane) (latency : ℕ) (misc : Bool) : BusConvertP :=
  {(busConvertParams lanes latency misc) with cmplx := true}

/-- In complex mode every input and output lane is repeated for real and imaginary parts. -/
def busConvertComplexLanes (lanes : List BusConvertLane) : List BusConvertLane :=
  lanes.flatMap (fun l => [l,l])

private theorem bvcComplex_map (lanes : List BusConvertLane) (f : BusConvertLane → ℤ) :
    (busConvertComplexLanes lanes).map f = dup (lanes.map f) := by
  simp [busConvertComplexLanes,dup,List.map_flatMap,List.flatMap_map]

private theorem bvcComplex_length (lanes : List BusConvertLane) :
    (busConvertComplexLanes lanes).length = 2 * lanes.length := by
  simp [busConvertComplexLanes,List.length_flatMap,Nat.mul_comm]

private theorem bvcComplex_nonempty (lanes : List BusConvertLane) (hn : 0 < lanes.length) :
    0 < (busConvertComplexLanes lanes).length := by
  rw [bvcComplex_length]; omega

private theorem bvcComplex_valid (lanes : List BusConvertLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ l ∈ busConvertComplexLanes lanes, l.Valid := by
  intro l hl
  simp [busConvertComplexLanes] at hl
  exact hv l hl

private theorem busConvert_congr (p q : BusConvertP) (he : p.expand = q.expand)
    (hl : p.latency = q.latency) (hm : p.misc = q.misc) (ho : p.of = q.of) :
    busConvert p = busConvert q := by
  unfold busConvert
  rw [he, hl, hm, ho]

theorem busConvertComplexParams_expand (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    (busConvertComplexParams lanes L m).expand =
      (busConvertParams (busConvertComplexLanes lanes) L m).expand := by
  have he : lanes ≠ [] := by intro h; simp [h] at hn
  have he' : busConvertComplexLanes lanes ≠ [] := by
    intro h
    have hl := bvcComplex_nonempty lanes hn
    simp [h] at hl
  have hn' := bvcComplex_nonempty lanes hn
  have hr (f : BusConvertLane → ℤ) : repTo (lanes.map f) lanes.length = .ok (lanes.map f) :=
    repTo_of_length _ _ hn (by simp)
  have hr' (f : BusConvertLane → ℤ) :
      repTo ((busConvertComplexLanes lanes).map f) (busConvertComplexLanes lanes).length =
        .ok ((busConvertComplexLanes lanes).map f) :=
    repTo_of_length _ _ hn' (by simp)
  simp [BusConvertP.expand, busConvertComplexParams, busConvertParams, he, he',
    compCount_three, compCount_five]
  simp only [Bind.bind, Except.bind, hr, hr', Functor.map, Except.map]
  simp only [bvcComplex_map]


/-- Complex mode's real/imaginary pair expansion is the same generated
netlist as the non-complex explicit vector of repeated lanes. -/
theorem busConvertComplex_eq_explicit (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertComplexParams lanes L m) =
      busConvert (busConvertParams (busConvertComplexLanes lanes) L m) := by
  apply busConvert_congr
  · exact busConvertComplexParams_expand lanes L m hn
  · rfl
  · rfl
  · rfl

/-- Actual generator success in complex mode with the normal cleanup pass. -/
theorem busConvertComplex_generate (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) :
    busConvert (busConvertComplexParams lanes L m) =
      .ok (busConvertDrawing (busConvertComplexLanes lanes) L m) := by
  rw [busConvertComplex_eq_explicit lanes L m hn]
  exact busConvert_generate _ L m (bvcComplex_nonempty lanes hn)

/-- The packed data result for actual complex-mode generated converters. -/
theorem busConvertComplex_eval (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertComplexParams lanes L m) = .ok nl) : ∀ t,
    nl.eval inp f t .dout 1 = some (busConvertOutput (busConvertComplexLanes lanes) L x t) := by
  apply busConvert_eval (busConvertComplexLanes lanes) L m (bvcComplex_nonempty lanes hn)
    (bvcComplex_valid lanes hv) inp ty x hty hx f hf nl
  rw [← busConvertComplex_eq_explicit lanes L m hn]
  exact hg

/-- Complex generation and its all-cycle data contract. -/
theorem busConvertComplex_correct (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busConvert (busConvertComplexParams lanes L m) = .ok nl ∧ ∀ t,
      nl.eval inp f t .dout 1 = some (busConvertOutput (busConvertComplexLanes lanes) L x t) := by
  refine ⟨busConvertDrawing (busConvertComplexLanes lanes) L m,
    busConvertComplex_generate lanes L m hn, ?_⟩
  exact busConvertComplex_eval lanes L m hn hv inp ty x hty hx f hf _
    (busConvertComplex_generate lanes L m hn)

/-- The optional complex-mode miscellaneous channel has the configured latency. -/
theorem busConvertComplex_eval_misc (lanes : List BusConvertLane) (L : ℕ)
    (hn : 0 < lanes.length) (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertComplexParams lanes L true) = .ok nl) : ∀ t,
    nl.eval inp f t .misco 1 = some ⟨ty, delayed L 0 x t⟩ := by
  apply busConvert_eval_misc (busConvertComplexLanes lanes) L (bvcComplex_nonempty lanes hn)
    inp ty x hx f hf nl
  rw [← busConvertComplex_eq_explicit lanes L true hn]
  exact hg

/-- Every physical output field is its own encoded converted value. -/
theorem busConvertComplex_eval_field (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertComplexParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < (busConvertComplexLanes lanes).length) :
    (nl.eval inp f t .dout 1).map
      (fun v => field (busConvertOutputWidths (busConvertComplexLanes lanes)) v.bits i) =
      some (delayed L 0 (fun t => busConvertLaneWord (busConvertComplexLanes lanes) i (x t)) t) := by
  apply busConvert_eval_field (busConvertComplexLanes lanes) L m (bvcComplex_nonempty lanes hn)
    (bvcComplex_valid lanes hv) inp ty x hty hx f hf nl ?_ t i hi
  rw [← busConvertComplex_eq_explicit lanes L m hn]
  exact hg

/-- Decoding a physical complex-mode output field yields the signed,
requantized and overflow-fitted integer after the configured latency. -/
theorem busConvertComplex_eval_field_decoded_after (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertComplexParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < (busConvertComplexLanes lanes).length) (ht : L ≤ t) :
    (nl.eval inp f t .dout 1).map
      (fun v => ofBits true ((busConvertComplexLanes lanes)[i]'hi).outputWidth
        (field (busConvertOutputWidths (busConvertComplexLanes lanes)) v.bits i)) =
      some (fit ((busConvertComplexLanes lanes)[i]'hi).overflow true
        ((busConvertComplexLanes lanes)[i]'hi).outputWidth
        (requant ((busConvertComplexLanes lanes)[i]'hi).quant.mode
          (ofBits ((busConvertComplexLanes lanes)[i]'hi).input.signed
            ((busConvertComplexLanes lanes)[i]'hi).input.width
            (field (busConvertInputWidths (busConvertComplexLanes lanes)) (x (t-L)) i))
          ((busConvertComplexLanes lanes)[i]'hi).input.bp
          ((busConvertComplexLanes lanes)[i]'hi).outputBp)) := by
  apply busConvert_eval_field_decoded_after (busConvertComplexLanes lanes) L m
    (bvcComplex_nonempty lanes hn) (bvcComplex_valid lanes hv) inp ty x hty hx f hf nl ?_ t i hi ht
  rw [← busConvertComplex_eq_explicit lanes L m hn]
  exact hg

/-- All packed complex-mode output bits are zero before the latency elapses. -/
theorem busConvertComplex_eval_startup (lanes : List BusConvertLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hty : ty.w = (busConvertInputWidths (busConvertComplexLanes lanes)).sum)
    (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 5 ≤ f)
    (nl : Netlist BV) (hg : busConvert (busConvertComplexParams lanes L m) = .ok nl)
    (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some
      ⟨{w := (busConvertOutputWidths (busConvertComplexLanes lanes)).sum}, 0⟩ := by
  apply busConvert_eval_startup (busConvertComplexLanes lanes) L m (bvcComplex_nonempty lanes hn)
    (bvcComplex_valid lanes hv) inp ty x hty hx f hf nl ?_ t ht
  rw [← busConvertComplex_eq_explicit lanes L m hn]
  exact hg

end Casper.Blocks
