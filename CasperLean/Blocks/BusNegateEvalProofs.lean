/- Generated bus-negate data, startup and misc contracts using actual nested runners. -/
import CasperLean.Blocks.BusNegateOutputProofs
import CasperLean.Core.RegisteredCombLemmas
import CasperLean.Core.UserArithmeticProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

private theorem bn_inputs_valid (lanes : List BusNegateLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busNegateInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact hv l hl

private theorem bn_eval_split (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ) (g t i : ℕ) (hi : i < lanes.length)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : inp 1 t = some ⟨ty,x⟩) :
    (busNegateDrawing lanes L m).eval inp (g+2) t .debus (i+1) =
      some ⟨{w := (lanes[i]'hi).width, arith := .signed, bp := (lanes[i]'hi).bp},
        field (busNegateWidths lanes) x i⟩ := by
  apply Netlist.eval_lib_unary_value _ inp (bn_prim_debus lanes L m)
    (bn_driver_debus lanes L m) (g+1) t (i+1) ⟨ty,x⟩
  · rw [Netlist.eval_inport _ inp (bn_prim_din lanes L m)]
    exact hx
  · intro ins hins
    have h := busExpand_sem_value (busNegateInputs lanes) (by simpa [busNegateInputs] using hn)
      (bn_inputs_valid lanes hv) i 64 t t (by simpa [busNegateInputs] using hi) (by omega)
      ins ⟨ty,x⟩ (by simpa [busExpandWidths,busNegateInputs,busNegateWidths,List.map_map,
        Function.comp_def] using hw) hins
    simpa [busNegateDebus,busNegateInputs,busNegateWidths,busExpandWidths,
      BusExpandLane.ty,List.map_map,Function.comp_def] using h

private theorem bn_comb_neg (lanes : List BusNegateLane) (L i : ℕ) (hi : i < lanes.length) (x : ℕ) :
    (Prim.negate (lanes[i]'hi).width (lanes[i]'hi).bp (lanes[i]'hi).overflow L).evalComb
      [⟨{w := (lanes[i]'hi).width, arith := .signed, bp := (lanes[i]'hi).bp},
        field (busNegateWidths lanes) x i⟩] =
      some ⟨{w := (lanes[i]'hi).width, arith := .signed, bp := (lanes[i]'hi).bp},
        busNegateLaneBits lanes i x⟩ := by
  rw [Prim.evalComb_negate]
  simp [negateValue,TV.val,busNegateLaneBits,List.getElem?_eq_getElem hi,requant_same]

private theorem bn_eval_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (g t i : ℕ) (hi : i < lanes.length) :
    (busNegateDrawing lanes L m).eval inp (g+3) t (.neg (i+1)) 1 =
      some (busNegateLaneValue lanes L x t i) := by
  have h := Netlist.eval_unary_delayed (busNegateDrawing lanes L m) inp
    (bn_prim_neg lanes L m i hi) (bn_driver_neg lanes L m i hi)
    rfl rfl rfl (by intro n he; cases he) (g+2)
    (fun s => ⟨{w := (lanes[i]'hi).width, arith := .signed, bp := (lanes[i]'hi).bp},
      field (busNegateWidths lanes) (x s) i⟩)
    {w := (lanes[i]'hi).width, arith := .signed, bp := (lanes[i]'hi).bp}
    (fun s => busNegateLaneBits lanes i (x s))
    (fun s => bn_eval_split lanes L m hn hv inp ty (x s) g s i hi hw (hx s))
    (fun s => bn_comb_neg lanes L i hi (x s)) t 1
  simpa [busNegateLaneValue,List.getElem?_eq_getElem hi,Prim.latency] using h

private theorem bn_eval_out (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (g t : ℕ) :
    (busNegateDrawing lanes L m).eval inp (g+5) t .dout 1 =
      some (busNegateOutput lanes L x t) := by
  rw [Netlist.eval_outport _ inp (bn_prim_dout lanes L m) (bn_driver_dout lanes L m)]
  apply Netlist.eval_lib_values _ inp (bn_prim_bussify lanes L m) (g+3) t 1
    (busNegateLaneValue lanes L x t)
  · intro i hi
    rw [bn_driver_bussify lanes L m i hi]
    exact bn_eval_neg lanes L m hn hv inp ty x hw hx g t i hi
  · intro ins hins
    simpa [busNegateOutput,List.map_map,Function.comp_def] using
      busCreate_sem_value lanes.length hn 64 t t ins (busNegateLaneValue lanes L x t) (by omega) hins

/-- Every lane of the generated bus is its signed negation with the requested
wrap/saturation, registered by the requested latency and initialized to zero.
Input words may have unrestricted raw bits; actual splitting masks each field. -/
theorem busNegate_correct (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 5 ≤ f) :
    ∃ nl, busNegate (busNegateParams lanes L m) = .ok nl ∧
      ∀ t, nl.eval inp f t .dout 1 = some (busNegateOutput lanes L x t) := by
  refine ⟨busNegateDrawing lanes L m, busNegate_eq lanes L m hn hv, ?_⟩
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5, by omega⟩
  exact fun t => bn_eval_out lanes L m hn hv inp ty x hw hx g t

theorem busNegate_eval (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateParams lanes L m) = .ok nl) (t : ℕ) :
    nl.eval inp f t .dout 1 = some (busNegateOutput lanes L x t) := by
  rw [busNegate_eq lanes L m hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5, by omega⟩
  exact bn_eval_out lanes L m hn hv inp ty x hw hx g t

theorem busNegate_eval_field (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateParams lanes L m) = .ok nl) (t i : ℕ) (hi : i < lanes.length) :
    (nl.eval inp f t .dout 1).map (fun v => field (busNegateWidths lanes) v.bits i) =
      some (delayed L 0 (fun s => busNegateLaneBits lanes i (x s)) t) := by
  rw [busNegate_eval lanes L m hn hv inp ty x hw hx f hf nl hg t]
  simp only [Option.map_some,busNegateOutput_field lanes L x t i hi]

theorem busNegate_eval_field_decoded_after (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateParams lanes L m) = .ok nl)
    (t i : ℕ) (hi : i < lanes.length) (ht : L ≤ t) :
    (nl.eval inp f t .dout 1).map (fun v => ofBits true (lanes[i]'hi).width
      (field (busNegateWidths lanes) v.bits i)) =
      some (fit (lanes[i]'hi).overflow true (lanes[i]'hi).width
        (-ofBits true (lanes[i]'hi).width (field (busNegateWidths lanes) (x (t-L)) i))) := by
  rw [busNegate_eval lanes L m hn hv inp ty x hw hx f hf nl hg t]
  simp only [Option.map_some]
  rw [busNegateOutput_field_decoded_after lanes L x t i hi ht
    (hv lanes[i] (List.getElem_mem hi)).1]

theorem busNegate_eval_startup (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hw : ty.w = (busNegateWidths lanes).sum) (hx : ∀ t, inp 1 t = some ⟨ty,x t⟩)
    (f : ℕ) (hf : 5 ≤ f) (nl : Netlist BN)
    (hg : busNegate (busNegateParams lanes L m) = .ok nl) (t : ℕ) (ht : t < L) :
    nl.eval inp f t .dout 1 = some ⟨{w := (busNegateWidths lanes).sum},0⟩ := by
  rw [busNegate_eval lanes L m hn hv inp ty x hw hx f hf nl hg t,
    busNegateOutput_startup lanes L x t ht]

/-- The optional miscellaneous channel is delayed independently of the data path. -/
theorem busNegate_eval_misc (lanes : List BusNegateLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (inp : ℕ → ℕ → Option TV) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ t, inp 2 t = some ⟨ty,x t⟩) (f : ℕ) (hf : 3 ≤ f)
    (nl : Netlist BN) (hg : busNegate (busNegateParams lanes L true) = .ok nl) (t : ℕ) :
    nl.eval inp f t .misco 1 = some ⟨ty,delayed L 0 x t⟩ := by
  rw [busNegate_eq lanes L true hn hv] at hg
  cases Except.ok.inj hg
  obtain ⟨g,rfl⟩ : ∃ g, f = g+3 := ⟨f-3, by omega⟩
  rw [Netlist.eval_outport _ inp (bn_prim_misco lanes L) (bn_driver_misco lanes L)]
  apply Netlist.eval_delay_delayed _ inp (bn_prim_dmisc lanes L)
    (bn_driver_dmisc lanes L) (g+1) _ t 1
  intro s
  rw [Netlist.eval_inport _ inp (bn_prim_misci lanes L)]
  exact hx s

end Casper.Blocks
