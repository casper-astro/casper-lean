/- Exact fixed truncate/wrap scalar mask emitted by butterfly for bus_addsub. -/
import CasperLean.Blocks.BusAddsubComplexRunProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exactly the source's singleton output controls and n-wide input widths. -/
def busAddsubButterflyParams (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool) (L : ℕ) : BusAddsubP :=
  ⟨[if sub then 1 else 0],List.replicate n (wi : ℤ),[bpi],[1],
    List.replicate n (wb : ℤ),[bpb],[1],[wb+1],[bpb],[1],[0],[0],
    L,false,true,false,false,false⟩

/-- One signed component with the source's hardcoded truncate and wrap choices. -/
def busAddsubButterflyLane (wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool) : BusAddsubLane :=
  ⟨⟨wi,bpi,true⟩,⟨wb,bpb,true⟩,wb+1,bpb,true,sub,.truncate,.wrap⟩

/-- Nonempty exact butterfly component vector before complex real/imag duplication. -/
def busAddsubButterflyLanes (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool) : List BusAddsubLane :=
  List.replicate n (busAddsubButterflyLane wi wb bpi bpb sub)

private theorem bab_count (n : ℕ) (hn : 0 < n) :
    ([n,1,1,n,1,1,1,1,1,1,1,1] : List ℕ).eraseDups.mergeSort (· ≤ ·) =
      (if n = 1 then [1] else [1,n]) := by
  by_cases h : n = 1
  · subst n; simp [List.eraseDups_cons]
  · have hne : 1 ≠ n := Ne.symm h
    simp [List.eraseDups_cons,hne,h]
    omega

/-- The scalar quantization vector is exactly length n only for this fixed
`[0]` mask: the source replicates it by the overflow vector's length. -/
private theorem bab_quant (n : ℕ) :
    (List.replicate (n / 1) ([0] : List ℤ)).flatten = List.replicate n 0 := by
  simp

/-- Source scalar form equals full explicit complex lane parameters at the actual generator. -/
theorem busAddsubButterfly_eq_explicit (n wi wb : ℕ) (hn : 0 < n)
    (bpi bpb : ℤ) (sub : Bool) (L : ℕ) :
    busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L) =
      busAddsub (busAddsubComplexParams (busAddsubButterflyLanes n wi wb bpi bpb sub) L false) := by
  have hr (v : ℤ) : repTo (List.replicate n v) n = .ok (List.replicate n v) :=
    repTo_of_length _ _ hn (by simp)
  have hcnt := bab_count n hn
  by_cases h1 : n = 1
  · subst n
    simp [busAddsubButterflyParams,busAddsubComplexParams,busAddsubParams,
      busAddsubButterflyLanes,busAddsubButterflyLane,BusAddsubLane.opCode,
      BusAddsubLane.typeCode,BusAddsubLane.overflowCode,BusAddsubQuant.code]
  · have hmax : max n 1 = n := by omega
    simp only [busAddsubButterflyParams,busAddsubComplexParams,busAddsubParams,
      busAddsubButterflyLanes,busAddsubButterflyLane,List.map_replicate,
      BusAddsubLane.opCode,BusAddsubLane.typeCode,BusAddsubLane.overflowCode,
      BusAddsubQuant.code]
    have he : ([n,n,n,n,n,n,n,n,n,n,n,n] : List ℕ).eraseDups = [n] := by
      simp [List.eraseDups_cons]
    have hrep (z : ℤ) : List.replicate n z ≠ [0] := by
      intro h
      have hl := congrArg List.length h
      simp only [List.length_replicate, List.length_singleton] at hl
      omega
    have hge : ¬1 > n := by omega
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    simp only [busAddsub, List.length_replicate,
      List.length_cons, List.length_nil, List.head?_cons,
      List.cons_append, List.nil_append, hcnt, h1, he,
      List.mergeSort_singleton, List.foldl_cons, List.foldl_nil,
      Nat.zero_max, max_self, hmax, Nat.mod_one, Nat.mod_self,
      Nat.div_self hn, hn0, List.replicate_one, List.flatten_cons, List.flatten_nil,
      List.append_nil,
      repTo_singleton, hr, bab_quant, hrep,
      hge, Nat.cast_add, Nat.cast_one,
      Bool.false_eq_true, false_or, false_and, true_and,
      Nat.reduceAdd, Nat.lt_irrefl, Nat.one_ne_zero,
      show ¬ (1 : ℕ) > 2 by decide,
      show ¬ (1 : ℕ) = 2 by decide,
      ne_eq, not_true_eq_false, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]

/-- The signed widths and binary points admitted by the two generated splitters. -/
theorem busAddsubButterflyLane_valid (wi wb : ℕ) (bpi bpb : ℤ)
    (hwi : 0 < wi) (hwb : 0 < wb) (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (sub : Bool) : (busAddsubButterflyLane wi wb bpi bpb sub).Valid := by
  simp [busAddsubButterflyLane,BusAddsubLane.Valid,BusExpandLane.Valid]
  omega

theorem busAddsubButterflyLanes_valid (n wi wb : ℕ) (bpi bpb : ℤ)
    (hwi : 0 < wi) (hwb : 0 < wb) (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (sub : Bool) :
    ∀ l ∈ busAddsubButterflyLanes n wi wb bpi bpb sub, l.Valid := by
  intro l hl
  simp only [busAddsubButterflyLanes, List.mem_replicate] at hl
  exact (hl.2 ▸ busAddsubButterflyLane_valid wi wb bpi bpb hwi hwb hbpi hbpb sub)

/-- The actual scalar Butterfly mask yields the explicit paired component drawing. -/
theorem busAddsubButterfly_generate (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb) :
    busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L) =
      .ok (busAddsubDrawing
        (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)) L false) := by
  rw [busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact busAddsubComplex_generate _ L false (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub)

/-- Full actual runner semantics of the scalar-mask Butterfly add/sub block. -/
theorem busAddsubButterfly_sem (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L)) ins T =
      busAddsubRunStreams
        (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)) L false ins T := by
  rw [busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact busAddsubComplex_sem _ L false (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub) fuel ins T

/-- Fixed-type finite-prefix packed result, including the actual primitive delay. -/
theorem busAddsubButterfly_sem_value (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T)
    (hwA : tyA.w = (busAddsubWidthsA
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hwB : tyB.w = (busAddsubWidthsB
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busAddsubOutput
        (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)) L x y t) := by
  rw [busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact busAddsubComplex_sem_value _ L false
    (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub)
    fuel T t ins tyA tyB x y ht hwA hwB hx hy

/-- Each real or imaginary field has the exact delayed encoded add/sub word. -/
theorem busAddsubButterfly_sem_field (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T)
    (hi : i < (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)).length)
    (hwA : tyA.w = (busAddsubWidthsA
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hwB : tyB.w = (busAddsubWidthsB
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let ls := busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)
    (((Netlist.sem fuel (busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => Casper.field (busAddsubOutputWidths ls) v.bits i) =
      some (delayed L 0 (fun s => busAddsubLaneWord ls i (x s) (y s)) t) := by
  dsimp only
  rw [busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact busAddsubComplex_sem_field _ L false
    (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub)
    fuel T t i ins tyA tyB x y ht hi hwA hwB hx hy

/-- The Butterfly add/sub packed data has zero bits before its latency fills. -/
theorem busAddsubButterfly_sem_startup (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L)
    (hwA : tyA.w = (busAddsubWidthsA
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hwB : tyB.w = (busAddsubWidthsB
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busAddsubOutputWidths
        (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum},0⟩ := by
  rw [busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact busAddsubComplex_sem_startup _ L false
    (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub)
    fuel T t ins tyA tyB x y ht hstart hwA hwB hx hy

/-- After fill, every selected signed component decodes to its fitted sum or difference. -/
theorem busAddsubButterfly_sem_decoded_after (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (fuel T t i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (ht : t ≤ T)
    (hi : i < (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)).length)
    (hfill : L ≤ t)
    (hwA : tyA.w = (busAddsubWidthsA
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hwB : tyB.w = (busAddsubWidthsB
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let ls := busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)
    (((Netlist.sem fuel (busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => ofBits (ls[i]'hi).outputSigned (ls[i]'hi).outputWidth
        (field (busAddsubOutputWidths ls) v.bits i)) =
      some (fit (ls[i]'hi).overflow (ls[i]'hi).outputSigned (ls[i]'hi).outputWidth
        (requant (ls[i]'hi).quant.mode
          (addSubExact (ls[i]'hi).subtract (busAddsubFieldA ls (x (t-L)) i)
            (busAddsubFieldB ls (y (t-L)) i))
          (max (busAddsubFieldA ls (x (t-L)) i).ty.bp
               (busAddsubFieldB ls (y (t-L)) i).ty.bp) (ls[i]'hi).outputBp)) := by
  dsimp only
  rw [busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact busAddsubComplex_sem_decoded_after _ L false
    (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub)
    fuel T t i ins tyA tyB x y ht hi hfill hwA hwB hx hy

/-- The generated child output port carries the same finite-prefix value. -/
theorem busAddsubButterfly_out_value (n wi wb : ℕ) (bpi bpb : ℤ) (sub : Bool)
    (L : ℕ) (hn : 0 < n) (hwi : 0 < wi) (hwb : 0 < wb)
    (hbpi : bpi ≤ wi) (hbpb : bpb ≤ wb)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (tyA tyB : Ty) (x y : ℕ → ℕ)
    (hwA : tyA.w = (busAddsubWidthsA
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hwB : tyB.w = (busAddsubWidthsB
      (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub))).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ t, inp 2 s = some ⟨tyB,y s⟩)
    (nl : Netlist BA)
    (hg : busAddsub (busAddsubButterflyParams n wi wb bpi bpb sub L) = .ok nl) :
    nl.out inp fuel 1 t =
      some (busAddsubOutput
        (busAddsubComplexLanes (busAddsubButterflyLanes n wi wb bpi bpb sub)) L x y t) := by
  apply busAddsubComplex_out_value _ L false
    (by simp [busAddsubButterflyLanes]; omega)
    (busAddsubButterflyLanes_valid n wi wb bpi bpb hwi hwb hbpi hbpb sub)
    inp fuel t tyA tyB x y hwA hwB hx hy nl
  rw [← busAddsubButterfly_eq_explicit n wi wb hn bpi bpb sub L]
  exact hg

end Casper.Blocks
