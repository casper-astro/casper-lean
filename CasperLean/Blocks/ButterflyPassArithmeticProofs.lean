/- Bit-exact signed component arithmetic for the generated pass-through butterfly. -/
import CasperLean.Blocks.ButterflyPassOutputProofs
import CasperLean.Core.UserArithmeticProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.Convert

private theorem bpa_fit_ofBits (o : Ovf) (w b : ℕ) (hw : 0 < w)
    (hb : b < 2^w) : fit o true w (ofBits true w b) = ofBits true w b := by
  obtain ⟨hlo,hhi⟩ := ofBits_signed_bounds w b hw hb
  cases o with
  | saturate =>
    simp [fit,lo,hi] at *
    omega
  | wrap =>
    have hbZ : (b:ℤ) < (2:ℤ)^w := by exact_mod_cast hb
    have hmodb : (b:ℤ) % (2:ℤ)^w = b := Int.emod_eq_of_lt (by omega) hbZ
    by_cases hsgn : 2^(w-1) ≤ b
    · have hsgnZ : (2:ℤ)^(w-1) ≤ (b:ℤ) := by exact_mod_cast hsgn
      simp [fit,ofBits,hsgn,hw]
      rw [hmodb]
      simp [hsgnZ]
    · have hsgnZ : ¬(2:ℤ)^(w-1) ≤ (b:ℤ) := by exact_mod_cast hsgn
      simp [fit,ofBits,hsgn,hw]
      rw [hmodb]
      simp [hsgnZ]

private theorem bpa_convert_word_id (o : Ovf) (q : BusConvertQuant)
    (w b : ℕ) (bp : ℤ) (hw : 0 < w) (hb : b < 2^w) :
    toBits w (fit o true w (requant q.mode (ofBits true w b) bp bp)) = b := by
  rw [requant_same, bpa_fit_ofBits o w b hw hb, toBits_ofBits]
  exact Nat.mod_eq_of_lt hb

/-- Matching input and output formats make every actual converter lane a
bitwise identity after its configured register latency. -/
theorem butterflyPass_data_component_identity (p : ButterflyP)
    (qc : BusConvertQuant) (ov : Ovf) (x y : ℕ → ℕ)
    (t i : ℕ) (hi : i < 4*p.nInputs) :
    let w := p.inputBitWidth+1
    let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs w w
      p.binPtIn p.binPtIn qc ov) p.convLatency (butterflyPassConcatBits p x y) t
    field (List.replicate (4*p.nInputs) w) z.bits i =
      delayed p.convLatency 0 (fun s => field (List.replicate (4*p.nInputs) w)
        (butterflyPassConcatBits p x y s) i) t := by
  dsimp only
  rw [butterflyPass_data_component p qc ov x y t i hi]
  apply congrArg (fun f => delayed p.convLatency 0 f t)
  funext s
  apply bpa_convert_word_id ov qc _ _ p.binPtIn (by omega)
  have hget : (List.replicate (4*p.nInputs) (p.inputBitWidth+1)).getD i 0 =
      p.inputBitWidth+1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  unfold Casper.field
  rw [hget]
  exact Nat.mod_lt _ (by positivity)

private theorem bpa_field_replicate (n w x i : ℕ) (hi : i < n) :
    field (List.replicate n w) x i = x / 2^((n-i-1)*w) % 2^w := by
  have hget : (List.replicate n w).getD i 0 = w := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  simp only [Casper.field,hget,List.drop_replicate,List.sum_replicate]
  congr 1

private theorem bpa_mod_div_low (x e f w : ℕ) (h : e+w ≤ f) :
    (x % 2^f) / 2^e % 2^w = x / 2^e % 2^w := by
  have heq : f = e + (f-e) := by omega
  rw [heq,pow_add,Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by omega)

private theorem bpa_field_half (m w x k i : ℕ) (hk : k < 2) (hi : i < m) :
    field (List.replicate m w) (field [m*w,m*w] x k) i =
      field (List.replicate (2*m) w) x (k*m+i) := by
  have heq : m*w = (m-i-1)*w + (i+1)*w := by
    rw [← add_mul]
    congr 1
    omega
  have hle : (m-i-1)*w + w ≤ m*w := by
    rw [heq]
    have hwi : w ≤ (i+1)*w := by
      simpa using Nat.mul_le_mul_right w (by omega : 1 ≤ i+1)
    omega
  interval_cases k
  · simp only [zero_mul,zero_add]
    rw [bpa_field_replicate m w _ i hi,
      bpa_field_replicate (2*m) w _ i (by omega)]
    change (x / 2^(m*w) % 2^(m*w)) / 2^((m-i-1)*w) % 2^w =
      x / 2^((2*m-i-1)*w) % 2^w
    rw [bpa_mod_div_low _ _ _ _ hle, Nat.div_div_eq_div_mul, ←pow_add]
    congr 1
    congr 1
    rw [←add_mul]
    have hcoef : m + (m-i-1) = 2*m-i-1 := by omega
    rw [hcoef]
  · simp only [one_mul]
    rw [bpa_field_replicate m w _ i hi,
      bpa_field_replicate (2*m) w _ (m+i) (by omega)]
    simp only [Casper.field,List.drop_succ_cons,List.drop_nil,List.sum_nil,
      pow_zero,Nat.div_one]
    change (x % 2^(m*w)) / 2^((m-i-1)*w) % 2^w =
      x / 2^((2*m-(m+i)-1)*w) % 2^w
    rw [bpa_mod_div_low _ _ _ _ hle]
    congr 1
    congr 1
    have h : 2*m-(m+i)-1 = m-i-1 := by omega
    rw [h]

private theorem bpa_addOutput_bits_lt (lanes : List BusAddsubLane) (L : ℕ)
    (x y : ℕ → ℕ) (t : ℕ) :
    (busAddsubOutput lanes L x y t).bits <
      2^(busAddsubOutput lanes L x y t).ty.w := by
  let vs := (List.range lanes.length).map fun i => busAddsubLaneValue lanes L x y t i
  have hf : Casper.Fits (vs.map fun v => (v.bits,v.ty.w)) := by
    intro pair hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact busAddsubLaneValue_fitted lanes L x y t i
  simpa [busAddsubOutput,vs,List.map_map,Function.comp_def] using Casper.concat_lt _ hf

private theorem bpa_addOutput_width (n wi : ℕ) (bp : ℤ) (sub : Bool)
    (L : ℕ) (x y : ℕ → ℕ) (t : ℕ) :
    (busAddsubOutput (busAddsubComplexLanes
      (busAddsubButterflyLanes n wi wi bp bp sub)) L x y t).ty.w =
      2*n*(wi+1) := by
  rw [busAddsubOutput_width]
  simp [busAddsubOutputWidths,busAddsubComplexLanes,
    busAddsubButterflyLanes,busAddsubButterflyLane,List.flatMap_replicate,
    List.map_replicate]
  ring

/-- Primitive concat's two equal-width halves are exactly the actual packed
sum and difference buses, including their add-stage zero startup. -/
theorem butterflyPassConcat_half (p : ButterflyP) (x y : ℕ → ℕ)
    (t k : ℕ) (hk : k < 2) :
    let plus := busAddsubOutput (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn false)) (butterflyPassAddL p) x y t
    let minus := busAddsubOutput (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn true)) (butterflyPassAddL p) x y t
    field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)]
      (butterflyPassConcatBits p x y t) k =
      if k = 0 then plus.bits else minus.bits := by
  dsimp only
  let plus := busAddsubOutput (busAddsubComplexLanes
    (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
      p.binPtIn p.binPtIn false)) (butterflyPassAddL p) x y t
  let minus := busAddsubOutput (busAddsubComplexLanes
    (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
      p.binPtIn p.binPtIn true)) (butterflyPassAddL p) x y t
  let W := 2*p.nInputs*(p.inputBitWidth+1)
  have hp : plus.bits < 2^W := by
    simpa [plus,W,bpa_addOutput_width] using
      bpa_addOutput_bits_lt (busAddsubComplexLanes
        (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
          p.binPtIn p.binPtIn false)) (butterflyPassAddL p) x y t
  have hm : minus.bits < 2^W := by
    simpa [minus,W,bpa_addOutput_width] using
      bpa_addOutput_bits_lt (busAddsubComplexLanes
        (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
          p.binPtIn p.binPtIn true)) (butterflyPassAddL p) x y t
  have hfit : Casper.Fits [(plus.bits,W),(minus.bits,W)] := by
    intro pair hp'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with h | h <;> cases h
    · exact hp
    · exact hm
  have h0 := Casper.field_concat [(plus.bits,W),(minus.bits,W)] hfit 0 (by simp)
  have h1 := Casper.field_concat [(plus.bits,W),(minus.bits,W)] hfit 1 (by simp)
  interval_cases k
  · simpa [butterflyPassConcatBits,Casper.concat,plus,minus,W] using h0
  · simpa [butterflyPassConcatBits,Casper.concat,plus,minus,W] using h1

private theorem bpa_add_lanes_widths (p : ButterflyP) (sub : Bool) :
    busAddsubOutputWidths (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn sub)) =
      List.replicate (2*p.nInputs) (p.inputBitWidth+1) := by
  have hdup (n w : ℕ) : (List.replicate n [w,w]).flatten =
      List.replicate (2*n) w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [List.replicate_succ,ih,List.replicate_add,
        show 2*(n+1) = 2+2*n by omega]
  simp [busAddsubOutputWidths,busAddsubComplexLanes,
    busAddsubButterflyLanes,busAddsubButterflyLane,List.flatMap_replicate,
    List.map_replicate,hdup]

private theorem bpa_add_lanes_length (p : ButterflyP) (sub : Bool) :
    (busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs
      p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn sub)).length =
        2*p.nInputs := by
  simp [busAddsubComplexLanes,busAddsubButterflyLanes,
    List.flatMap_replicate]
  omega

/-- Source concat field `k,i` is the registered signed sum (`k=0`) or
difference (`k=1`) word from the actual paired bus_addsub child. -/
theorem butterflyPassConcat_component (p : ButterflyP) (x y : ℕ → ℕ)
    (t k i : ℕ) (hk : k < 2) (hi : i < 2*p.nInputs) :
    let w := p.inputBitWidth+1
    let sub := k = 1
    field (List.replicate (4*p.nInputs) w)
      (butterflyPassConcatBits p x y t) (k*(2*p.nInputs)+i) =
      delayed (butterflyPassAddL p) 0 (fun s =>
        busAddsubLaneWord (busAddsubComplexLanes
          (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
            p.binPtIn p.binPtIn sub)) i (x s) (y s)) t := by
  dsimp only
  have hh := bpa_field_half (2*p.nInputs) (p.inputBitWidth+1)
    (butterflyPassConcatBits p x y t) k i hk hi
  have hhalf := butterflyPassConcat_half p x y t k hk
  interval_cases k
  · simp only [zero_mul,zero_add] at hh ⊢
    rw [show 2*(2*p.nInputs)=4*p.nInputs by omega] at hh
    rw [←hh,hhalf]
    have hf := busAddsubOutput_field (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn false)) (butterflyPassAddL p) x y t i
      (by rw [bpa_add_lanes_length]; exact hi)
    simpa [bpa_add_lanes_widths] using hf
  · simp only [one_mul] at hh ⊢
    rw [show 2*(2*p.nInputs)=4*p.nInputs by omega] at hh
    rw [←hh,hhalf]
    have hf := busAddsubOutput_field (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn true)) (butterflyPassAddL p) x y t i
      (by rw [bpa_add_lanes_length]; exact hi)
    simpa [bpa_add_lanes_widths] using hf

/-- Each actual physical sum/difference component is the signed child
arithmetic word delayed by the total adder-plus-converter latency. -/
theorem butterflyPass_sem_component_bits (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (hi : i < 2*p.nInputs) (ht : t ≤ T)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (2*p.nInputs) (p.inputBitWidth+1)) v.bits i) =
      some (delayed (butterflyPassAddL p + p.convLatency) 0 (fun s =>
        busAddsubLaneWord (busAddsubComplexLanes
          (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
            p.binPtIn p.binPtIn (k=1))) i (x s) (y s)) t) := by
  rw [butterflyPass_sem_data_value p ha hn hf hc hb hg hwi hbp qc ov hq ho
    fuel T t k ins tyA tyB x y hk ht hwA hwB hx hy]
  simp only [Option.map_some]
  let w := p.inputBitWidth+1
  let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs w w
    p.binPtIn p.binPtIn qc ov) p.convLatency (butterflyPassConcatBits p x y) t
  have hhalf := bpa_field_half (2*p.nInputs) w z.bits k i hk hi
  have hj : k*(2*p.nInputs)+i < 4*p.nInputs := by
    calc
      k*(2*p.nInputs)+i < k*(2*p.nInputs)+2*p.nInputs := Nat.add_lt_add_left hi _
      _ = (k+1)*(2*p.nInputs) := by ring
      _ ≤ 2*(2*p.nInputs) := Nat.mul_le_mul_right _ (by omega)
      _ = 4*p.nInputs := by ring
  have hconv := butterflyPass_data_component_identity p qc ov x y t
    (k*(2*p.nInputs)+i) hj
  have hsrc : (fun s => field (List.replicate (4*p.nInputs) w)
      (butterflyPassConcatBits p x y s) (k*(2*p.nInputs)+i)) =
      delayed (butterflyPassAddL p) 0 (fun s =>
        busAddsubLaneWord (busAddsubComplexLanes
          (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
            p.binPtIn p.binPtIn (k=1))) i (x s) (y s)) := by
    funext s
    exact butterflyPassConcat_component p x y s k i hk hi
  have hh : field (List.replicate (2*p.nInputs) (p.inputBitWidth+1))
      (field [2*p.nInputs*(p.inputBitWidth+1),2*p.nInputs*(p.inputBitWidth+1)] z.bits k) i =
      field (List.replicate (4*p.nInputs) w) z.bits (k*(2*p.nInputs)+i) := by
    simpa [w,show 2*(2*p.nInputs)=4*p.nInputs by omega] using hhalf
  have hcv : field (List.replicate (4*p.nInputs) w) z.bits (k*(2*p.nInputs)+i) =
      delayed p.convLatency 0 (fun s => field (List.replicate (4*p.nInputs) w)
        (butterflyPassConcatBits p x y s) (k*(2*p.nInputs)+i)) t := by
    simpa [w,z] using hconv
  rw [hh,hcv,hsrc,delayed_delayed,Nat.add_comm]

/-- Signed integer arithmetic on one real or imaginary component of one
physical butterfly input bus. -/
def butterflyPassSignedWord (p : ButterflyP) (sub : Bool)
    (a b : ℕ) (i : ℕ) : ℕ :=
  let wi := p.inputBitWidth
  let w := wi+1
  let ax := ofBits true wi (field (List.replicate (2*p.nInputs) wi) a i)
  let bx := ofBits true wi (field (List.replicate (2*p.nInputs) wi) b i)
  toBits w (fit .wrap true w (if sub then ax-bx else ax+bx))

private theorem bpa_complex_lanes (p : ButterflyP) (sub : Bool) :
    busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs
      p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn sub) =
        List.replicate (2*p.nInputs)
          (busAddsubButterflyLane p.inputBitWidth p.inputBitWidth
            p.binPtIn p.binPtIn sub) := by
  let l := busAddsubButterflyLane p.inputBitWidth p.inputBitWidth
    p.binPtIn p.binPtIn sub
  change (List.replicate p.nInputs l).flatMap (fun a => [a,a]) =
    List.replicate (2*p.nInputs) l
  induction p.nInputs with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,ih,List.replicate_add,
      show 2*(n+1)=2+2*n by omega]

private theorem bpa_add_input_widths (p : ButterflyP) (sub : Bool) :
    busAddsubWidthsA (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn sub)) =
      List.replicate (2*p.nInputs) p.inputBitWidth ∧
    busAddsubWidthsB (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn sub)) =
      List.replicate (2*p.nInputs) p.inputBitWidth := by
  simp [bpa_complex_lanes,busAddsubWidthsA,busAddsubWidthsB,
    busAddsubInputsA,busAddsubInputsB,busExpandWidths,
    busAddsubButterflyLane]

/-- Actual generated arithmetic lane word simplifies to a signed sum or
difference, with a carry bit and the source's hardcoded wrap operation. -/
theorem butterflyPassLaneWord_signed (p : ButterflyP) (sub : Bool)
    (a b i : ℕ) (hi : i < 2*p.nInputs) :
    busAddsubLaneWord (busAddsubComplexLanes
      (busAddsubButterflyLanes p.nInputs p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn sub)) i a b =
      butterflyPassSignedWord p sub a b i := by
  let ls := busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs
    p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn sub)
  have hl : busAddsubAt ls i =
      busAddsubButterflyLane p.inputBitWidth p.inputBitWidth
        p.binPtIn p.binPtIn sub := by
    unfold busAddsubAt
    change (busAddsubComplexLanes (busAddsubButterflyLanes p.nInputs
      p.inputBitWidth p.inputBitWidth p.binPtIn p.binPtIn sub)).getD i
      busAddsubDefault = _
    rw [bpa_complex_lanes]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hwa := (bpa_add_input_widths p sub).1
  have hwb := (bpa_add_input_widths p sub).2
  change (addSubValue (busAddsubAt ls i).subtract (busAddsubAt ls i).arith
    (busAddsubAt ls i).outputWidth (busAddsubAt ls i).outputBp
    (busAddsubAt ls i).quant.mode (busAddsubAt ls i).overflow
    (busAddsubFieldA ls a i) (busAddsubFieldB ls b i)).bits = _
  simp only [busAddsubFieldA,busAddsubFieldB]
  rw [hl]
  rw [hwa,hwb]
  simp [busAddsubButterflyLane,BusAddsubLane.arith,BusExpandLane.ty,addSubValue,addSubExact,
    TV.val,requant_same,butterflyPassSignedWord]

/-- The generated physical data field is precisely a delayed signed addition
or subtraction of the selected real/imaginary input components. -/
theorem butterflyPass_sem_signed_bits (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (hi : i < 2*p.nInputs) (ht : t ≤ T)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (2*p.nInputs) (p.inputBitWidth+1)) v.bits i) =
      some (delayed (butterflyPassAddL p + p.convLatency) 0 (fun s =>
        butterflyPassSignedWord p (k=1) (x s) (y s) i) t) := by
  rw [butterflyPass_sem_component_bits p ha hn hf hc hb hg hwi hbp qc ov hq ho
    fuel T t k i ins tyA tyB x y hk hi ht hwA hwB hx hy]
  apply congrArg some
  apply congrArg (fun f => delayed (butterflyPassAddL p + p.convLatency) 0 f t)
  funext s
  exact butterflyPassLaneWord_signed p (k=1) (x s) (y s) i hi

/-- The full adder-plus-converter startup interval has zero data bits in every
physical complex component, even if converter latency itself is zero. -/
theorem butterflyPass_sem_signed_startup (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (hi : i < 2*p.nInputs)
    (ht : t ≤ T) (hstart : t < butterflyPassAddL p + p.convLatency)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    (((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none).map
      (fun v => field (List.replicate (2*p.nInputs) (p.inputBitWidth+1)) v.bits i) =
      some 0 := by
  rw [butterflyPass_sem_signed_bits p ha hn hf hc hb hg hwi hbp qc ov hq ho
    fuel T t k i ins tyA tyB x y hk hi ht hwA hwB hx hy]
  simp [delayed,show ¬ butterflyPassAddL p + p.convLatency ≤ t by omega]

private theorem bpa_fit_signed_range (o : Ovf) (w : ℕ) (z : ℤ)
    (hw : 0 < w) (hlo : -(2:ℤ)^(w-1) ≤ z)
    (hhi : z < (2:ℤ)^(w-1)) : fit o true w z = z := by
  have hround := ofBits_toBits_signed w z hw hlo hhi
  have hbits := toBits_lt w z
  calc
    fit o true w z = fit o true w (ofBits true w (toBits w z)) := by rw [hround]
    _ = ofBits true w (toBits w z) := bpa_fit_ofBits o w _ hw hbits
    _ = z := hround

private theorem bpa_signed_sum_bounds (wi a b : ℕ) (hw : 0 < wi)
    (ha : a < 2^wi) (hb : b < 2^wi) (sub : Bool) :
    -(2:ℤ)^wi ≤
      (if sub then ofBits true wi a - ofBits true wi b
        else ofBits true wi a + ofBits true wi b) ∧
      (if sub then ofBits true wi a - ofBits true wi b
        else ofBits true wi a + ofBits true wi b) < (2:ℤ)^wi := by
  obtain ⟨ha0,ha1⟩ := ofBits_signed_bounds wi a hw ha
  obtain ⟨hb0,hb1⟩ := ofBits_signed_bounds wi b hw hb
  have hpow : (2:ℤ)^wi = 2*(2:ℤ)^(wi-1) := by
    cases wi with
    | zero => omega
    | succ n => simp [pow_succ]; ring
  cases sub <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> omega

/-- A width-`wi+1` signed result can represent the exact sum or difference of
two width-`wi` signed components, so the source's wrap never changes it. -/
theorem butterflyPassSignedWord_val (p : ButterflyP) (sub : Bool)
    (a b i : ℕ) (hwi : 0 < p.inputBitWidth) (hi : i < 2*p.nInputs) :
    ofBits true (p.inputBitWidth+1) (butterflyPassSignedWord p sub a b i) =
      let wi := p.inputBitWidth
      let ax := ofBits true wi (field (List.replicate (2*p.nInputs) wi) a i)
      let bx := ofBits true wi (field (List.replicate (2*p.nInputs) wi) b i)
      if sub then ax-bx else ax+bx := by
  dsimp only
  have hget : (List.replicate (2*p.nInputs) p.inputBitWidth).getD i 0 =
      p.inputBitWidth := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have ha : field (List.replicate (2*p.nInputs) p.inputBitWidth) a i <
      2^p.inputBitWidth := by
    unfold Casper.field
    rw [hget]
    exact Nat.mod_lt _ (by positivity)
  have hb : field (List.replicate (2*p.nInputs) p.inputBitWidth) b i <
      2^p.inputBitWidth := by
    unfold Casper.field
    rw [hget]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨hlo,hhi⟩ := bpa_signed_sum_bounds p.inputBitWidth
    (field (List.replicate (2*p.nInputs) p.inputBitWidth) a i)
    (field (List.replicate (2*p.nInputs) p.inputBitWidth) b i)
    hwi ha hb sub
  have hw : 0 < p.inputBitWidth+1 := by omega
  have hsub : (p.inputBitWidth+1)-1 = p.inputBitWidth := by omega
  simp only [butterflyPassSignedWord]
  rw [ofBits_toBits_fit_signed .wrap (p.inputBitWidth+1) _ hw]
  rw [bpa_fit_signed_range .wrap _ _ hw (by simpa [hsub] using hlo)
    (by simpa [hsub] using hhi)]

/-- After the total source latency, decoding any real or imaginary output
component gives the exact signed sum or difference of the two input fields.
The extra growth bit makes the wrap choice immaterial on this branch. -/
theorem butterflyPass_sem_signed_after (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k i : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (hi : i < 2*p.nInputs) (ht : t ≤ T)
    (hafter : butterflyPassAddL p + p.convLatency ≤ t)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    let s := t-(butterflyPassAddL p + p.convLatency)
    let wi := p.inputBitWidth
    let ax := ofBits true wi (field (List.replicate (2*p.nInputs) wi) (x s) i)
    let bx := ofBits true wi (field (List.replicate (2*p.nInputs) wi) (y s) i)
    (((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none).map
      (fun v => ofBits true (wi+1)
        (field (List.replicate (2*p.nInputs) (wi+1)) v.bits i)) =
          some (if k=1 then ax-bx else ax+bx) := by
  dsimp only
  have hb := butterflyPass_sem_signed_bits p ha hn hf hc hb hg hwi hbp qc ov hq ho
    fuel T t k i ins tyA tyB x y hk hi ht hwA hwB hx hy
  have hmap := congrArg (Option.map (ofBits true (p.inputBitWidth+1))) hb
  rw [delayed_of_le 0 _ hafter] at hmap
  simpa [Option.map_map,Function.comp_def,
    butterflyPassSignedWord_val p (k=1) (x (t-(butterflyPassAddL p + p.convLatency)))
      (y (t-(butterflyPassAddL p + p.convLatency))) i hwi hi] using hmap

private theorem bpa_zero_of_fields (m w z : ℕ) (hfit : z < 2^(m*w))
    (hz : ∀ i < m, field (List.replicate m w) z i = 0) : z = 0 := by
  have hfields : Casper.busFields (List.replicate m w) z =
      List.replicate m (0,w) := by
    apply List.ext_getElem
    · simp [Casper.busFields]
    · intro i hi₁ hi₂
      have hi : i < m := by simpa [Casper.busFields] using hi₁
      simp [Casper.busFields,List.getElem_mapIdx,hz i hi]
  have hconcat := Casper.concat_busFields_of_lt (List.replicate m w) z
    (by simpa using hfit)
  rw [hfields] at hconcat
  have hzero : Casper.concat (List.replicate m (0,w)) = 0 := by
    clear hfit hz hfields hconcat
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,Casper.concat,ih]
  omega

/-- The complete physical sum and difference buses have zero bits throughout
the total adder-plus-converter startup interval. -/
theorem butterflyPass_sem_data_total_startup (p : ButterflyP) (ha : p.async = false)
    (hn : 0 < p.nInputs) (hf : 0 < p.FFTSize)
    (hc : p.coeffs = [0]) (hb : p.biplex = true) (hg : p.bitgrowth = true)
    (hwi : 0 < p.inputBitWidth)
    (hbp : 0 ≤ p.binPtIn ∧ p.binPtIn ≤ p.inputBitWidth)
    (qc : BusConvertQuant) (ov : Ovf)
    (hq : butterflyQuantCode p.quantization = .ok qc.code)
    (ho : butterflyOverflowCode p.overflow = .ok
      (busConvertOfButterflyLane (p.inputBitWidth+1) (p.inputBitWidth+1)
        p.binPtIn p.binPtIn qc ov).overflowCode)
    (fuel T t k : ℕ) (ins : Array (Array (Option TV))) (tyA tyB : Ty)
    (x y : ℕ → ℕ) (hk : k < 2) (ht : t ≤ T)
    (hstart : t < butterflyPassAddL p + p.convLatency)
    (hwA : tyA.w = 2*p.nInputs*p.inputBitWidth)
    (hwB : tyB.w = 2*p.nInputs*p.inputBitWidth)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨tyA,x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨tyB,y s⟩) :
    ((Netlist.sem fuel (butterfly p) ins T)[k]?.bind (·[t]?)).getD none =
      some (⟨{w:=2*p.nInputs*(p.inputBitWidth+1)},0⟩ : TV) := by
  let w := p.inputBitWidth+1
  let W := 2*p.nInputs*w
  let z := busConvertOutput (busConvertOfButterflyLanes p.nInputs w w
    p.binPtIn p.binPtIn qc ov) p.convLatency (butterflyPassConcatBits p x y) t
  have hd := butterflyPass_sem_data_value p ha hn hf hc hb hg hwi hbp qc ov hq ho
    fuel T t k ins tyA tyB x y hk ht hwA hwB hx hy
  have hget : ([W,W] : List ℕ).getD k 0 = W := by
    interval_cases k <;> rfl
  have hfit : field [W,W] z.bits k < 2^W := by
    unfold Casper.field
    rw [hget]
    exact Nat.mod_lt _ (by positivity)
  have hz (i : ℕ) (hi : i < 2*p.nInputs) :
      field (List.replicate (2*p.nInputs) w) (field [W,W] z.bits k) i = 0 := by
    have h := butterflyPass_sem_signed_startup p ha hn hf hc hb hg hwi hbp qc ov hq ho
      fuel T t k i ins tyA tyB x y hk hi ht hstart hwA hwB hx hy
    rw [hd] at h
    simpa [w,W,z] using h
  have hzero : field [W,W] z.bits k = 0 :=
    bpa_zero_of_fields (2*p.nInputs) w _ (by simpa [W] using hfit) hz
  rw [hd]
  simp [w,W,z,hzero]

end Casper.Blocks
