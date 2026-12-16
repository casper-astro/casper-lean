/- Actual static power drawing and its nested c_to_ri runner. -/
import CasperLean.Blocks.Power
import CasperLean.Blocks.BusRunProofs
import CasperLean.Core.RegisteredCombLemmas
import CasperLean.Core.LibraryLemmas
import CasperLean.Core.AddSubProofs
import CasperLean.Core.ArithmeticProofs

namespace Casper.Blocks
open Casper.HW Casper.Fixed

/-- Signed real and imaginary components, most significant component first. -/
def powerReal (w x : ℕ) : TV :=
  ⟨{w := w, arith := .signed, bp := (w-1 : ℕ)}, x / 2^w % 2^w⟩
def powerImag (w x : ℕ) : TV :=
  ⟨{w := w, arith := .signed, bp := (w-1 : ℕ)}, x % 2^w⟩

def powerSquareTy (w : ℕ) : Ty :=
  {w := w+w, arith := .signed, bp := ((w-1 : ℕ) : ℤ) + (w-1 : ℕ)}

def powerSquareBits (w b : ℕ) : ℕ :=
  toBits (w+w) (ofBits true w b * ofBits true w b)

def powerSquared (w : ℕ) (b : ℕ → ℕ) (L t : ℕ) : TV :=
  ⟨powerSquareTy w, delayed L 0 (fun s => powerSquareBits w (b s)) t⟩

def powerSum (w : ℕ) (a b : TV) : TV :=
  addSubValue false .unsigned (2*w+1) (2*(w:ℤ)) .truncate .wrap a b

/-- Exact per-cycle output, including both register latencies and overflow fitting. -/
def powerOutput (p : PowerP) (x : ℕ → ℕ) (t : ℕ) : TV :=
  let re := fun s => (powerReal p.bitWidth (x s)).bits
  let im := fun s => (powerImag p.bitWidth (x s)).bits
  ⟨{w := 2*p.bitWidth+1, bp := 2*(p.bitWidth : ℤ)},
    delayed p.addLatency 0 (fun s =>
      (powerSum p.bitWidth (powerSquared p.bitWidth re p.multLatency s)
        (powerSquared p.bitWidth im p.multLatency s)).bits) t⟩

private theorem pprim_c (p : PowerP) : (powerDrawing p).prim .c = some (.inport 1) := by
  simp [powerDrawing,Netlist.prim]
private theorem pprim_split (p : PowerP) : (powerDrawing p).prim .split = some (powerSplit p.bitWidth) := by
  simp [powerDrawing,Netlist.prim]
private theorem pprim_re (p : PowerP) : (powerDrawing p).prim .realSquare = some (.mult p.multLatency false true) := by
  simp [powerDrawing,Netlist.prim]
private theorem pprim_im (p : PowerP) : (powerDrawing p).prim .imagSquare = some (.mult p.multLatency false true) := by
  simp [powerDrawing,Netlist.prim]
private theorem pprim_add (p : PowerP) : (powerDrawing p).prim .adder =
    some (.addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth:ℤ)) .truncate .wrap p.addLatency) := by
  simp [powerDrawing,Netlist.prim]
private theorem pprim_out (p : PowerP) : (powerDrawing p).prim .power = some (.outport 1) := by
  simp [powerDrawing,Netlist.prim]
private theorem pdriver_split (p : PowerP) : (powerDrawing p).driver .split 1 = some (.c,1) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_re1 (p : PowerP) : (powerDrawing p).driver .realSquare 1 = some (.split,1) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_re2 (p : PowerP) : (powerDrawing p).driver .realSquare 2 = some (.split,1) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_im1 (p : PowerP) : (powerDrawing p).driver .imagSquare 1 = some (.split,2) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_im2 (p : PowerP) : (powerDrawing p).driver .imagSquare 2 = some (.split,2) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_add1 (p : PowerP) : (powerDrawing p).driver .adder 1 = some (.realSquare,1) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_add2 (p : PowerP) : (powerDrawing p).driver .adder 2 = some (.imagSquare,1) := by
  simp [powerDrawing,Netlist.driver]
private theorem pdriver_out (p : PowerP) : (powerDrawing p).driver .power 1 = some (.adder,1) := by
  simp [powerDrawing,Netlist.driver]

private theorem power_eval_split_re (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ) (t f : ℕ) (hx : inp 1 t = some ⟨{w := 2*p.bitWidth},x⟩) :
    (powerDrawing p).eval inp (f+2) t .split 1 = some (powerReal p.bitWidth x) := by
  apply Netlist.eval_lib_unary_value _ inp (pprim_split p) (pdriver_split p) (f+1) t 1 _ _
  · rw [Netlist.eval_inport _ inp (pprim_c p)]
    exact hx
  · intro ins hins
    change (((cToRi p.bitWidth (p.bitWidth-1)).run ins t)[0]?.bind (·[t]?)).getD none = _
    rw [cToRi_run_eq_eval_re p.bitWidth (p.bitWidth-1) t t 0 ins (le_refl t)]
    simpa [powerReal] using cToRi_eval_re p.bitWidth (p.bitWidth-1)
      (fun port s => (ins[port-1]?.bind (·[s]?)).getD none) x t 4 (by simpa using hins) (by omega)

private theorem power_eval_split_im (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ) (t f : ℕ) (hx : inp 1 t = some ⟨{w := 2*p.bitWidth},x⟩) :
    (powerDrawing p).eval inp (f+2) t .split 2 = some (powerImag p.bitWidth x) := by
  apply Netlist.eval_lib_unary_value _ inp (pprim_split p) (pdriver_split p) (f+1) t 2 _ _
  · rw [Netlist.eval_inport _ inp (pprim_c p)]
    exact hx
  · intro ins hins
    change (((cToRi p.bitWidth (p.bitWidth-1)).run ins t)[1]?.bind (·[t]?)).getD none = _
    rw [cToRi_run_eq_eval_im p.bitWidth (p.bitWidth-1) t t 0 ins (le_refl t)]
    simpa [powerImag] using cToRi_eval_im p.bitWidth (p.bitWidth-1)
      (fun port s => (ins[port-1]?.bind (·[s]?)).getD none) x t 4 (by simpa using hins) (by omega)

private theorem power_comb_square (p : PowerP) (v : TV)
    (ht : v.ty = {w := p.bitWidth, arith := .signed, bp := (p.bitWidth-1 : ℕ)}) :
    (Prim.mult p.multLatency false true).evalComb [v,v] =
      some ⟨powerSquareTy p.bitWidth, powerSquareBits p.bitWidth v.bits⟩ := by
  cases v with
  | mk ty bits =>
    dsimp at ht
    subst ty
    simp [Prim.evalComb,powerSquareTy,powerSquareBits,TV.val]

private theorem power_eval_re (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ → ℕ) (hx : ∀ t, inp 1 t = some ⟨{w := 2*p.bitWidth},x t⟩) (f t : ℕ) :
    (powerDrawing p).eval inp (f+3) t .realSquare 1 =
      some (powerSquared p.bitWidth (fun s => (powerReal p.bitWidth (x s)).bits) p.multLatency t) := by
  have h := Netlist.eval_binary_delayed (powerDrawing p) inp (pprim_re p)
    (pdriver_re1 p) (pdriver_re2 p) rfl rfl rfl (by intro n he; cases he) (f+2)
    (fun s => powerReal p.bitWidth (x s)) (fun s => powerReal p.bitWidth (x s))
    (powerSquareTy p.bitWidth) (fun s => powerSquareBits p.bitWidth (powerReal p.bitWidth (x s)).bits)
    (fun s => power_eval_split_re p inp (x s) s f (hx s))
    (fun s => power_eval_split_re p inp (x s) s f (hx s))
    (fun s => power_comb_square p _ rfl) t 1
  simpa [powerSquared,Prim.latency] using h

private theorem power_eval_im (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ → ℕ) (hx : ∀ t, inp 1 t = some ⟨{w := 2*p.bitWidth},x t⟩) (f t : ℕ) :
    (powerDrawing p).eval inp (f+3) t .imagSquare 1 =
      some (powerSquared p.bitWidth (fun s => (powerImag p.bitWidth (x s)).bits) p.multLatency t) := by
  have h := Netlist.eval_binary_delayed (powerDrawing p) inp (pprim_im p)
    (pdriver_im1 p) (pdriver_im2 p) rfl rfl rfl (by intro n he; cases he) (f+2)
    (fun s => powerImag p.bitWidth (x s)) (fun s => powerImag p.bitWidth (x s))
    (powerSquareTy p.bitWidth) (fun s => powerSquareBits p.bitWidth (powerImag p.bitWidth (x s)).bits)
    (fun s => power_eval_split_im p inp (x s) s f (hx s))
    (fun s => power_eval_split_im p inp (x s) s f (hx s))
    (fun s => power_comb_square p _ rfl) t 1
  simpa [powerSquared,Prim.latency] using h

/-- The actual stored library drawing evaluates to the two squared components,
then the source-specified unsigned truncating, wrapping adder, with both latencies. -/
theorem power_eval (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ → ℕ) (hx : ∀ t, inp 1 t = some ⟨{w := 2*p.bitWidth},x t⟩)
    (f t : ℕ) (hf : 5 ≤ f) :
    (powerDrawing p).eval inp f t .power 1 = some (powerOutput p x t) := by
  obtain ⟨g,rfl⟩ : ∃ g, f = g+5 := ⟨f-5,by omega⟩
  rw [Netlist.eval_outport _ inp (pprim_out p) (pdriver_out p)]
  have h := Netlist.eval_binary_delayed (powerDrawing p) inp (pprim_add p)
    (pdriver_add1 p) (pdriver_add2 p) rfl rfl rfl (by intro n he; cases he) (g+3)
    (fun s => powerSquared p.bitWidth (fun k => (powerReal p.bitWidth (x k)).bits) p.multLatency s)
    (fun s => powerSquared p.bitWidth (fun k => (powerImag p.bitWidth (x k)).bits) p.multLatency s)
    {w := 2*p.bitWidth+1, bp := 2*(p.bitWidth:ℤ)}
    (fun s => (powerSum p.bitWidth
      (powerSquared p.bitWidth (fun k => (powerReal p.bitWidth (x k)).bits) p.multLatency s)
      (powerSquared p.bitWidth (fun k => (powerImag p.bitWidth (x k)).bits) p.multLatency s)).bits)
    (power_eval_re p inp x hx g) (power_eval_im p inp x hx g)
    (by intro s; simp [powerSum,Prim.evalComb_addSub,addSubValue]) t 1
  simpa [powerOutput,Prim.latency] using h

/-- Squaring a fitted signed input produces its exact signed integer square. -/
theorem powerSquare_val (w b : ℕ) (hw : 0 < w) (hb : b < 2^w) :
    (⟨powerSquareTy w,powerSquareBits w b⟩ : TV).val =
      ofBits true w b * ofBits true w b := by
  let v : TV := ⟨{w := w, arith := .signed, bp := (w-1 : ℕ)},b⟩
  have hv : SignedFitted v := ⟨hw,rfl,rfl,hb⟩
  obtain ⟨z,hcomb,_,_,_,hval⟩ := evalComb_mult_signed v v hv hv 0 false true
  have hcomb' : (Prim.mult 0 false true).evalComb [v,v] =
      some ⟨powerSquareTy w,powerSquareBits w b⟩ := by
    simp [Prim.evalComb,v,powerSquareTy,powerSquareBits,TV.val]
  rw [hcomb'] at hcomb
  have hz := Option.some.inj hcomb.symm
  subst z
  simpa [v,TV.val] using hval

/-- The adder's decoded result is its actual truncating, wrapping conversion
of the sum of the two exact signed squares. -/
theorem powerSum_decoded (w a b : ℕ) (hw : 0 < w) (ha : a < 2^w) (hb : b < 2^w) :
    (powerSum w ⟨powerSquareTy w,powerSquareBits w a⟩
      ⟨powerSquareTy w,powerSquareBits w b⟩).val =
      fit .wrap false (2*w+1)
        (requant .truncate (ofBits true w a * ofBits true w a +
          ofBits true w b * ofBits true w b)
          (((w-1 : ℕ) : ℤ) + (w-1 : ℕ)) (2*(w:ℤ))) := by
  have h := addSubValue_val false .unsigned (2*w+1) (2*(w:ℤ)) .truncate .wrap
    ⟨powerSquareTy w,powerSquareBits w a⟩ ⟨powerSquareTy w,powerSquareBits w b⟩ (by omega)
  simp only [addSubExact,max_self,sub_self,Int.toNat_zero,pow_zero,mul_one,
    Bool.false_eq_true,↓reduceIte] at h
  rw [powerSquare_val w a hw ha,powerSquare_val w b hw hb] at h
  simpa [powerSum,powerSquareTy] using h

/-- The value before the drawing's multiplier and adder registers. -/
def powerInstant (w x : ℕ) : TV :=
  powerSum w ⟨powerSquareTy w,powerSquareBits w (powerReal w x).bits⟩
    ⟨powerSquareTy w,powerSquareBits w (powerImag w x).bits⟩

private theorem powerSum_zero (w : ℕ) :
    (powerSum w ⟨powerSquareTy w,0⟩ ⟨powerSquareTy w,0⟩).bits = 0 := by
  have hb : ((w-1 : ℕ) : ℤ) + (w-1 : ℕ) ≤ 2*(w:ℤ) := by omega
  simp [powerSum,addSubValue,addSubExact,powerSquareTy,TV.val,ofBits,requant,hb,fit,toBits]

/-- Both latency stages start at zero. -/
theorem powerOutput_startup (p : PowerP) (x : ℕ → ℕ) (t : ℕ)
    (ht : t < p.multLatency + p.addLatency) :
    powerOutput p x t = ⟨{w := 2*p.bitWidth+1, bp := 2*(p.bitWidth:ℤ)},0⟩ := by
  by_cases ha : t < p.addLatency
  · simp [powerOutput,delayed,show ¬ p.addLatency ≤ t by omega]
  · have ha' : p.addLatency ≤ t := by omega
    have hm : t-p.addLatency < p.multLatency := by omega
    simp [powerOutput,delayed,ha',show ¬ p.multLatency ≤ t-p.addLatency by omega,
      powerSquared,powerSum_zero]

/-- Once both pipeline stages are full, the output is the exact drawn
combinational arithmetic at the corresponding earlier input. -/
theorem powerOutput_after (p : PowerP) (x : ℕ → ℕ) (t : ℕ)
    (ht : p.multLatency + p.addLatency ≤ t) :
    powerOutput p x t = powerInstant p.bitWidth (x (t-p.addLatency-p.multLatency)) := by
  have ha : p.addLatency ≤ t := by omega
  have hm : p.multLatency ≤ t-p.addLatency := by omega
  simp [powerOutput,powerInstant,powerSquared,powerSum,addSubValue,delayed,ha,hm]

/-- Exact decoded result after pipeline fill, including the stock adder's
unsigned wrap rather than assuming that the mathematical sum always fits. -/
theorem powerOutput_decoded_after (p : PowerP) (hw : 0 < p.bitWidth)
    (x : ℕ → ℕ) (t : ℕ) (ht : p.multLatency + p.addLatency ≤ t) :
    (powerOutput p x t).val =
      let w := p.bitWidth
      let a := (powerReal w (x (t-p.addLatency-p.multLatency))).bits
      let b := (powerImag w (x (t-p.addLatency-p.multLatency))).bits
      fit .wrap false (2*w+1)
        (requant .truncate (ofBits true w a * ofBits true w a +
          ofBits true w b * ofBits true w b)
          (((w-1 : ℕ) : ℤ) + (w-1 : ℕ)) (2*(w:ℤ))) := by
  rw [powerOutput_after p x t ht]
  apply powerSum_decoded _ _ _ hw
  · exact Nat.mod_lt _ (by positivity)
  · exact Nat.mod_lt _ (by positivity)

/-- At the most negative real and imaginary values, the unsigned wrapping
adder in the modeled static drawing wraps the exact result to zero. -/
theorem power_wrap_witness :
    powerInstant 1 3 = ⟨{w := 3, bp := 2},0⟩ := by decide

/-- With positive input width, the source's binary-point choice shifts the
integer sum of squares left by two bits before its unsigned wrap. -/
theorem powerOutput_decoded_mod (p : PowerP) (hw : 0 < p.bitWidth)
    (x : ℕ → ℕ) (t : ℕ) (ht : p.multLatency + p.addLatency ≤ t) :
    (powerOutput p x t).val =
      let w := p.bitWidth
      let a := ofBits true w (powerReal w (x (t-p.addLatency-p.multLatency))).bits
      let b := ofBits true w (powerImag w (x (t-p.addLatency-p.multLatency))).bits
      (4 * (a*a+b*b)) % (2 : ℤ)^(2*w+1) := by
  have h := powerOutput_decoded_after p hw x t ht
  have hle : ((p.bitWidth-1 : ℕ) : ℤ) + (p.bitWidth-1 : ℕ) ≤
      2*(p.bitWidth:ℤ) := by omega
  have hdiff : 2*(p.bitWidth:ℤ) -
      (((p.bitWidth-1 : ℕ) : ℤ) + (p.bitWidth-1 : ℕ)) = 2 := by omega
  dsimp only at h
  simp only [requant,ite_eq_left hle,hdiff,Int.reduceToNat,fit,Bool.false_eq_true,
    false_and,ite_false] at h
  norm_num at h
  simpa only [mul_comm] using h

/-- The actual drawing has an all-zero power-up prefix of the total latency. -/
theorem power_eval_startup (p : PowerP) (inp : ℕ → ℕ → Option TV)
    (x : ℕ → ℕ) (hx : ∀ t, inp 1 t = some ⟨{w := 2*p.bitWidth},x t⟩)
    (f t : ℕ) (hf : 5 ≤ f) (ht : t < p.multLatency + p.addLatency) :
    (powerDrawing p).eval inp f t .power 1 =
      some ⟨{w := 2*p.bitWidth+1,bp := 2*(p.bitWidth:ℤ)},0⟩ := by
  rw [power_eval p inp x hx f t hf,powerOutput_startup p x t ht]

/-- Decoded result of the actual drawing after its full pipeline latency. -/
theorem power_eval_decoded_after (p : PowerP) (hw : 0 < p.bitWidth)
    (inp : ℕ → ℕ → Option TV) (x : ℕ → ℕ)
    (hx : ∀ t, inp 1 t = some ⟨{w := 2*p.bitWidth},x t⟩)
    (f t : ℕ) (hf : 5 ≤ f) (ht : p.multLatency + p.addLatency ≤ t) :
    ((powerDrawing p).eval inp f t .power 1).map TV.val =
      some (let w := p.bitWidth
        let a := ofBits true w (powerReal w (x (t-p.addLatency-p.multLatency))).bits
        let b := ofBits true w (powerImag w (x (t-p.addLatency-p.multLatency))).bits
        (4 * (a*a+b*b)) % (2 : ℤ)^(2*w+1)) := by
  rw [power_eval p inp x hx f t hf]
  simp [powerOutput_decoded_mod p hw x t ht]

end Casper.Blocks
