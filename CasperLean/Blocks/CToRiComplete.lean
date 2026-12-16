import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.BusRunProofs

namespace Casper.Blocks
open Casper.HW

/-- The static source drawing with the full resolved integer binary-point domain.
The legacy model restricted BP to Nat; this extension is identical there. -/
def cToRiFull (n : ℕ) (bp : ℤ) : Netlist CR where
  blocks := [(.c,.inport 1),(.sliceRe,.sliceU n 0 false),(.sliceIm,.sliceL n 0 false),
    (.forceRe,.reinterpret .signed bp),(.forceIm,.reinterpret .signed bp),
    (.re,.outport 1),(.im,.outport 2)]
  wires := [⟨.c,1,.sliceRe,1⟩,⟨.c,1,.sliceIm,1⟩,⟨.sliceRe,1,.forceRe,1⟩,
    ⟨.sliceIm,1,.forceIm,1⟩,⟨.forceRe,1,.re,1⟩,⟨.forceIm,1,.im,1⟩]
  name := (cToRi n 0).name

theorem cToRi_full_legacy (n bp : ℕ) : cToRiFull n bp = cToRi n bp := rfl

private def ctrPrefix (T : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (T+1)).toArray.map f
private def ctrUnary (T : ℕ) (p : Prim) (xs : Array (Option TV)) : Array (Option TV) :=
  ctrPrefix T fun t => do p.evalComb (← [xs[t]?.getD none].mapM id)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem ctrRunShape (n : ℕ) (bp : ℤ) (T : ℕ) (ins : Array (Array (Option TV))) :
    (cToRiFull n bp).run ins T =
      #[ctrUnary T (.reinterpret .signed bp) (ctrUnary T (.sliceU n 0 false)
          (ctrPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none)),
        ctrUnary T (.reinterpret .signed bp) (ctrUnary T (.sliceL n 0 false)
          (ctrPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none))] := by
  have hf : ∀ (i : ℕ) (h : i < 7), [false,false,false,false,false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf, Netlist.run, cToRiFull, Netlist.driver, Prim.arity,
    Prim.outPorts, Prim.stateful, Prim.latency, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ctrPrefix, ctrUnary]

/-- Independent exact optional sample contract. Upper means actual input MSB,
so wider inputs leave a middle gap and narrower (but n-wide) inputs overlap.
All input signedness/BP/Boolean metadata are irrelevant to the slices. -/
def CToRiSample (n : ℕ) (bp : ℤ) (x re im : Option TV) : Prop :=
  let result (upper : Bool) := do
    let v ← x
    if n ≤ v.ty.w then
      pure (⟨{w:=n,arith:=.signed,bp:=bp},
        v.bits / 2^(if upper then v.ty.w-n else 0) % 2^n⟩ : TV)
    else none
  re = result true ∧ im = result false

theorem cToRi_complete_sample (n : ℕ) (bp : ℤ) (T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    CToRiSample n bp ((ins[0]?.bind (·[t]?)).getD none)
      ((((cToRiFull n bp).run ins T)[0]?.bind (·[t]?)).getD none)
      ((((cToRiFull n bp).run ins T)[1]?.bind (·[t]?)).getD none) := by
  rw [ctrRunShape]
  simp only [CToRiSample, ctrUnary, ctrPrefix]
  cases hx : (ins[0]?.bind (·[t]?)).getD none with
  | none => simp [show t < T+1 by omega,hx]
  | some v =>
    by_cases hw : n ≤ v.ty.w
    · have hz : (0:ℤ) ≤ (v.ty.w:ℤ)-n := by omega
      have hn : ((v.ty.w:ℤ)-n).toNat = v.ty.w-n := by omega
      simp [show t < T+1 by omega,hx,hw,Prim.evalComb,hz,hn,Prim.sliceTy]
    · have hz : ¬(0:ℤ) ≤ (v.ty.w:ℤ)-n := by omega
      have hl : ¬(n:ℤ) ≤ v.ty.w := by omega
      simp [show t < T+1 by omega,hx,hw,Prim.evalComb,hz,hl]

/-- Public bounded-word contract, independent of the drawing and primitive APIs. -/
def CToRiWord (n : ℕ) (bp : ℤ) (input re im : TV) : Prop :=
  re.ty = {w:=n,arith:=.signed,bp:=bp} ∧
  im.ty = {w:=n,arith:=.signed,bp:=bp} ∧
  re.bits < 2^n ∧ im.bits < 2^n ∧
  (∀ j < n, re.bits.testBit j = input.bits.testBit (input.ty.w-n+j)) ∧
  (∀ j < n, im.bits.testBit j = input.bits.testBit j) ∧
  re.bits = input.bits / 2^(input.ty.w-n) % 2^n ∧
  im.bits = input.bits % 2^n ∧
  re.val = (if 2^(n-1) ≤ re.bits ∧ 0<n then (re.bits:ℤ)-2^n else re.bits) ∧
  im.val = (if 2^(n-1) ≤ im.bits ∧ 0<n then (im.bits:ℤ)-2^n else im.bits)

theorem cToRi_word_extract (n : ℕ) (bp : ℤ) (v : TV) :
    CToRiWord n bp v
      ⟨{w:=n,arith:=.signed,bp:=bp},v.bits / 2^(v.ty.w-n) % 2^n⟩
      ⟨{w:=n,arith:=.signed,bp:=bp},v.bits % 2^n⟩ := by
  refine ⟨rfl,rfl,Nat.mod_lt _ (by positivity),Nat.mod_lt _ (by positivity),?_,?_,rfl,rfl,?_,?_⟩
  · intro j hj
    simp [Nat.testBit_mod_two_pow,hj,Nat.testBit_div_two_pow,Nat.add_comm]
  · intro j hj
    simp [Nat.testBit_mod_two_pow,hj]
  · simp [TV.val,Casper.Fixed.ofBits]
  · simp [TV.val,Casper.Fixed.ofBits]

theorem cToRi_complete (n : ℕ) (bp : ℤ) (T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV) (ht : t ≤ T)
    (hw : n ≤ v.ty.w) (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ∃ re im,
      ((((cToRiFull n bp).run ins T)[0]?.bind (·[t]?)).getD none) = some re ∧
      ((((cToRiFull n bp).run ins T)[1]?.bind (·[t]?)).getD none) = some im ∧
      CToRiWord n bp v re im := by
  have h := cToRi_complete_sample n bp T t ins ht
  simp [CToRiSample,hx,hw] at h
  exact ⟨_,_,h.1,h.2,cToRi_word_extract n bp v⟩

theorem cToRi_output_shape (n : ℕ) (bp : ℤ) (T : ℕ) (ins : Array (Array (Option TV))) :
    ∃ re im, (cToRiFull n bp).run ins T = #[re,im] ∧ re.size=T+1 ∧ im.size=T+1 := by
  rw [ctrRunShape]
  exact ⟨_,_,rfl,by simp [ctrUnary,ctrPrefix],by simp [ctrUnary,ctrPrefix]⟩

theorem cToRi_history (n : ℕ) (bp : ℤ) (history : ℕ → Option TV) (T t : ℕ) (ht : t≤T) :
    CToRiSample n bp (history t)
      ((((cToRiFull n bp).run #[(List.range (T+1)).toArray.map history] T)[0]?.bind (·[t]?)).getD none)
      ((((cToRiFull n bp).run #[(List.range (T+1)).toArray.map history] T)[1]?.bind (·[t]?)).getD none) := by
  have h := cToRi_complete_sample n bp T t #[(List.range (T+1)).toArray.map history] ht
  simpa [show t<T+1 by omega] using h

/-- Every positive mask width and every integer BP admits a bounded legal word;
both outputs are immediately productive including cycle0. -/
theorem cToRi_admissible_productive (n : ℕ) (bp : ℤ) (hn : 0<n) (T t : ℕ) (ht : t≤T) :
    ∃ v re im, 0<v.ty.w ∧ v.bits<2^v.ty.w ∧ n≤v.ty.w ∧
      ((((cToRiFull n bp).run #[(List.range (T+1)).toArray.map (fun _ => some v)] T)[0]?.bind (·[t]?)).getD none)=some re ∧
      ((((cToRiFull n bp).run #[(List.range (T+1)).toArray.map (fun _ => some v)] T)[1]?.bind (·[t]?)).getD none)=some im ∧
      CToRiWord n bp v re im := by
  let v : TV := ⟨{w:=2*n},0⟩
  obtain ⟨re,im,hr,hi,hword⟩ := cToRi_complete n bp T t
    #[(List.range (T+1)).toArray.map (fun _ => some v)] v ht (by dsimp [v];omega)
    (by simp [show t<T+1 by omega])
  exact ⟨v,re,im,by dsimp [v];omega,Nat.pow_pos (by omega),by dsimp [v];omega,hr,hi,hword⟩

/-- Exhaustive stateless primitive/interface audit: no clocked state/control pins. -/
theorem cToRi_interface (n : ℕ) (bp : ℤ) :
    (cToRiFull n bp).blocks.length=7 ∧ (cToRiFull n bp).wires.length=6 ∧
    ∀ b p, (b,p) ∈ (cToRiFull n bp).blocks → p.stateful=false ∧ p.latency=0 := by
  refine ⟨rfl,rfl,?_⟩
  intro b p h
  simp only [cToRiFull,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

/-- Same-cycle identity/order witness, with negative binary point and unequal
real/imaginary payloads; this is an actual optimized-run result at cycle0. -/
theorem cToRi_nonidentity :
    (((cToRiFull 2 (-1)).run #[#[some ⟨{w:=4},9⟩]] 0)[0]?.bind (·[0]?)).getD none =
      some ⟨{w:=2,arith:=.signed,bp:=(-1)},2⟩ ∧
    (((cToRiFull 2 (-1)).run #[#[some ⟨{w:=4},9⟩]] 0)[1]?.bind (·[0]?)).getD none =
      some ⟨{w:=2,arith:=.signed,bp:=(-1)},1⟩ := by
  have h := cToRi_complete_sample 2 (-1) 0 0 #[#[some ⟨{w:=4},9⟩]] (by omega)
  simpa [CToRiSample] using h

/-- Same current sample gives the same two current outputs across arbitrary
prefixes, with no initialization/reset/history condition. -/
theorem cToRi_same_cycle (n : ℕ) (bp : ℤ) (T U t u : ℕ)
    (ins other : Array (Array (Option TV))) (ht : t≤T) (hu : u≤U)
    (hx : (ins[0]?.bind (·[t]?)).getD none = (other[0]?.bind (·[u]?)).getD none) :
    ((((cToRiFull n bp).run ins T)[0]?.bind (·[t]?)).getD none) =
      ((((cToRiFull n bp).run other U)[0]?.bind (·[u]?)).getD none) ∧
    ((((cToRiFull n bp).run ins T)[1]?.bind (·[t]?)).getD none) =
      ((((cToRiFull n bp).run other U)[1]?.bind (·[u]?)).getD none) := by
  have h := cToRi_complete_sample n bp T t ins ht
  have k := cToRi_complete_sample n bp U u other hu
  simp only [CToRiSample] at h k
  rw [hx] at h
  exact ⟨h.1.trans k.1.symm,h.2.trans k.2.symm⟩

theorem cToRi_complete_sem (n : ℕ) (bp : ℤ) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (ht : t≤T) :
    CToRiSample n bp ((ins[0]?.bind (·[t]?)).getD none)
      (((Netlist.sem fuel (.ok (cToRiFull n bp)) ins T)[0]?.bind (·[t]?)).getD none)
      (((Netlist.sem fuel (.ok (cToRiFull n bp)) ins T)[1]?.bind (·[t]?)).getD none) :=
  cToRi_complete_sample n bp T t ins ht

end Casper.Blocks

namespace Casper.Blocks.CToRi
namespace Simulink
open Casper.Simulink Casper.HW

def inputs (n : Nat) : Ports := single (packed (2 * n))
def outputs (n : Nat) (bp : Int) : Ports := bus (Fin 2) (signedTy n bp)

def block (n : Nat) (bp : Int) : SimulinkBlock (inputs n) (outputs n bp) :=
  Bridge.dataBlock (.ok (cToRiFull n bp)) Bridge.unary Fin.val 0

theorem spec (n : Nat) (bp : Int) (x : Stream (inputs n)) (t : Nat) :
    CToRiWord n bp ((x t).tv ()) (((block n bp).run x t).tv (0 : Fin 2))
      (((block n bp).run x t).tv (1 : Fin 2)) := by
  obtain ⟨re, im, hr, hi, h⟩ := cToRi_complete n bp t t (Bridge.unary x t)
    ((x t).tv ()) le_rfl (by change n ≤ 2 * n; omega) (Bridge.unary_read x t t le_rfl)
  have hre : ((block n bp).run x t).tv (0 : Fin 2) = re :=
    Bridge.data_exact (q := outputs n bp) (.ok (cToRiFull n bp)) Bridge.unary
        Fin.val 0 x t (0 : Fin 2) re hr h.1 (by rw [h.1]; exact h.2.2.1)
  have him : ((block n bp).run x t).tv (1 : Fin 2) = im :=
    Bridge.data_exact (q := outputs n bp) (.ok (cToRiFull n bp)) Bridge.unary
        Fin.val 0 x t (1 : Fin 2) im hi h.2.1 (by rw [h.2.1]; exact h.2.2.2.1)
  rw [hre, him]
  exact h

theorem sync (n : Nat) (bp : Int) : SyncContract (block n bp) 0 :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Simulink
end Casper.Blocks.CToRi
