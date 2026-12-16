import CasperLean.Mathlib
import CasperLean.Blocks.PowerRunProofs
import CasperLean.Blocks.CToRiComplete
import CasperLean.Core.FixedProofs
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.Blocks.PowerFamily
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Lookup convention of the public optimized runner, including missing ports
and short input arrays. -/
def inputAt (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (ins[0]?.bind (·[t]?)).getD none

/-- The source slices use the actual input MSB and LSB. Incoming arithmetic,
binary-point and Boolean metadata have no effect. An undersized input is absent. -/
def componentBits (w : ℕ) (upper : Bool) (x : Option TV) : Option ℕ := do
  let v ← x
  if w ≤ v.ty.w then
    some (v.bits / 2^(if upper then v.ty.w-w else 0) % 2^w)
  else none

def componentTy (w : ℕ) : Ty :=
  {w := w, arith := .signed, bp := (w-1 : ℕ)}

def squareTy (w : ℕ) : Ty :=
  {w := w+w, arith := .signed, bp := ((w-1 : ℕ) : ℤ) + (w-1 : ℕ)}

def outputTy (w : ℕ) : Ty := {w := 2*w+1, bp := 2*(w : ℤ)}

/-- Direct word arithmetic, independent of the drawing and primitive APIs. -/
def squareBits (w b : ℕ) : ℕ :=
  ((ofBits true w b * ofBits true w b) % (2 : ℤ)^(w+w)).toNat

/-- Both square words have the same binary point. The adder shifts the signed
integer sum to its public binary point, then takes the unsigned residue. -/
def sumBits (w a b : ℕ) : ℕ :=
  (((ofBits true (w+w) a + ofBits true (w+w) b) *
      (2 : ℤ)^(2*(w : ℤ)-(((w-1 : ℕ) : ℤ)+(w-1 : ℕ))).toNat) %
    (2 : ℤ)^(2*w+1)).toNat

theorem squareBits_bound (w b : ℕ) : squareBits w b < 2^(w+w) :=
  toBits_lt (w+w) (ofBits true w b * ofBits true w b)

theorem sumBits_bound (w a b : ℕ) : sumBits w a b < 2^(2*w+1) :=
  toBits_lt (2*w+1) ((ofBits true (w+w) a + ofBits true (w+w) b) *
    (2 : ℤ)^(2*(w : ℤ)-(((w-1 : ℕ) : ℤ)+(w-1 : ℕ))).toNat)

/-- Scalar optional-value register specification. The current-value guard is a
repository convention: a missing current value suppresses even a present old
value. It is not a physical valid/enable pin. -/
def registerBits (L : ℕ) (f : ℕ → Option ℕ) (t : ℕ) : Option ℕ := do
  let _ ← f t
  if L ≤ t then f (t-L) else some 0

def squareHistory (p : PowerP) (h : ℕ → Option TV) (upper : Bool) (t : ℕ) : Option ℕ :=
  registerBits p.multLatency
    (fun s => (componentBits p.bitWidth upper (h s)).map (squareBits p.bitWidth)) t

def sumHistory (p : PowerP) (h : ℕ → Option TV) (t : ℕ) : Option ℕ := do
  let a ← squareHistory p h true t
  let b ← squareHistory p h false t
  some (sumBits p.bitWidth a b)

def optionalBits (p : PowerP) (h : ℕ → Option TV) (t : ℕ) : Option ℕ :=
  registerBits p.addLatency (sumHistory p h) t

/-- Public scalar contract. This contains no drawing, interpreter, primitive
evaluation, or legacy power-output call. -/
def optionalSpec (p : PowerP) (h : ℕ → Option TV) (t : ℕ) : Option TV :=
  (optionalBits p h t).map (fun b => ⟨outputTy p.bitWidth,b⟩)

theorem registerBits_zero (f : ℕ → Option ℕ) (t : ℕ) :
    registerBits 0 f t = f t := by
  cases h : f t <;> simp [registerBits,h]

theorem registerBits_after (L : ℕ) (f : ℕ → Option ℕ) (t : ℕ) (ht : L ≤ t) :
    registerBits L f t = (f t).bind (fun _ => f (t-L)) := by
  simp [registerBits,ht]

theorem registerBits_startup (L : ℕ) (f : ℕ → Option ℕ) (t : ℕ) (ht : t < L) :
    registerBits L f t = (f t).map (fun _ => 0) := by
  cases h : f t <;> simp [registerBits,h,show ¬L ≤ t by omega]

theorem registerBits_missing_current (L : ℕ) (f : ℕ → Option ℕ) (t : ℕ)
    (hf : f t = none) : registerBits L f t = none := by
  simp [registerBits,hf]

private theorem register_bound (L limit : ℕ) (f : ℕ → Option ℕ) (t b : ℕ)
    (hl : 0 < limit) (hf : ∀ s ≤ t, ∀ a, f s = some a → a < limit)
    (hb : registerBits L f t = some b) : b < limit := by
  cases hnow : f t with
  | none => simp [registerBits,hnow] at hb
  | some a =>
    by_cases ht : L ≤ t
    · simp [registerBits,hnow,ht] at hb
      exact hf (t-L) (by omega) b hb
    · simp [registerBits,hnow,ht] at hb
      subst b
      exact hl

theorem optionalBits_bound (p : PowerP) (h : ℕ → Option TV) (t b : ℕ)
    (hb : optionalBits p h t = some b) : b < 2^(2*p.bitWidth+1) := by
  apply register_bound p.addLatency _ (sumHistory p h) t b (by positivity) _ hb
  intro s hs a ha
  cases hr : squareHistory p h true s with
  | none => simp [sumHistory,hr] at ha
  | some r =>
    cases hi : squareHistory p h false s with
    | none => simp [sumHistory,hr,hi] at ha
    | some i =>
      simp [sumHistory,hr,hi] at ha
      subst a
      exact sumBits_bound p.bitWidth r i

private def inputPrefix (T : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (T+1)).toArray.map f

private def noStream (T : ℕ) : Array (Option TV) := Array.replicate (T+1) none

private def execSplit (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ) :=
  runBlockStreams ins T (powerSplit p.bitWidth) [inputPrefix T (inputAt ins)]

private def execPart (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ)
    (upper : Bool) : Array (Option TV) :=
  (execSplit p ins T)[if upper then 0 else 1]?.getD (noStream T)

private def execSquare (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ)
    (upper : Bool) : Array (Option TV) :=
  ((runBlockStreams ins T (.mult p.multLatency false true)
    [execPart p ins T upper,execPart p ins T upper])[0]?).getD (noStream T)

private def execAdder (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  ((runBlockStreams ins T
    (.addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth : ℤ))
      .truncate .wrap p.addLatency)
    [execSquare p ins T true,execSquare p ins T false])[0]?).getD (noStream T)

private theorem run_eq_exec (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (powerDrawing p).run ins T = #[execAdder p ins T] := by
  rw [powerDrawing_run]
  rfl

private theorem lookup_default (a : Array (Array (Option TV))) (q T t : ℕ) :
    ((a[q]?.getD (noStream T))[t]?.getD none) =
      (a[q]?.bind (·[t]?)).getD none := by
  cases h : a[q]? with
  | none => by_cases ht : t < T+1 <;> simp [noStream,ht]
  | some _ => simp

private theorem component_map (w : ℕ) (upper : Bool) (x : Option TV) :
    (componentBits w upper x).map (fun b => (⟨componentTy w,b⟩ : TV)) =
      (do
        let v ← x
        if w ≤ v.ty.w then
          some (⟨componentTy w,
            v.bits / 2^(if upper then v.ty.w-w else 0) % 2^w⟩ : TV)
        else none) := by
  cases x with
  | none => rfl
  | some v =>
    by_cases hw : w ≤ v.ty.w <;> simp [componentBits,hw]

private theorem execPart_eq (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ)
    (upper : Bool) :
    execPart p ins T upper =
      ((cToRi p.bitWidth (p.bitWidth-1)).run
        #[inputPrefix T (inputAt ins)] T)[if upper then 0 else 1]?.getD (noStream T) := by
  cases upper <;>
    simp [execPart,execSplit,runBlockStreams,powerSplit,Netlist.sem,noStream,List.range_succ]

private theorem part_sample (p : PowerP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (upper : Bool) (ht : t ≤ T) :
    (execPart p ins T upper)[t]?.getD none =
      (componentBits p.bitWidth upper (inputAt ins t)).map
        (fun b => ⟨componentTy p.bitWidth,b⟩) := by
  have h := cToRi_complete_sample p.bitWidth ((p.bitWidth-1 : ℕ) : ℤ)
    T t #[inputPrefix T (inputAt ins)] ht
  rw [cToRi_full_legacy] at h
  simp only [CToRiSample] at h
  have h0 := h.1
  have h1 := h.2
  cases upper
  · rw [execPart_eq,component_map]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [lookup_default]
    simpa [inputPrefix,componentTy,show t < T+1 by omega] using h1
  · rw [execPart_eq,component_map]
    simp only [↓reduceIte]
    rw [lookup_default]
    simpa [inputPrefix,componentTy,show t < T+1 by omega] using h0

private theorem square_comb (w L : ℕ) (b : ℕ) :
    (Prim.mult L false true).evalComb
      [⟨componentTy w,b⟩,⟨componentTy w,b⟩] =
      some ⟨squareTy w,squareBits w b⟩ := by
  simp [Prim.evalComb,componentTy,squareTy,squareBits,TV.val,toBits]

private theorem sum_comb (w L a b : ℕ) :
    (Prim.addSub false .unsigned (2*w+1) (2*(w : ℤ)) .truncate .wrap L).evalComb
      [⟨squareTy w,a⟩,⟨squareTy w,b⟩] =
      some ⟨outputTy w,sumBits w a b⟩ := by
  have hbp : ((w-1 : ℕ) : ℤ)+(w-1 : ℕ) ≤ 2*(w : ℤ) := by omega
  simp [Prim.evalComb,squareTy,outputTy,sumBits,TV.val,requant,hbp,
    fit,toBits]

private theorem register_typed (L t : ℕ) (ty : Ty) (f : ℕ → Option ℕ) :
    (do
      let now ← (f t).map (fun b => (⟨ty,b⟩ : TV))
      if L = 0 then some now
      else if L ≤ t then (f (t-L)).map (fun b => (⟨ty,b⟩ : TV))
      else some {now with bits := 0}) =
    (registerBits L f t).map (fun b => (⟨ty,b⟩ : TV)) := by
  by_cases hz : L = 0
  · subst L
    cases h : f t <;> simp [registerBits,h]
  · by_cases ht : L ≤ t <;>
      cases h : f t <;> simp [registerBits,h,hz,ht]

private theorem mult_run_sample (ins : Array (Array (Option TV))) (T t L : ℕ)
    (a b : Array (Option TV)) (ht : t ≤ T) :
    (((runBlockStreams ins T (.mult L false true) [a,b])[0]?).getD (noStream T))[t]?.getD none =
      (do
        let now ← (do
          (Prim.mult L false true).evalComb
            (← [a[t]?.getD none,b[t]?.getD none].mapM id) : Option TV)
        if L = 0 then some now
        else if L ≤ t then
          (do
            (Prim.mult L false true).evalComb
              (← [a[t-L]?.getD none,b[t-L]?.getD none].mapM id))
        else some {now with bits := 0}) := by
  simp [runBlockStreams,Prim.stateful,Prim.latency,show t < T+1 by omega,Option.bind_assoc]

private theorem addSub_run_sample (ins : Array (Array (Option TV))) (T t : ℕ)
    (sub : Bool) (ar : Arith) (n : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (L : ℕ)
    (a b : Array (Option TV)) (ht : t ≤ T) :
    (((runBlockStreams ins T (.addSub sub ar n bp q o L) [a,b])[0]?).getD
        (noStream T))[t]?.getD none =
      (do
        let now ← (do
          (Prim.addSub sub ar n bp q o L).evalComb
            (← [a[t]?.getD none,b[t]?.getD none].mapM id) : Option TV)
        if L = 0 then some now
        else if L ≤ t then
          (do
            (Prim.addSub sub ar n bp q o L).evalComb
              (← [a[t-L]?.getD none,b[t-L]?.getD none].mapM id))
        else some {now with bits := 0}) := by
  simp [runBlockStreams,Prim.stateful,Prim.latency,show t < T+1 by omega,Option.bind_assoc]

private theorem square_sample (p : PowerP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (upper : Bool) (ht : t ≤ T) :
    (execSquare p ins T upper)[t]?.getD none =
      (squareHistory p (inputAt ins) upper t).map
        (fun b => ⟨squareTy p.bitWidth,b⟩) := by
  let f := fun s => (componentBits p.bitWidth upper (inputAt ins s)).map
    (squareBits p.bitWidth)
  have hc (s : ℕ) (hs : s ≤ T) :
      (do
          (Prim.mult p.multLatency false true).evalComb
            (← [(execPart p ins T upper)[s]?.getD none,
              (execPart p ins T upper)[s]?.getD none].mapM id)) =
      (f s).map (fun b => (⟨squareTy p.bitWidth,b⟩ : TV)) := by
    rw [part_sample p ins T s upper hs]
    cases h : componentBits p.bitWidth upper (inputAt ins s) <;>
      simp [f,h,square_comb]
  have hnow := hc t ht
  have hpast := hc (t-p.multLatency) (by omega)
  rw [execSquare,mult_run_sample ins T t p.multLatency _ _ ht,hnow,hpast,
    register_typed p.multLatency t (squareTy p.bitWidth) f]
  rfl

private theorem adder_sample (p : PowerP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    (execAdder p ins T)[t]?.getD none = optionalSpec p (inputAt ins) t := by
  have hc (s : ℕ) (hs : s ≤ T) :
      (do
          (Prim.addSub false .unsigned (2*p.bitWidth+1) (2*(p.bitWidth : ℤ))
              .truncate .wrap p.addLatency).evalComb
            (← [(execSquare p ins T true)[s]?.getD none,
              (execSquare p ins T false)[s]?.getD none].mapM id)) =
      (sumHistory p (inputAt ins) s).map
        (fun b => (⟨outputTy p.bitWidth,b⟩ : TV)) := by
    rw [square_sample p ins T s true hs,square_sample p ins T s false hs]
    cases hr : squareHistory p (inputAt ins) true s <;>
      cases hi : squareHistory p (inputAt ins) false s <;>
      simp [sumHistory,hr,hi,sum_comb]
  have hnow := hc t ht
  have hpast := hc (t-p.addLatency) (by omega)
  rw [execAdder,addSub_run_sample ins T t _ _ _ _ _ _ p.addLatency _ _ ht,hnow,hpast,
    register_typed p.addLatency t (outputTy p.bitWidth) (sumHistory p (inputAt ins))]
  rfl

/-- Complete arbitrary optional-input sample theorem for the actual optimized
six-node drawing, including varying input metadata, short arrays, narrow inputs,
zero widths and both zero/nonzero latency choices. -/
theorem run_optional_contract (p : PowerP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T) :
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
      optionalSpec p (inputAt ins) t := by
  rw [run_eq_exec]
  simpa using adder_sample p ins T t ht

theorem output_shape (p : PowerP) (ins : Array (Array (Option TV))) (T : ℕ) :
    ∃ out, (powerDrawing p).run ins T = #[out] ∧ out.size = T+1 := by
  refine ⟨execAdder p ins T,run_eq_exec p ins T,?_⟩
  simp [execAdder,runBlockStreams,Prim.stateful]

/-- The public output always has the declared width, unsigned interpretation,
binary point and non-Boolean metadata whenever it is present. -/
theorem optional_metadata (p : PowerP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (v : TV) (ht : t ≤ T)
    (hv : (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none = some v) :
    v.ty = outputTy p.bitWidth := by
  rw [run_optional_contract p ins T t ht] at hv
  cases h : optionalBits p (inputAt ins) t with
  | none => simp [optionalSpec,h] at hv
  | some b =>
    simp [optionalSpec,h] at hv
    exact congrArg TV.ty hv.symm

theorem output_word_bound (p : PowerP) (ins : Array (Array (Option TV)))
    (T t : ℕ) (v : TV) (ht : t ≤ T)
    (hv : (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none = some v) :
    v.bits < 2^(2*p.bitWidth+1) := by
  rw [run_optional_contract p ins T t ht] at hv
  cases h : optionalBits p (inputAt ins) t with
  | none => simp [optionalSpec,h] at hv
  | some b =>
    simp [optionalSpec,h] at hv
    rw [← hv]
    exact optionalBits_bound p (inputAt ins) t b h

theorem component_missing (w : ℕ) (upper : Bool) :
    componentBits w upper none = none := rfl

theorem component_undersized (w : ℕ) (upper : Bool) (v : TV) (hw : v.ty.w < w) :
    componentBits w upper (some v) = none := by
  simp [componentBits,show ¬ w ≤ v.ty.w by omega]

theorem current_absence (p : PowerP) (h : ℕ → Option TV) (t : ℕ)
    (hh : h t = none) : optionalSpec p h t = none := by
  simp [optionalSpec,optionalBits,registerBits,sumHistory,squareHistory,componentBits,hh]

theorem current_undersized (p : PowerP) (h : ℕ → Option TV) (t : ℕ) (v : TV)
    (hh : h t = some v) (hw : v.ty.w < p.bitWidth) : optionalSpec p h t = none := by
  simp [optionalSpec,optionalBits,registerBits,sumHistory,squareHistory,componentBits,hh,
    show ¬ p.bitWidth ≤ v.ty.w by omega]

/-- A supplied sample is wide enough for both source slices. -/
def inputReady (w : ℕ) (x : Option TV) : Prop :=
  ∃ v, x = some v ∧ w ≤ v.ty.w

theorem component_present (w : ℕ) (upper : Bool) (x : Option TV) :
    (componentBits w upper x).isSome = true ↔ inputReady w x := by
  cases x with
  | none => simp [componentBits,inputReady]
  | some v =>
    by_cases hw : w ≤ v.ty.w <;> simp [componentBits,inputReady,hw]

theorem registerBits_present (L : ℕ) (f : ℕ → Option ℕ) (t : ℕ) :
    (registerBits L f t).isSome = true ↔
      (f t).isSome = true ∧ (L ≤ t → (f (t-L)).isSome = true) := by
  cases h : f t with
  | none => simp [registerBits,h]
  | some b =>
    by_cases ht : L ≤ t <;> simp [registerBits,h,ht]

private theorem square_present (p : PowerP) (h : ℕ → Option TV) (upper : Bool) (t : ℕ) :
    (squareHistory p h upper t).isSome = true ↔
      inputReady p.bitWidth (h t) ∧
      (p.multLatency ≤ t → inputReady p.bitWidth (h (t-p.multLatency))) := by
  simp [squareHistory,registerBits_present,component_present]

private theorem sum_present (p : PowerP) (h : ℕ → Option TV) (t : ℕ) :
    (sumHistory p h t).isSome = true ↔
      (squareHistory p h true t).isSome = true ∧
      (squareHistory p h false t).isSome = true := by
  cases hr : squareHistory p h true t <;>
    cases hi : squareHistory p h false t <;> simp [sumHistory,hr,hi]

/-- Exact source-side service conditions for modeled output presence. Both
register stages impose their current-input guard. In steady state this checks
the four clocks t, t-M, t-A and t-A-M; coincident clocks need no separate sample. -/
theorem optional_presence (p : PowerP) (h : ℕ → Option TV) (t : ℕ) :
    (optionalSpec p h t).isSome = true ↔
      (inputReady p.bitWidth (h t) ∧
        (p.multLatency ≤ t → inputReady p.bitWidth (h (t-p.multLatency)))) ∧
      (p.addLatency ≤ t →
        inputReady p.bitWidth (h (t-p.addLatency)) ∧
        (p.multLatency ≤ t-p.addLatency →
          inputReady p.bitWidth (h (t-p.addLatency-p.multLatency)))) := by
  simp [optionalSpec,optionalBits,registerBits_present,sum_present,square_present]

theorem run_presence (p : PowerP) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    ((((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none).isSome = true ↔
      (inputReady p.bitWidth (inputAt ins t) ∧
        (p.multLatency ≤ t → inputReady p.bitWidth (inputAt ins (t-p.multLatency)))) ∧
      (p.addLatency ≤ t →
        inputReady p.bitWidth (inputAt ins (t-p.addLatency)) ∧
        (p.multLatency ≤ t-p.addLatency →
          inputReady p.bitWidth (inputAt ins (t-p.addLatency-p.multLatency)))) := by
  rw [run_optional_contract p ins T t ht]
  exact optional_presence p (inputAt ins) t

private theorem register_causal (L t : ℕ) (f g : ℕ → Option ℕ)
    (h : ∀ s ≤ t, f s = g s) : registerBits L f t = registerBits L g t := by
  simp [registerBits,h t (by omega),h (t-L) (by omega)]

theorem optional_causal (p : PowerP) (h k : ℕ → Option TV) (t : ℕ)
    (hk : ∀ s ≤ t, h s = k s) : optionalSpec p h t = optionalSpec p k t := by
  have hs (upper : Bool) (s : ℕ) (hst : s ≤ t) :
      squareHistory p h upper s = squareHistory p k upper s := by
    apply register_causal
    intro j hj
    rw [hk j (by omega)]
  have ha (s : ℕ) (hst : s ≤ t) : sumHistory p h s = sumHistory p k s := by
    simp only [sumHistory,hs true s hst,hs false s hst]
  have hb : optionalBits p h t = optionalBits p k t := register_causal _ _ _ _ ha
  simp [optionalSpec,hb]

/-- Arbitrarily extended finite executions agree on every already supplied
prefix. This is an unbounded-history statement, quantified over all horizons. -/
theorem run_prefix_consistent (p : PowerP) (ins other : Array (Array (Option TV)))
    (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U)
    (h : ∀ s ≤ t, inputAt ins s = inputAt other s) :
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
      (((powerDrawing p).run other U)[0]?.bind (·[t]?)).getD none := by
  rw [run_optional_contract p ins T t ht,run_optional_contract p other U t hu]
  exact optional_causal p (inputAt ins) (inputAt other) t h

/-- A model-convention counterexample: the old word is present, but the missing
current word suppresses its one-cycle-delayed output. No physical enable or
valid signal is asserted by this fact. -/
theorem missing_current_suppresses_old :
    (((powerDrawing ⟨1,0,1⟩).run #[#[some ⟨{w := 2},1⟩,none]] 1)[0]?.bind
      (·[1]?)).getD none = none := by
  rw [run_optional_contract _ _ _ _ (by omega)]
  decide

/-- Actual runner witnesses for overlapping upper/lower slices at a three-bit
input, ignored input metadata, and a rejected one-bit input to two-bit slices. -/
theorem noncanonical_input_witnesses :
    (((powerDrawing ⟨2,0,0⟩).run #[#[some ⟨{w := 3},5⟩]] 0)[0]?.bind
      (·[0]?)).getD none = some ⟨{w := 5,bp := 4},20⟩ ∧
    (((powerDrawing ⟨2,0,0⟩).run
      #[#[some ⟨{w := 3,arith := .signed,bp := -7,bool := true},5⟩]] 0)[0]?.bind
      (·[0]?)).getD none = some ⟨{w := 5,bp := 4},20⟩ ∧
    (((powerDrawing ⟨2,0,0⟩).run #[#[some ⟨{w := 1},1⟩]] 0)[0]?.bind
      (·[0]?)).getD none = none := by
  constructor
  · rw [run_optional_contract _ _ _ _ (by omega)]
    decide
  · constructor
    · rw [run_optional_contract _ _ _ _ (by omega)]
      decide
    · rw [run_optional_contract _ _ _ _ (by omega)]
      decide

/-- The port table specifies the packing width only. Equal width and payload
at the input suffice even when arithmetic flags and binary points vary. -/
theorem packed_prefix (p : PowerP) (ins other : Array (Array (Option TV)))
    (T t : ℕ) (ht : t ≤ T)
    (h : ∀ s ≤ t, ∃ a b : TV, inputAt ins s = some a ∧ inputAt other s = some b ∧
      a.ty.w = b.ty.w ∧ a.bits = b.bits) :
    (((powerDrawing p).run ins T)[0]?.bind (·[t]?)).getD none =
    (((powerDrawing p).run other T)[0]?.bind (·[t]?)).getD none := by
  have hs (upper : Bool) (s : ℕ) (hst : s ≤ t) :
      squareHistory p (inputAt ins) upper s = squareHistory p (inputAt other) upper s := by
    apply register_causal
    intro j hj
    obtain ⟨a,b,ha,hb,hw,hx⟩ := h j (le_trans hj hst)
    simp [componentBits, ha, hb, hw, hx]
  have ha (s : ℕ) (hst : s ≤ t) :
      sumHistory p (inputAt ins) s = sumHistory p (inputAt other) s := by
    simp only [sumHistory, hs true s hst, hs false s hst]
  have hb : optionalBits p (inputAt ins) t = optionalBits p (inputAt other) t :=
    register_causal _ _ _ _ ha
  rw [run_optional_contract p ins T t ht, run_optional_contract p other T t ht]
  simp only [optionalSpec, hb]

/-- Both stored multipliers take identical operands from their own signed
component. Full precision preserves twice its width and binary point. -/
theorem square_formats (p : PowerP) (hw : 0 < p.bitWidth) (b : ℕ) :
    let w := p.bitWidth
    let v : TV := ⟨{w := w, arith := .signed, bp := (w : ℤ)-1}, b⟩
    let y : TV := ⟨{w := 2*w, arith := .signed, bp := 2*((w : ℤ)-1)}, squareBits w b⟩
    ((powerDrawing p).prim .realSquare).bind (·.evalComb [v,v]) = some y ∧
    ((powerDrawing p).prim .imagSquare).bind (·.evalComb [v,v]) = some y := by
  have h := square_comb p.bitWidth p.multLatency b
  unfold componentTy squareTy at h
  rw [show ((p.bitWidth-1 : ℕ) : ℤ) = (p.bitWidth : ℤ)-1 by omega,
    ← two_mul, ← two_mul] at h
  exact ⟨h,h⟩

end Casper.Blocks.PowerFamily

namespace Casper.Blocks.PowerFamily.Simulink
open Casper.Simulink Casper.HW

def inputs (p : PowerP) : Ports := single (packed (2 * p.bitWidth))
def outputs (p : PowerP) : Ports := single (outputTy p.bitWidth)

/-- Alignment through the square and sum register banks, in that order. -/
def block (p : PowerP) : SimulinkBlock (inputs p) (outputs p) :=
  Bridge.dataBlock (.ok (powerDrawing p)) Bridge.unary (fun _ => 0)
    (p.multLatency + p.addLatency)

def frame (p : PowerP) (x : Stream (inputs p)) (t : Nat) (y : Option TV) :
    PortFrame (outputs p) :=
  ⟨fun _ => Bridge.unpack (outputTy p.bitWidth) y,
    shift (p.multLatency + p.addLatency) false (pulses x) t⟩

theorem spec (p : PowerP) : Spec (block p) (fun x t =>
    frame p x t (optionalSpec p (inputAt (Bridge.unary x t)) t)) := by
  intro x
  funext t
  exact congrArg (frame p x t) (run_optional_contract p (Bridge.unary x t) t t le_rfl)

theorem sync (p : PowerP) : SyncContract (block p) (p.multLatency + p.addLatency) :=
  Bridge.data_sync _ _ _ _ rfl rfl

end Casper.Blocks.PowerFamily.Simulink
