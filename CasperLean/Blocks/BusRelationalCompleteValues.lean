import CasperLean.Blocks.BusRelationalCompleteEnable

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Independent exact fixed-point comparison at the finer binary point. -/
def busRelationalCompareSample (r : BusRelation) (x y : Option TV) : Option TV := do
  let a ← x
  let b ← y
  pure ⟨{w:=1,bool:=true},r.bit a b⟩

/-- The canonical disabled primitive requires a current comparison before
latency selection. Missing samples are a model extension, not vendor validity. -/
def busRelationalDisabledSample (r : BusRelation) (L : ℕ)
    (x y : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← busRelationalCompareSample r (x t) (y t)
  if L=0 then return now
  else if L≤t then busRelationalCompareSample r (x (t-L)) (y (t-L))
  else return ⟨{w:=1,bool:=true},0⟩

/-- Exact actual primitive stream execution for arbitrary optional operands,
all type metadata/widths, every latency, and every comparison mode. -/
theorem busRelational_disabled_runBlockStreams (r : BusRelation) (L T t : ℕ)
    (external : Array (Array (Option TV))) (a b : Array (Option TV)) (ht : t≤T) :
    (((runBlockStreams external T (.relational r.mode L) [a,b])[0]?.bind (·[t]?)).getD none)=
      busRelationalDisabledSample r L (fun s => a[s]?.getD none) (fun s => b[s]?.getD none) t := by
  simp [runBlockStreams,Prim.arity,Prim.latency,Prim.outPorts,Prim.stateful,show t<T+1 by omega,
    busRelationalDisabledSample,busRelationalCompareSample]
  cases ha : a[t]?.getD none <;> cases hb : b[t]?.getD none <;>
    simp [ha,hb,BusRelation.evalComb]
  split_ifs <;> try simp_all [BusRelation.evalComb]
  cases hpa : a[t-L]?.getD none <;> cases hpb : b[t-L]?.getD none <;> simp [hpa,hpb,BusRelation.evalComb]

/-- Numeric law is independent of primitive dispatch and retains each operand's
signed coefficient and binary point before comparing at the finer point. -/
theorem busRelational_compare_numeric (r : BusRelation) (x y : TV) :
    busRelationalCompareSample r (some x) (some y)=some ⟨{w:=1,bool:=true},
      if r.test (x.val*2^(max x.ty.bp y.ty.bp-x.ty.bp).toNat)
        (y.val*2^(max x.ty.bp y.ty.bp-y.ty.bp).toNat) then 1 else 0⟩ := rfl

/-- Present operands discharge the current-presence guard and yield exactly L
cycles latency, including canonical Boolean zero during startup. -/
theorem busRelational_disabled_present (r : BusRelation) (L t : ℕ)
    (x y : ℕ → TV) :
    busRelationalDisabledSample r L (fun s=>some (x s)) (fun s=>some (y s)) t =
      some ⟨{w:=1,bool:=true},if t < L then 0 else r.bit (x (t-L)) (y (t-L))⟩ := by
  simp [busRelationalDisabledSample,busRelationalCompareSample]
  split_ifs <;> simp_all <;> omega

/-- Unconditional optional metadata and bit bound, with no own-output premise. -/
theorem busRelational_disabled_boolean (r : BusRelation) (L t : ℕ)
    (x y : ℕ → Option TV) :
    match busRelationalDisabledSample r L x y t with
    | none => True
    | some v => v.ty={w:=1,bool:=true} ∧ v.bits<2 ∧ v.val=(v.bits:ℤ) := by
  have hb (a b : TV) : r.bit a b≤1 := by
    have h := BusRelation.bit_lt r a b
    omega
  unfold busRelationalDisabledSample busRelationalCompareSample
  cases x t <;> cases y t <;> simp
  split_ifs <;> simp [hb,TV.val,Casper.Fixed.ofBits]
  cases hx : x (t-L) <;> cases hy : y (t-L) <;> simp [hx,hy,hb,TV.val,Casper.Fixed.ofBits]

end Casper.Blocks
