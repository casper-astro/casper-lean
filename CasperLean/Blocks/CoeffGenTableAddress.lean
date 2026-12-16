/- Actual table address generation: counter, high-bit slice and optional bit reversal. -/
import CasperLean.Blocks.CoeffGenTableRunStreams
import CasperLean.Blocks.TwiddleStageTwoCounter
import CasperLean.Blocks.CoeffGenBitReverseProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cgtCounterCfg (c : CGTableContext) : CounterCfg :=
  {w := c.plan.tableBits+c.p.stepPeriod, rst := true, en := c.p.async}

def cgtCounterSources (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : List CGTableStream :=
  [cgtInput ins T 0] ++ if c.p.async then [cgtInput ins T 1] else []

/-- The unmodified primitive recurrence, with arbitrary optional/type-varying controls. -/
def cgtCounterTrace (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : ℕ → Option TV :=
  twiddleStageTwoCounterTrace (cgtCounterCfg c)
    (fun s => (cgtCounterSources c ins T).map fun x => x[s]?.getD none)

@[simp] theorem cgtInput_sample (ins : Array CGTableStream) (T k t : ℕ) (ht : t ≤ T) :
    (cgtInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [cgtInput,show t<T+1 by omega]

/-- The sample is the actual counter state before this cycle's control transition. -/
theorem cgtCounter_sample (c : CGTableContext) (ins : Array CGTableStream) (T t : ℕ) (ht : t ≤ T) :
    (cgtAt (cgtCounter c ins T) T 0)[t]?.getD none = cgtCounterTrace c ins T t := by
  rw [cgtAt,cgtNone,run_sample_default]
  simpa [cgtCounter,cgtCounterTrace,cgtCounterCfg,cgtCounterSources] using
    twiddleStageTwoCounter_sample (cgtCounterCfg c) ins T t ht (cgtCounterSources c ins T)

/-- Reset takes priority over enable; a missing control is not silently replaced. -/
theorem cgtCounter_value (c : CGTableContext) (ins : Array CGTableStream) (T t : ℕ) (ht : t ≤ T)
    (rst en : ℕ → Bool)
    (hr : ∀ s<t, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : c.p.async = true → ∀ s<t, (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s))) :
    (cgtAt (cgtCounter c ins T) T 0)[t]?.getD none =
      some ⟨{w:=c.plan.tableBits+c.p.stepPeriod},
        twiddleStageTwoPhase (c.plan.tableBits+c.p.stepPeriod) c.p.async rst en t⟩ := by
  rw [cgtCounter_sample c ins T t ht]
  apply twiddleStageTwoCounter_value
  intro s hs
  cases ha : c.p.async
  · simp [cgtCounterSources,ha,cgtInput_sample ins T 0 s (by omega),hr s hs]
  · simp [cgtCounterSources,ha,cgtInput_sample ins T 0 s (by omega),
      cgtInput_sample ins T 1 s (by omega),hr s hs,he ha s hs]

private theorem cgt_slice_sample (ins : Array CGTableStream) (T t n : ℕ) (src : CGTableStream)
    (ht : t ≤ T) :
    ((runBlockStreams ins T (.sliceU n 0 false) [src])[0]?.bind (·[t]?)).getD none =
      (src[t]?.getD none).bind (fun v => (Prim.sliceU n 0 false).evalComb [v]) := by
  cases h : src[t]?.getD none <;>
    simp [runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,h]

/-- The generated upper slice operates on the actual optional counter state. -/
theorem cgtSlice_sample (c : CGTableContext) (ins : Array CGTableStream) (T t : ℕ) (ht : t ≤ T) :
    (cgtAt (cgtSlice c ins T) T 0)[t]?.getD none =
      (cgtCounterTrace c ins T t).bind (fun v => (Prim.sliceU c.plan.tableBits 0 false).evalComb [v]) := by
  rw [cgtAt,cgtNone,run_sample_default]
  change ((runBlockStreams ins T (.sliceU c.plan.tableBits 0 false)
    [cgtAt (cgtCounter c ins T) T 0])[0]?.bind (·[t]?)).getD none = _
  rw [cgt_slice_sample ins T t c.plan.tableBits _ ht,cgtCounter_sample c ins T t ht]

/-- Index before optional bit reversal: the counter's high table-width bits. -/
def cgtTableIndex (c : CGTableContext) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  twiddleStageTwoPhase (c.plan.tableBits+c.p.stepPeriod) c.p.async rst en t /
    2^c.p.stepPeriod % 2^c.plan.tableBits

/-- Exact typed slice under a present reset/enable prefix. -/
theorem cgtSlice_value (c : CGTableContext) (ins : Array CGTableStream) (T t : ℕ) (ht : t ≤ T)
    (rst en : ℕ → Bool)
    (hr : ∀ s<t, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : c.p.async = true → ∀ s<t, (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s))) :
    (cgtAt (cgtSlice c ins T) T 0)[t]?.getD none = some ⟨{w:=c.plan.tableBits},cgtTableIndex c rst en t⟩ := by
  rw [cgtSlice_sample c ins T t ht]
  have hc := cgtCounter_value c ins T t ht rst en hr he
  rw [cgtCounter_sample c ins T t ht] at hc
  rw [hc]
  simp [Prim.evalComb,cgtTableIndex,Prim.sliceTy]


/-- In-order tables invoke the original bit_reverse child on that sliced index. -/
theorem cgtReverse_value (c : CGTableContext) (ins : Array CGTableStream) (T t : ℕ)
    (ht : t ≤ T) (hn : 0<c.plan.tableBits) (rst en : ℕ → Bool)
    (hr : ∀ s<t, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : c.p.async = true → ∀ s<t, (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s))) :
    (cgtAt (cgtReverse c ins T) T 0)[t]?.getD none =
      some ⟨{w:=c.plan.tableBits},(cgBitRev c.plan.tableBits (cgtTableIndex c rst en t : ℤ)).toNat⟩ := by
  have hfit : cgtTableIndex c rst en t < 2^c.plan.tableBits := by
    simp only [cgtTableIndex]
    exact Nat.mod_lt _ (by positivity)
  have hx : (#[cgtAt (cgtSlice c ins T) T 0][0]?.bind (·[t]?)).getD none =
      some ⟨{w:=c.plan.tableBits},cgtTableIndex c rst en t⟩ := by
    simpa using cgtSlice_value c ins T t ht rst en hr he
  have h := coeffGen_bitReverse_sem_value c.plan.tableBits hn 64 T t
    #[cgtAt (cgtSlice c ins T) T 0] (cgtTableIndex c rst en t) ht hfit hx
  rw [cgtAt,cgtNone,run_sample_default]
  unfold cgtReverse coeffGenTableReverse
  rw [run_lib_sample ins T "casper_library_misc/bit_reverse"
    [("n_bits",toString c.plan.tableBits)] 1 1 (Netlist.sem 64 (bitReverse c.plan.tableBits))
    [cgtAt (cgtSlice c ins T) T 0] 0 t (by omega)]
  exact h

def cgtAddressIndex (c : CGTableContext) (rst en : ℕ → Bool) (t : ℕ) : ℕ :=
  if c.plan.inorder then (cgBitRev c.plan.tableBits (cgtTableIndex c rst en t : ℤ)).toNat
  else cgtTableIndex c rst en t

/-- Exact actual child address, with the in-order source's bit reversal preserved. -/
theorem cgtAddress_value (c : CGTableContext) (ins : Array CGTableStream) (T t : ℕ)
    (ht : t ≤ T) (hn : 0<c.plan.tableBits) (rst en : ℕ → Bool)
    (hr : ∀ s<t, (ins[0]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (rst s)))
    (he : c.p.async = true → ∀ s<t, (ins[1]?.bind (·[s]?)).getD none = some (twiddleStageTwoControl (en s))) :
    (cgtAddress c ins T)[t]?.getD none = some ⟨{w:=c.plan.tableBits},cgtAddressIndex c rst en t⟩ := by
  cases ho : c.plan.inorder
  · simpa [cgtAddress,cgtAddressIndex,ho] using cgtSlice_value c ins T t ht rst en hr he
  · simpa [cgtAddress,cgtAddressIndex,ho] using cgtReverse_value c ins T t ht hn rst en hr he

/-- No reset/stalls: stepPeriod holds each address for 2^stepPeriod cycles. -/
theorem cgtTableIndex_free (c : CGTableContext) (t : ℕ) :
    cgtTableIndex c (fun _ => false) (fun _ => true) t =
      t / 2^c.p.stepPeriod % 2^c.plan.tableBits := by
  rw [cgtTableIndex,twiddleStageTwoPhase_free,
    show c.plan.tableBits+c.p.stepPeriod = c.p.stepPeriod+c.plan.tableBits by omega,
    pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod]

end Casper.Blocks
