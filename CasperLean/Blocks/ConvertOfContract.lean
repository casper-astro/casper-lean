import CasperLean.Blocks.ConvertOfOptional
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

namespace Casper.ConvertOfFamily
open Casper.HW Optional

/-- The public data input is signed, real, with the declared binary point. -/
def inputTy (c : Config) : Ty :=
  { w := c.wi.toNat, arith := .signed, bp := c.bi }

/-- The converted output has the declared signed format. -/
def outputTy (c : Config) : Ty :=
  { w := c.wo.toNat, arith := .signed, bp := c.bo }

/-- The sideband is Boolean, with unsigned metadata and binary point zero. -/
def flagTy : Ty := { w := 1, bool := true }

def flagWord (b : Bool) : TV := ⟨flagTy, if b then 1 else 0⟩

/-- Zero-based array-port sampling; physical dout/of are array ports 0/1. -/
def sample (streams : Array (Array (Option TV))) (port t : Nat) : Option TV :=
  (streams[port]?.bind (·[t]?)).getD none

/-- Only input port 1 and the finite horizon are constrained. Extra arrays,
later samples and the unbounded continuation of x are arbitrary. -/
def InputPrefix (c : Config) (ins : Array (Array (Option TV))) (T : Nat)
    (x : Nat → Nat) : Prop :=
  ∀ t ≤ T, sample ins 0 t = some ⟨inputTy c, x t⟩

/-- Explicit finite physical input realizing any chosen word history. -/
def denseInputs (c : Config) (x : Nat → Nat) (T : Nat) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map fun t => some ⟨inputTy c, x t⟩]

/-- Additional physical-word evidence, not an assumed output equation. -/
def Canonical (c : Config) (x : Nat → Nat) : Prop := ∀ t, x t < 2^c.wi.toNat

/-- Independent data contract, including zero initialization. -/
def dataAt (c : Config) (x : Nat → Nat) (t : Nat) : TV :=
  ⟨outputTy c, if c.latency.toNat ≤ t then word c (x (t-c.latency.toNat)) else 0⟩

/-- Independent stock-detector contract, aligned to the data input event. -/
def flagAt (c : Config) (x : Nat → Nat) (t : Nat) : TV :=
  flagWord (if c.latency.toNat ≤ t then stockFlag c (x (t-c.latency.toNat)) else false)

/-- The public contract has exactly two present streams of T+1 samples. -/
def independentTrace (c : Config) (x : Nat → Nat) (T : Nat) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (fun t => some (dataAt c x t)),
    (List.range (T+1)).toArray.map (fun t => some (flagAt c x t))]

theorem denseInputs_prefix (c : Config) (x : Nat → Nat) (T : Nat) :
    InputPrefix c (denseInputs c x T) T x := by
  intro t ht
  simp [sample, denseInputs, show t < T+1 by omega]

theorem inputPrefix_mono (c : Config) (ins : Array (Array (Option TV)))
    (T U : Nat) (x : Nat → Nat) (h : InputPrefix c ins U x) (hTU : T ≤ U) :
    InputPrefix c ins T x := by
  intro t ht
  exact h t (by omega)


theorem signed_data (c : Config) (raw : Nat) :
    dataValue c ⟨inputTy c, raw⟩ = ⟨outputTy c,word c raw⟩ := by
  unfold word
  rw [fitted_eq_primitive]
  rfl

theorem signed_carry (c : Config) (raw : Nat) :
    roundedValue c ⟨inputTy c,raw⟩ =
      ⟨{w := (roundedWidth c).toNat, arith := .signed,bp := c.bo},
       Fixed.toBits (roundedWidth c).toNat (quantized c raw)⟩ := by
  rw [quantized_eq_primitive]; rfl

theorem run_data (c : Config) (hp : Productive c) (ins : Inputs) (x : Nat → Nat) (T t : Nat)
    (hx : InputPrefix c ins T x) (ht : t ≤ T) :
    sample ((generated c).run ins T) 0 t = some (dataAt c x t) := by
  have hv : ∀ u ≤ T, inputAt ins u = some ⟨inputTy c,x u⟩ := hx
  rw [generated_run_spec]
  simp [sample,specTrace,productive_not_empty c hp,trace_at T _ t ht,dataOutput,registerTV,hv t ht,
    hv (t-c.latency.toNat) (by omega),signed_data,dataAt]
  split <;> rfl

theorem zero_field (w n : Nat) : outside (field w n 0) = false := by
  simp [field,decode,outside]

theorem run_flag (c : Config) (hp : Productive c) (ins : Inputs) (x : Nat → Nat) (T t : Nat)
    (hx : InputPrefix c ins T x) (ht : t ≤ T) :
    sample ((generated c).run ins T) 1 t = some (flagAt c x t) := by
  have hv : ∀ u ≤ T, inputAt ins u = some ⟨inputTy c,x u⟩ := hx
  rw [generated_run_spec]
  simp only [sample,specTrace,productive_not_empty c hp,↓reduceIte]
  change (trace T (flagOutput c ins))[t]?.getD none = _
  rw [trace_at T _ t ht]
  unfold flagOutput flagAt stockFlag
  cases h : detector c with
  | never => simp; rfl
  | raw =>
    simp [registerTV,hv t ht,hv (t-c.latency.toNat) (by omega),decode_eq_fixed]
    split <;> rename_i hl <;> simp [hl] <;> rfl
  | direct =>
    have hs := (productive_slice_bound c hp (Or.inl h)).2.1
    have hr := ((detector_exact c).2.2.1.mp h).2.2
    simp only [sourceWidth,hr,↓reduceIte] at hs
    simp [registerTV,hv t ht,hv (t-c.latency.toNat) (by omega),highValue,inputTy,hs]
    split <;> rename_i hl <;> simp [hl] <;> rfl
  | rounded =>
    have hs := (productive_slice_bound c hp (Or.inr h)).2.1
    have hr := ((detector_exact c).2.2.2.mp h).2.2
    simp only [sourceWidth,hr,↓reduceIte] at hs
    by_cases hl : c.latency.toNat ≤ t
    · simp [registerTV,hv t ht,hv (t-c.latency.toNat) (by omega),hl,signed_carry,highValue,hs]
      rfl
    · simp [registerTV,hv t ht,hl,signed_carry,highValue,hs,zero_field]
      rfl

theorem run_shape (c : Config) (hp : Productive c) (ins : Inputs) (T : Nat) :
    ((generated c).run ins T).size = 2 ∧
    ∀ j < 2, (((generated c).run ins T)[j]?.getD #[]).size = T+1 := by
  have h := generated_run_shape c ins T
  rw [ite_eq_right (productive_not_empty c hp)] at h
  exact ⟨h.1,by rw [← h.1]; exact h.2⟩

private theorem stream_eq_of_samples (a : Array (Option TV)) (T : Nat)
    (f : Nat → TV) (hs : a.size = T+1)
    (hv : ∀ t ≤ T, a[t]?.getD none = some (f t)) :
    a = (List.range (T+1)).toArray.map (fun t => some (f t)) := by
  apply Array.ext
  · simpa using hs
  · intro t ht hu
    have hT : t ≤ T := by omega
    have h := hv t hT
    simpa [Array.getElem?_eq_getElem ht, show t < T+1 by omega] using h

/-- Complete equality for the actual generated Graph.run. No internal child
correctness or implementation/specification equality is assumed. -/
theorem run_contract (c : Config) (hp : Productive c)
    (ins : Array (Array (Option TV))) (x : Nat → Nat) (T : Nat)
    (hx : InputPrefix c ins T x) :
    (generated c).run ins T = independentTrace c x T := by
  have hshape := run_shape c hp ins T
  apply Array.ext
  · simpa [independentTrace] using hshape.1
  · intro j hj hk
    have hj' : j < 2 := by omega
    have hlen : (((generated c).run ins T)[j]).size = T+1 := by
      simpa [Array.getElem?_eq_getElem hj] using hshape.2 j hj'
    have hsamp (t : Nat) : sample ((generated c).run ins T) j t =
        (((generated c).run ins T)[j])[t]?.getD none := by
      simp [sample, Array.getElem?_eq_getElem hj]
    interval_cases j
    · change ((generated c).run ins T)[0] =
        (List.range (T+1)).toArray.map (fun t => some (dataAt c x t))
      apply stream_eq_of_samples _ T (dataAt c x) hlen
      intro t ht
      rw [← hsamp]
      exact run_data c hp ins x T t hx ht
    · change ((generated c).run ins T)[1] =
        (List.range (T+1)).toArray.map (fun t => some (flagAt c x t))
      apply stream_eq_of_samples _ T (flagAt c x) hlen
      intro t ht
      rw [← hsamp]
      exact run_flag c hp ins x T t hx ht

/-- The supported resolved domain includes the successful empty graph. -/
theorem resolved_contract (c : Config) (hr : ResolvedDomain c)
    (ins : Array (Array (Option TV))) (x : Nat → Nat) (T : Nat)
    (hx : Productive c → InputPrefix c ins T x) :
    (generated c).run ins T = if Empty c then #[] else independentTrace c x T := by
  rcases hr with he | hp
  · have he := he.2.2
    rw [generated_empty_run c he]
    simp [he]
  · rw [run_contract c hp ins x T (hx hp)]
    simp [productive_not_empty c hp]

/-- During fill both outputs are present, with zero values and prescribed metadata. -/
theorem startup (c : Config) (hp : Productive c)
    (ins : Array (Array (Option TV))) (x : Nat → Nat) (T t : Nat)
    (hx : InputPrefix c ins T x) (ht : t ≤ T) (hs : t < c.latency.toNat) :
    sample ((generated c).run ins T) 0 t = some ⟨outputTy c, 0⟩ ∧
    sample ((generated c).run ins T) 1 t = some (flagWord false) := by
  rw [run_data c hp ins x T t hx ht, run_flag c hp ins x T t hx ht]
  simp [dataAt, flagAt, show ¬ c.latency.toNat ≤ t by omega]

/-- Every input event is delivered at s+L, with aligned data and flag.
Availability through that clock is the entire service hypothesis. -/
theorem progress_delivery (c : Config) (hp : Productive c)
    (ins : Array (Array (Option TV))) (x : Nat → Nat) (T s : Nat)
    (hx : InputPrefix c ins T x) (hs : s+c.latency.toNat ≤ T) :
    sample ((generated c).run ins T) 0 (s+c.latency.toNat) =
        some ⟨outputTy c, word c (x s)⟩ ∧
    sample ((generated c).run ins T) 1 (s+c.latency.toNat) =
        some (flagWord (stockFlag c (x s))) := by
  rw [run_data c hp ins x T _ hx hs, run_flag c hp ins x T _ hx hs]
  simp [dataAt, flagAt]

/-- Clock identities remain meaningful when payload words repeat. -/
def eventOrigin (c : Config) (t : Nat) : Option Nat :=
  if c.latency.toNat ≤ t then some (t-c.latency.toNat) else none

/-- Each event has exactly one delivery clock: no loss or duplicate event index. -/
theorem event_unique_delivery (c : Config) (s t : Nat) :
    eventOrigin c t = some s ↔ t = s+c.latency.toNat := by
  unfold eventOrigin
  split_ifs with h <;> simp_all <;> omega

/-- Delivery preserves strict event order, even for equal payloads. -/
theorem event_order (c : Config) (s u : Nat) :
    s+c.latency.toNat < u+c.latency.toNat ↔ s < u := by omega

/-- Every non-startup output has exactly one contributing input event. -/
theorem output_unique_origin (c : Config) (t : Nat) (ht : c.latency.toNat ≤ t) :
    ∃! s, eventOrigin c t = some s := by
  refine ⟨t-c.latency.toNat, ?_, ?_⟩
  · simp [eventOrigin, ht]
  · intro s hs
    simp [eventOrigin, ht] at hs
    exact hs.symm

/-- The actual data and sideband are bound to the same event identity. -/
theorem runner_event_contract (c : Config) (hp : Productive c)
    (ins : Array (Array (Option TV))) (x : Nat → Nat) (T t s : Nat)
    (hx : InputPrefix c ins T x) (ht : t ≤ T) (he : eventOrigin c t = some s) :
    sample ((generated c).run ins T) 0 t = some ⟨outputTy c, word c (x s)⟩ ∧
    sample ((generated c).run ins T) 1 t = some (flagWord (stockFlag c (x s))) := by
  have he' := (event_unique_delivery c s t).mp he
  subst t
  exact progress_delivery c hp ins x T s hx ht

/-- Extending a legal finite history cannot change an earlier observation.
This permits arbitrary unbounded operation via consistent finite prefixes. -/
theorem prefix_consistency (c : Config) (hp : Productive c)
    (ins₁ ins₂ : Array (Array (Option TV))) (x y : Nat → Nat) (T U t : Nat)
    (hx : InputPrefix c ins₁ T x) (hy : InputPrefix c ins₂ U y)
    (hxy : ∀ s ≤ T, x s = y s) (hTU : T ≤ U) (ht : t ≤ T) :
    sample ((generated c).run ins₁ T) 0 t = sample ((generated c).run ins₂ U) 0 t ∧
    sample ((generated c).run ins₁ T) 1 t = sample ((generated c).run ins₂ U) 1 t := by
  rw [run_data c hp ins₁ x T t hx ht, run_data c hp ins₂ y U t hy (by omega),
    run_flag c hp ins₁ x T t hx ht, run_flag c hp ins₂ y U t hy (by omega)]
  have he := hxy (t-c.latency.toNat) (by omega)
  simp [dataAt, flagAt, he]

/-- Only the first input port affects this public interface. Extra arrays are
not implicit enable/reset/resync/ready/backpressure inputs. -/
theorem ignored_extra_inputs (c : Config) (hp : Productive c)
    (ins₁ ins₂ : Array (Array (Option TV))) (x : Nat → Nat) (T : Nat)
    (hx : InputPrefix c ins₁ T x)
    (heq : ∀ t ≤ T, sample ins₁ 0 t = sample ins₂ 0 t) :
    (generated c).run ins₁ T = (generated c).run ins₂ T := by
  have hy : InputPrefix c ins₂ T x := by
    intro t ht
    rw [← heq t ht]
    exact hx t ht
  rw [run_contract c hp ins₁ x T hx, run_contract c hp ins₂ x T hy]

/-- Metadata, output width, and exact decoded value hold at every delivery. -/
theorem delivered_numerics (c : Config) (hp : Productive c) (x : Nat → Nat) (s : Nat) :
    (dataAt c x (s+c.latency.toNat)).ty = outputTy c ∧
    (dataAt c x (s+c.latency.toNat)).bits < 2^c.wo.toNat ∧
    decode c.wo.toNat (dataAt c x (s+c.latency.toNat)).bits = fitted c (x s) ∧
    (flagAt c x (s+c.latency.toNat)).ty = flagTy ∧
    (flagAt c x (s+c.latency.toNat)).bits < 2 := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · simpa [dataAt] using word_width c (x s)
  · simpa [dataAt] using word_decodes c hp.2.1 (x s)
  · cases h : stockFlag c (x s) <;> simp [flagAt, flagWord, h]

/-- Equivalent bounded-memory realization of the runner's data delay. Cell k
is the (k+1)-clock-old converted value; only k<L belongs to the pipeline. -/
def registerCell (c : Config) (x : Nat → Nat) (t k : Nat) : Nat :=
  if k+1 ≤ t then word c (x (t-(k+1))) else 0

/-- Every represented register starts at zero. -/
theorem register_initial (c : Config) (x : Nat → Nat) (k : Nat) :
    registerCell c x 0 k = 0 := by simp [registerCell]

/-- Each clock inserts the newly converted input. -/
theorem register_insert (c : Config) (x : Nat → Nat) (t : Nat) :
    registerCell c x (t+1) 0 = word c (x t) := by simp [registerCell]

/-- Each later register shifts its predecessor on every clock. -/
theorem register_shift (c : Config) (x : Nat → Nat) (t k : Nat) :
    registerCell c x (t+1) (k+1) = registerCell c x t k := by
  have hcond : k+1+1 ≤ t+1 ↔ k+1 ≤ t := by omega
  have hsub : t+1-(k+1+1) = t-(k+1) := by omega
  simp [registerCell, hcond, hsub]

/-- Actual output equals the final equivalent register, or direct conversion
at zero latency. This is a Lean stream/state bridge, not HDL evidence. -/
theorem runner_register_state (c : Config) (hp : Productive c)
    (ins : Array (Array (Option TV))) (x : Nat → Nat) (T t : Nat)
    (hx : InputPrefix c ins T x) (ht : t ≤ T) :
    sample ((generated c).run ins T) 0 t =
      some ⟨outputTy c, if c.latency.toNat = 0 then word c (x t)
        else registerCell c x t (c.latency.toNat-1)⟩ := by
  rw [run_data c hp ins x T t hx ht]
  by_cases hz : c.latency.toNat = 0
  · simp [dataAt, hz]
  · have hl : c.latency.toNat-1+1 = c.latency.toNat := by omega
    simp [dataAt, registerCell, hz, hl]

/-- Every productive configuration has arbitrarily long canonical, dense runs
for any chosen word history modulo its declared width. The hypotheses do not
assume an output, child theorem, or specification equality. -/
theorem productive_witness (c : Config) (hp : Productive c) (x : Nat → Nat) (T : Nat) :
    ∃ ins, InputPrefix c ins T (fun t => x t % 2^c.wi.toNat) ∧
      Canonical c (fun t => x t % 2^c.wi.toNat) ∧
      (generated c).run ins T = independentTrace c (fun t => x t % 2^c.wi.toNat) T := by
  let y := fun t => x t % 2^c.wi.toNat
  refine ⟨denseInputs c y T, denseInputs_prefix c y T, ?_, ?_⟩
  · intro t
    exact Nat.mod_lt _ (by positivity)
  · exact run_contract c hp _ y T (denseInputs_prefix c y T)

/-- Nonzero operation exercises both detector polarities and multicycle latency. -/
def detectorWitness : Config :=
  { wi := 3, bi := 0, wo := 2, bo := 0, latency := 3 }

theorem detector_witness_values :
    Productive detectorWitness ∧ word detectorWitness 1 = 1 ∧
    stockFlag detectorWitness 1 = false ∧ word detectorWitness 3 = 3 ∧
    stockFlag detectorWitness 3 = true := by decide

/-- Actual run delivers a nonzero flagged word after exactly three clocks. -/
theorem detector_witness_run :
    sample ((generated detectorWitness).run (denseInputs detectorWitness (fun _ => 3) 3) 3)
      0 3 = some ⟨outputTy detectorWitness, 3⟩ ∧
    sample ((generated detectorWitness).run (denseInputs detectorWitness (fun _ => 3) 3) 3)
      1 3 = some (flagWord true) := by
  have h := progress_delivery detectorWitness detector_witness_values.1
    (denseInputs detectorWitness (fun _ => 3) 3) (fun _ => 3) 3 0
    (denseInputs_prefix _ _ _) (by decide)
  have hl : detectorWitness.latency.toNat = 3 := rfl
  simpa only [hl, Nat.zero_add, detector_witness_values.2.2.2.1,
    detector_witness_values.2.2.2.2] using h


/-- The nonzero example is an actual canonical word at the declared input width. -/
theorem detector_witness_canonical : Canonical detectorWitness (fun _ => 3) := by
  intro t
  change 3 < 2^3
  decide

/-- Consecutive unequal words distinguish wrong latency, event order and flag alignment. -/
def detectorHistory (t : Nat) : Nat := if t = 0 then 3 else 1

theorem detector_timing_and_order_witness :
    let ins := denseInputs detectorWitness detectorHistory 4
    sample ((generated detectorWitness).run ins 4) 0 2 = some ⟨outputTy detectorWitness, 0⟩ ∧
    sample ((generated detectorWitness).run ins 4) 0 3 = some ⟨outputTy detectorWitness, 3⟩ ∧
    sample ((generated detectorWitness).run ins 4) 1 3 = some (flagWord true) ∧
    sample ((generated detectorWitness).run ins 4) 0 4 = some ⟨outputTy detectorWitness, 1⟩ ∧
    sample ((generated detectorWitness).run ins 4) 1 4 = some (flagWord false) := by
  dsimp only
  have hp := detector_witness_values.1
  have hx := denseInputs_prefix detectorWitness detectorHistory 4
  have hl : detectorWitness.latency.toNat = 3 := rfl
  have hstart := startup detectorWitness hp _ detectorHistory 4 2 hx (by decide) (by decide)
  have hfirst := progress_delivery detectorWitness hp _ detectorHistory 4 0 hx (by decide)
  have hnext := progress_delivery detectorWitness hp _ detectorHistory 4 1 hx (by decide)
  refine ⟨hstart.1, ?_, ?_, ?_, ?_⟩
  · simpa [hl, detectorHistory, detector_witness_values.2.2.2.1] using hfirst.1
  · simpa [hl, detectorHistory, detector_witness_values.2.2.2.2] using hfirst.2
  · simpa [hl, detectorHistory, detector_witness_values.2.1] using hnext.1
  · simpa [hl, detectorHistory, detector_witness_values.2.2.1] using hnext.2



theorem delivered_overflow_iff (c : Config) (hp : Productive c) (ins : Inputs) (x : Nat → Nat)
    (T s : Nat) (hx : InputPrefix c ins T x) (hs : s+c.latency.toNat ≤ T)
    (hb : x s < 2^c.wi.toNat) :
    sample ((generated c).run ins T) 1 (s+c.latency.toNat) = some (flagWord true) ↔
    quantized c (x s) < lower c ∨ upper c < quantized c (x s) := by
  rw [(progress_delivery c hp ins x T s hx hs).2, ← stockFlag_iff c hp (x s) hb]
  cases stockFlag c (x s) <;> simp [flagWord]

/-- Signed input words routed to the standalone converter. The delivered
flag is exact on the dense run, including a carry introduced by rounding. -/
theorem dense_delivered_overflow_iff (c : Config) (hp : Productive c) (x : Nat → Nat)
    (s : Nat) (hb : x s < 2^c.wi.toNat) :
    let t := s + c.latency.toNat
    sample ((generated c).run (denseInputs c x t) t) 1 t = some (flagWord true) ↔
      quantized c (x s) < lower c ∨ upper c < quantized c (x s) :=
  delivered_overflow_iff c hp _ x _ s (denseInputs_prefix c x _) (Nat.le_refl _) hb

end Casper.ConvertOfFamily
namespace Casper.ConvertOfFamily.Mask

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq

inductive RealPart where
  | finite (x : Rat) | infinity (negative : Bool) | nan
  deriving DecidableEq

abbrev Number := RealPart × RealPart
def real (x : Rat) : Number := (.finite x,.finite 0)
abbrev Shape := List Nat

/-- Shapes use MATLAB size vectors. Row and column constructors agree at
    length one. Empty dimensions are significant even with no elements. -/
def shape (column : Bool) (n : Nat) : Shape := if column then [n,1] else [1,n]

inductive Value where
  | numeric (cls : Class) (dims : Shape) (complexStorage : Bool) (entries : List Number)
  | text (s : String)
  | chars (dims : Shape) (units : List UInt16)
  | cell (dims : Shape) (items : List Value)

def num (z : Int) := Value.numeric .double [1,1] false [real z]
def missing := Value.numeric .double [1,1] false [(.nan,.finite 0)]
abbrev Args := List (String × Value)

def units (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat-65536)/1024, 56320 + (c.toNat-65536)%1024]

def utf16 (s : String) := s.toList.flatMap units

theorem units_exact (c : Char) :
    units c = if c.toNat < 65536 then [c.toNat]
    else [55296 + (c.toNat-65536)/1024,56320 + (c.toNat-65536)%1024] := rfl

theorem utf16_exact (s : String) : utf16 s = s.toList.flatMap units := rfl

def Value.size : Value → Shape
  | .numeric _ d _ _ | .cell d _ | .chars d _ => d
  | .text s => if s.isEmpty then [0,0] else [1,(utf16 s).length]

theorem numeric_size (k : Class) (d : Shape) (b : Bool) (xs : List Number) :
    Value.size (.numeric k d b xs) = d := rfl

inductive Tag where
  | numeric (cls : Class) | char | cell
  deriving DecidableEq

def tag : Value → Tag
  | .numeric k _ _ _ => .numeric k
  | .text _ | .chars _ _ => .char
  | .cell _ _ => .cell

/-- Preorder encoding with a child count at every cell boundary. The class
    labels are included recursively only for same_values. -/
inductive Token where
  | array (cls : Option Tag) (dims : Shape) (xs : List Number)
  | cell (dims : Shape) (count : Nat)
  deriving DecidableEq

def encode (strict : Bool) (v : Value) : List Token :=
  let k := if strict then some (tag v) else none
  match v with
  | .numeric _ d _ xs => [.array k d xs]
  | .text s => [.array k v.size ((utf16 s).map fun i : Nat => real i)]
  | .chars d xs => [.array k d (xs.map fun u => real u.toNat)]
  | .cell d xs => .cell d xs.length :: xs.flatMap (encode strict)

def noNan : Token → Bool
  | .array _ _ xs => xs.all fun (a,b) => decide (a ≠ .nan ∧ b ≠ .nan)
  | .cell _ _ => true

def isequaln (a b : Value) := decide (encode false a = encode false b)
def isequal (a b : Value) := isequaln a b && (encode false a).all noNan
def sameValues (a b : Value) := decide (encode true a = encode true b)

theorem comparison_exact (a b : Value) :
    (isequal a b = true ↔ encode false a = encode false b ∧ ∀ x ∈ encode false a, noNan x = true) ∧
    (isequaln a b = true ↔ encode false a = encode false b) ∧
    (sameValues a b = true ↔ encode true a = encode true b) := by
  simp [isequal,isequaln,sameValues,List.all_eq_true]

theorem numeric_equality (k l : Class) (d e : Shape) (x y : List Number) (u v : Bool) :
    (isequaln (.numeric k d u x) (.numeric l e v y) = true ↔ d = e ∧ x = y) ∧
    (sameValues (.numeric k d u x) (.numeric l e v y) = true ↔ k = l ∧ d = e ∧ x = y) := by
  simp [isequaln,sameValues,encode,tag]

theorem text_equality (s : String) (k : Class) (d : Shape) (x : List Number) (u : Bool) :
    (isequaln (.text s) (.numeric k d u x) = true ↔
      (if s.isEmpty then [0,0] else [1,(utf16 s).length]) = d ∧
      (utf16 s).map (fun i : Nat => real i) = x) ∧
    sameValues (.text s) (.numeric k d u x) = false := by
  simp [isequaln,sameValues,encode,tag,Value.size]

theorem cell_exact (b : Bool) (d : Shape) (xs : List Value) :
    encode b (.cell d xs) = .cell d xs.length :: xs.flatMap (encode b) := by rw [encode]

theorem cell_isequal (d : Shape) (x y : Value) :
    isequal (.cell d [x]) (.cell d [y]) = isequal x y := by
  simp [isequal,isequaln,encode,noNan]

theorem nan_and_shapes :
    isequal missing missing = false ∧ isequaln missing missing = true ∧
    sameValues missing missing = true ∧ shape true 1 = [1,1] ∧ shape false 1 = [1,1] ∧
    isequaln (.text "") (.numeric .int8 [0,0] false []) = true ∧
    isequaln (.text "") (.numeric .uint64 [0,2] false []) = false ∧
    isequaln (.numeric .logical [2,0] false []) (.numeric .double [0,2] false []) = false ∧
    utf16 "A𝄞" = [65,55348,56606] ∧
    isequaln (.text "A") (.numeric .uint8 [1,1] true [real 65]) = true ∧
    isequal (.numeric .single [1,1] true [real 3]) (num 3) = true := by
  simp only [isequal,isequaln,sameValues,missing,num,encode,tag,Value.size]
  decide +kernel


/-- Decode a MATLAB character row without replacing unpaired surrogates. -/
def decodeUnits : List Nat → Option (List Char)
  | [] => some []
  | n::ns =>
    if n < 55296 ∨ 57344 ≤ n ∧ n < 65536 then
      (decodeUnits ns).map (Char.ofNat n :: ·)
    else match ns with
      | m::ms =>
        if 55296 ≤ n ∧ n < 56320 ∧ 56320 ≤ m ∧ m < 57344 then
          (decodeUnits ms).map (Char.ofNat (65536 + (n-55296)*1024 + (m-56320)) :: ·)
        else none
      | [] => none

def rowText : Value → Option String
  | .text s => some s
  | .chars d xs =>
    if d = (if xs.isEmpty then [0,0] else [1,xs.length]) then
      (decodeUnits (xs.map UInt16.toNat)).map String.ofList
    else none
  | _ => none

theorem rowText_text (s : String) : rowText (.text s) = some s := rfl

def asChars (s : String) := Value.chars (Value.text s).size ((utf16 s).map UInt16.ofNat)

theorem decode_utf16 (cs : List Char) : decodeUnits (cs.flatMap units) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
    rw [List.flatMap_cons,units]
    split
    · simp only [List.cons_append,List.nil_append]
      rw [decodeUnits.eq_def]
      simp only [ite_eq_left (show c.toNat < 55296 ∨ 57344 ≤ c.toNat ∧ c.toNat < 65536 by omega),Char.ofNat_toNat,ih]
      rfl
    · simp only [List.cons_append,List.nil_append]
      rw [decodeUnits,ite_eq_right (by omega)]
      simp only [ite_eq_left (show 55296 ≤ 55296 + (c.toNat - 65536) / 1024 ∧
        55296 + (c.toNat - 65536) / 1024 < 56320 ∧ 56320 ≤ 56320 + (c.toNat - 65536) % 1024 ∧
        56320 + (c.toNat - 65536) % 1024 < 57344 by omega), ih, Option.map_some]
      rw [show 65536 + (55296 + (c.toNat-65536)/1024-55296)*1024 +
        (56320 + (c.toNat-65536)%1024-56320) = c.toNat by omega,Char.ofNat_toNat]

theorem units_preserved (s : String) :
    ((utf16 s).map UInt16.ofNat).map UInt16.toNat = utf16 s := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro n hn
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp hn
  have hc : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
  change (OfNat.ofNat n : UInt16).toNat = n
  rw [UInt16.toNat_ofNat,Nat.mod_eq_of_lt]
  unfold units at h
  split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;> omega

theorem rowText_chars (s : String) : rowText (asChars s) = some s := by
  have h : (utf16 s).isEmpty = s.isEmpty := by
    rw [show s.isEmpty = s.toList.isEmpty by apply Bool.eq_iff_iff.mpr; simp]
    unfold utf16
    cases s.toList with
    | nil => rfl
    | cons c cs => rw [List.flatMap_cons,units]; split <;> rfl
  simp only [asChars,rowText,Value.size,List.isEmpty_map,List.length_map,h,ite_true,units_preserved]
  rw [utf16,decode_utf16,Option.map_some,String.ofList_toList]

theorem unit_numbers (l : List UInt16) : l.map (fun u => real u.toNat) =
      (l.map UInt16.toNat).map (fun n : Nat => real n) := by rw [List.map_map]; rfl

theorem chars_iff (s : String) (d : Shape) (xs : List UInt16) :
    sameValues (.text s) (.chars d xs) = true ↔ Value.chars d xs = asChars s := by
  have hi : ∀ n m : Nat, real n = real m → n = m := by simp [real]
  have hu : ∀ n m : UInt16, n.toNat = m.toNat → n = m :=
    fun _ _ => UInt16.toNat_inj.mp
  simp only [sameValues,decide_eq_true_eq,encode,tag,ite_true,List.cons.injEq,
    Token.array.injEq,true_and,and_true,asChars,Value.chars.injEq]
  rw [unit_numbers,List.map_inj_right hi,
    ← List.map_inj_right hu (l := xs),units_preserved]
  exact and_congr eq_comm eq_comm

theorem equivalent_row (s : String) (d : Shape) (xs : List UInt16)
    (h : sameValues (.text s) (.chars d xs) = true) :
    rowText (.chars d xs) = rowText (.text s) := by
  rw [(chars_iff s d xs).mp h,rowText_chars,rowText_text]

theorem malformed_rows :
    rowText (.chars [2,1] [65,66]) = none ∧ rowText (.chars [1,2] [65]) = none ∧
    rowText (.chars [1,1] [55296]) = none ∧ rowText (.chars [1,1] [56320]) = none ∧
    rowText (.chars [1,2] [55296,65]) = none := by decide +kernel

theorem chars_comparison (s : String) :
    isequal (.text s) (asChars s) = true ∧ isequaln (.text s) (asChars s) = true ∧
    sameValues (.text s) (asChars s) = true := by
  simp only [isequal,isequaln,sameValues,asChars,encode,tag,unit_numbers,units_preserved]
  simp [noNan,real,List.all_eq_true]

def serialize (a : Args) : List Value := a.flatMap fun (k,v) => [.text k,v]
def pack (a : Args) : Value := .cell [1,2*a.length] (serialize a)

/-- Retrieve only odd-position names. Pair each serialized value with the
    recursive lookup within that value, so fallback cannot be supplied separately. -/
def scan (k : String) : List (Value × Value) → Option (Value × Value)
  | (name,_)::v::xs => if rowText name = some k then some v else scan k xs
  | _ => none

def getVar (k : String) : Value → Value
  | .cell _ xs =>
    let entries := xs.map fun v => (v,getVar k v)
    match scan k entries with
    | some v => v.1
    | none => ((scan "defaults" entries).map Prod.snd).getD missing
  | _ => missing

theorem scan_exact (k n : String) (v : Value × Value) (xs : List (Value × Value)) (z : Value) :
    scan k ((.text n,z)::v::xs) = (if n = k then some v else scan k xs) := by
  simp [scan,rowText_text]

theorem scan_chars (k n : String) (v : Value × Value) (xs : List (Value × Value)) (z : Value) :
    scan k ((asChars n,z)::v::xs) = scan k ((.text n,z)::v::xs) := by
  simp [scan,rowText_chars,rowText_text]

theorem recursion_exact (k : String) (d : Shape) (xs : List Value) :
    getVar k (.cell d xs) =
      let entries := xs.map fun v => (v,getVar k v)
      match scan k entries with
      | some v => v.1
      | none => ((scan "defaults" entries).map Prod.snd).getD missing := by rw [getVar]

theorem first_key (k : String) (v : Value) (a : Args) :
    getVar k (pack ((k,v)::a)) = v := by
  simp [pack,serialize,recursion_exact,scan,rowText_text]

theorem recursive_defaults (k : String) (a : Args) (h : k ≠ "defaults") :
    getVar k (pack [("defaults",pack a)]) = getVar k (pack a) := by
  simp [pack,serialize,recursion_exact,scan,rowText_text,Ne.symm h]

theorem recursive_chars (k n : String) (v : Value) (tail : List Value) (h : k ≠ "defaults") :
    getVar k (.cell [1,2] [asChars "defaults",.cell [1,2+tail.length] (asChars n::v::tail)]) =
    getVar k (.cell [1,2] [.text "defaults",.cell [1,2+tail.length] (.text n::v::tail)]) := by
  simp [recursion_exact,scan,rowText_chars,rowText_text,Ne.symm h]

theorem first_chars (k : String) (v : Value) (tail : List Value) (h : k ≠ "defaults") :
    getVar k (.cell [1,2] [asChars "defaults",.cell [1,2+tail.length] (asChars k::v::tail)]) = v := by
  rw [recursive_chars k k v tail h]
  simp [recursion_exact,scan,rowText_text,Ne.symm h]

def defaults : Args :=
  [("drawing_revision",num 2),("drawing_version",num 2),("bit_width_i",num 0),
   ("binary_point_i",num 2),("quantization",.text "Truncate"),("overflow",.text "Wrap"),
   ("bit_width_o",num 8),("binary_point_o",num 7),("latency",num 2)]

def read (a : Args) (k : String) := getVar k (pack (("defaults",pack defaults)::a))
def key (a : Args) : Args := ("defaults",pack defaults)::("draw_version",num 3)::a

structure Raw where
  wi : Value
  bi : Value
  q : Value
  o : Value
  wo : Value
  bo : Value
  latency : Value

def load (a : Args) : Raw :=
  ⟨read a "bit_width_i",read a "binary_point_i",read a "quantization",read a "overflow",
   read a "bit_width_o",read a "binary_point_o",read a "latency"⟩

def callback (r : Raw) : Args :=
  [("bit_width_i",r.wi),("binary_point_i",r.bi),("bit_width_o",r.wo),("binary_point_o",r.bo),
   ("latency",r.latency),("overflow",r.o),("quantization",r.q)]

def saved : Raw := ⟨num 0,num 2,.text "Truncate",.text "Wrap",num 8,num 7,num 2⟩

theorem callback_order (r : Raw) : callback r =
    [("bit_width_i",r.wi),("binary_point_i",r.bi),("bit_width_o",r.wo),("binary_point_o",r.bo),
     ("latency",r.latency),("overflow",r.o),("quantization",r.q)] ∧
    load (callback r) = r := by
  refine ⟨rfl,?_⟩
  simp +decide [load,read,pack,serialize,recursion_exact,scan,callback]

theorem default_parameters : defaults =
    [("drawing_revision",num 2),("drawing_version",num 2),("bit_width_i",num 0),
     ("binary_point_i",num 2),("quantization",.text "Truncate"),("overflow",.text "Wrap"),
     ("bit_width_o",num 8),("binary_point_o",num 7),("latency",num 2)] ∧
    load [] = saved ∧ saved = ⟨num 0,num 2,.text "Truncate",.text "Wrap",num 8,num 7,num 2⟩ ∧
    read [] "unused" = missing := by
  refine ⟨rfl,?_,rfl,?_⟩ <;> simp +decide [load,read,pack,serialize,defaults,saved,recursion_exact,scan]

/-- MaskValues after applying overrides to a copy. Last write wins, in
    contrast with get_var's first-key lookup. Evaluation of edits is external. -/
def setMask (base : String → String) (names : List String) (a : List (String × String))
    (k : String) : String :=
  if k ∈ names then (a.reverse.lookup k).getD (base k) else base k

theorem unknown_override (base : String → String) (names : List String)
    (a : List (String × String)) (k : String) (h : k ∉ names) :
    setMask base names a k = base k := by simp [setMask,h]

theorem omitted_override (base : String → String) (names : List String)
    (a : List (String × String)) (k : String) (h : k ∉ a.map Prod.fst) :
    setMask base names a k = base k := by
  have hl : a.reverse.lookup k = none := by
    simp at h
    simp [List.lookup_eq_none_iff]
    rintro _ v hh rfl
    exact h v hh
  simp [setMask,hl]

theorem explicit_override (base : String → String) (names : List String)
    (a : List (String × String)) (k v : String) (h : k ∈ names) :
    setMask base names (a ++ [(k,v)]) k = v := by simp [setMask,h]


/-- validateattributes(...,{'numeric'},{'scalar','real','finite','integer','nonnegative'}).
    A real-valued complex storage array still fails the real attribute. -/
def integer : Value → Option Int
  | .numeric k [1,1] false [(.finite x,.finite y)] =>
    if k ≠ .logical ∧ y = 0 ∧ x.den = 1 then some x.num else none
  | _ => none

def natural (v : Value) : Option Int := (integer v).filter (0 ≤ ·)

theorem typed_scalar (v : Value) :
    integer v = (match v with
      | .numeric k [1,1] false [(.finite x,.finite y)] =>
          if k ≠ .logical ∧ y = 0 ∧ x.den = 1 then some x.num else none
      | _ => none) ∧ natural v = (integer v).filter (0 ≤ ·) := ⟨rfl,rfl⟩

inductive Format where
  | reject (e : ConfigClass) | empty | draw (wi bi wo bo : Int)
  deriving DecidableEq

def validate (r : Raw) : Format :=
  match natural r.wi with
  | none => .reject .negativeInput
  | some wi =>
    match natural r.wo with
    | none => .reject .negativeOutput
    | some wo =>
      if wi = 0 ∨ wo = 0 then .empty
      else if wi > 4096 ∨ wo > 4096 then .reject .formatWidth
      else match (natural r.bi).filter (· ≤ wi) with
        | none => .reject .inputPoint
        | some bi => match (natural r.bo).filter (· ≤ wo) with
          | none => .reject .outputPoint
          | some bo => .draw wi bi wo bo

theorem validation_order (r : Raw) : validate r =
    match natural r.wi with
    | none => .reject .negativeInput
    | some wi => match natural r.wo with
      | none => .reject .negativeOutput
      | some wo =>
        if wi = 0 ∨ wo = 0 then .empty
        else if wi > 4096 ∨ wo > 4096 then .reject .formatWidth
        else match (natural r.bi).filter (· ≤ wi) with
          | none => .reject .inputPoint
          | some bi => match (natural r.bo).filter (· ≤ wo) with
            | none => .reject .outputPoint
            | some bo => .draw wi bi wo bo := rfl

theorem validation_cases :
    validate saved = .empty ∧
    validate {saved with wo := missing} = .reject .negativeOutput ∧
    validate {saved with wi := .numeric .logical [1,1] false [real 1]} = .reject .negativeInput ∧
    validate {saved with wi := num 4097} = .reject .formatWidth ∧
    validate {saved with wi := num 1} = .reject .inputPoint ∧
    validate {saved with wi := num 2,bo := num 9} = .reject .outputPoint ∧
    validate {saved with wi := num 4096,bo := num 8} = .draw 4096 2 8 8 := by decide +kernel

def parseQ (s : String) : Option Quantization :=
  if normalQ s = "Truncate" then some .truncate
  else if normalQ s = "Round  (unbiased: +/- Inf)" then some .nearestAway
  else if normalQ s = "Round  (unbiased: Even Values)" then some .nearestEven else none

theorem unsupported_quantization (s : String) :
    parseQ s = none ↔ normalQ s ≠ "Truncate" ∧ normalQ s ≠ "Round  (unbiased: +/- Inf)" ∧
      normalQ s ≠ "Round  (unbiased: Even Values)" := by
  unfold parseQ
  split_ifs <;> simp_all

def parseO (s : String) : Option Overflow :=
  if normalO s = "Wrap" then some .wrap
  else if normalO s = "Saturate" then some .saturate
  else if normalO s = "Flag as error" then some .flagError else none

theorem parse_menu (q : Quantization) (o : Overflow) :
    parseQ q.sourceToken = some q ∧ parseO o.sourceToken = some o := by
  unfold parseQ parseO
  rw [(modes_complete q o).2.1,(modes_complete q o).2.2.1]
  cases q <;> cases o <;> decide

def busQ : Nat → Option String
  | 0 => some "Truncate" | 1 => some "Round  (unbiased: +/- Inf)"
  | 2 => some "Round  (unbiased: even values)" | _ => none

def busO : Nat → Option String
  | 0 => some "Wrap" | 1 => some "Saturate" | 2 => some "Error" | _ => none

theorem bus_modes (q : Quantization) (o : Overflow) :
    busQ q.ctorIdx = some q.sourceToken ∧ busO o.ctorIdx = some o.sourceToken ∧
    parseQ q.sourceToken = some q ∧ parseO o.sourceToken = some o := by
  refine ⟨?_,?_,parse_menu q o⟩
  · cases q <;> rfl
  · cases o <;> rfl

/-- dec_fir_async compares ASCII labels after whitespace collapse. -/
def firQ (s : String) : Option Quantization :=
  let parts := (s.toLower.splitToList (fun c => c.isWhitespace || c.toNat = 11 || c.toNat = 12)).filter
    (fun x => !x.isEmpty)
  match String.intercalate " " parts with
  | "truncate" => some .truncate
  | "round (unbiased: +/- inf)" => some .nearestAway
  | "round (unbiased: even values)" => some .nearestEven
  | _ => none

def firOutputs (s : String) (w bp l : Int) : Option (List (String × Op)) :=
  (firQ s).map fun q => [("quantize1",.convert w bp q .wrap l),("quantize2",.convert w bp q .wrap l)]

theorem fir_selector (s : String) (w bp l : Int) (q : Quantization) (h : firQ s = some q) :
    firOutputs s w bp l =
      some [("quantize1",.convert w bp q .wrap l),("quantize2",.convert w bp q .wrap l)] := by
  simp [firOutputs,h]

theorem fir_menu (q : Quantization) : firQ q.sourceToken = some q := by
  cases q <;> decide +kernel

def resolved (r : Raw) (wi bi wo bo : Int) : Option Config := do
  let q ← rowText r.q
  let o ← rowText r.o
  let quantization ← parseQ q
  let overflow ← parseO o
  let latency ← integer r.latency
  return {wi,bi,wo,bo,quantization,overflow,latency}

theorem resolved_equivalent (r : Raw) (q o : Value) (wi bi wo bo : Int)
    (hq : rowText q = rowText r.q) (ho : rowText o = rowText r.o) :
    resolved {r with q := q,o := o} wi bi wo bo = resolved r wi bi wo bo := by
  simp only [resolved,hq,ho]

theorem resolved_chars (r : Raw) (q o : String) (wi bi wo bo : Int) :
    resolved {r with q := asChars q,o := asChars o} wi bi wo bo =
    resolved {r with q := .text q,o := .text o} wi bi wo bo := by
  simp only [resolved,rowText_chars,rowText_text]

theorem unsupported_selector (r : Raw) (q : String) (wi bi wo bo : Int)
    (hq : rowText r.q = some q) (h : parseQ q = none) :
    resolved r wi bi wo bo = none := by
  cases ho : rowText r.o <;> simp [resolved,hq,h,ho]

theorem selector_contract (wi bi wo bo l : Int) (r : Raw) (q : Quantization) (o : Overflow)
    (h : integer r.latency = some l) :
    resolved {r with q := .text q.sourceToken,o := .text o.sourceToken} wi bi wo bo =
      some ⟨wi,bi,wo,bo,l,q,o⟩ ∧
    (ports ⟨wi,bi,wo,bo,l,q,o⟩)[3]?.map Node.op = some (.convert wo bo q o l) ∧
    (carry ⟨wi,bi,wo,bo,l,q,o⟩)[1]?.map Node.op =
      some (.convert (max 2 (wi+(bo-bi)+1)) bo q .wrap l) := by
  refine ⟨?_,rfl,rfl⟩
  simp [resolved,rowText_text,(parse_menu q o).1,(parse_menu q o).2,h]

abbrev Hash := Value → Int

structure Cache where
  version : Value
  state : Option Int
  snapshot : Value
  parameters : Args
  persistent : Bool

def fields (s : Cache) (k : String) := s.parameters.reverse.lookup k

def save (hash : Hash) (lib : Bool) (state args : Args) : Cache :=
  if lib then ⟨missing,none,missing,args,true⟩
  else ⟨num 3,some (hash (pack state)),pack state,args,true⟩

def hit (hash : Hash) (s : Cache) (a : Args) :=
  isequal s.version (num 3) && decide (s.state = some (hash (pack a))) &&
    sameValues s.snapshot (pack a)

def expire (s : Cache) : Cache := {s with state := none}

theorem cache_key (a : Args) :
    key a = ("defaults",pack defaults)::("draw_version",num 3)::a ∧
    pack a = .cell [1,2*a.length] (a.flatMap fun (k,v) => [.text k,v]) := ⟨rfl,rfl⟩

theorem hit_iff (hash : Hash) (s : Cache) (a : Args) :
    hit hash s a = true ↔ isequal s.version (num 3) = true ∧
      s.state = some (hash (pack a)) ∧ encode true s.snapshot = encode true (pack a) := by
  simp [hit,sameValues,and_assoc]

theorem collision_miss (hash : Hash) (s : Cache) (a : Args)
    (h : encode true s.snapshot ≠ encode true (pack a)) : hit hash s a = false := by
  simp [hit,sameValues,h]

theorem invalidate_before_delete (hash : Hash) (s : Cache) (a : Args) :
    hit hash (expire s) a = false ∧ (expire s).parameters = s.parameters ∧
    (expire s).snapshot = s.snapshot ∧ (expire s).version = s.version := by
  simp [hit,expire]

theorem save_exact (hash : Hash) (state a : Args) :
    save hash false state a = ⟨num 3,some (hash (pack state)),pack state,a,true⟩ ∧
    save hash true state a = ⟨missing,none,missing,a,true⟩ ∧
    hit hash (save hash true state a) state = false ∧
    hit hash (save hash false state a) state = true := by
  have h : isequal (num 3) (num 3) = true := by
    simp only [isequal,isequaln,num,encode]
    decide +kernel
  simp [save,hit,h,sameValues]

theorem saved_last (hash : Hash) (lib : Bool) (a state : Args) (k : String) (v : Value) :
    fields (save hash lib state (a ++ [(k,v)])) k = some v := by
  cases lib <;> simp [fields,save]

/-- The ordinary convert_of call always writes. Separate-key callers may
    skip only for persistent, equal structs, a hit and equal field classes. -/
def equalParameters (a b : Args) : Bool :=
  (a.map Prod.fst ++ b.map Prod.fst).all fun k =>
    match a.reverse.lookup k,b.reverse.lookup k with
    | some x,some y => isequaln x y
    | none,none => true
    | _,_ => false

def equalStruct (s t : Cache) :=
  isequaln s.version t.version && decide (s.state = t.state) &&
    isequaln s.snapshot t.snapshot && equalParameters s.parameters t.parameters

def canSkip (hash : Hash) (old : Cache) (state a : Args) (separate lib : Bool) :=
  separate && old.persistent && equalStruct old (save hash lib state a) && hit hash old state &&
    a.all fun p => (fields old p.1).map tag == (a.reverse.lookup p.1).map tag

theorem skip_exact (hash : Hash) (s : Cache) (state a : Args) (b lib : Bool) :
    canSkip hash s state a b lib = true ↔ b = true ∧ s.persistent = true ∧
      equalStruct s (save hash lib state a) = true ∧ hit hash s state = true ∧
      ∀ p ∈ a, (fields s p.1).map tag = (a.reverse.lookup p.1).map tag := by
  simp [canSkip,List.all_eq_true,and_assoc]

theorem parameter_comparison (a b : Args) :
    equalParameters a b = (a.map Prod.fst ++ b.map Prod.fst).all (fun k =>
      match a.reverse.lookup k,b.reverse.lookup k with
      | some x,some y => decide (encode false x = encode false y)
      | none,none => true
      | _,_ => false) := rfl

theorem nested_classes (k l : Class) (d : Shape) (x : List Number) (b u : Bool) :
    let a := Value.cell [1,1] [.cell [1,1] [.numeric k d b x]]
    let t := Value.cell [1,1] [.cell [1,1] [.numeric l d u x]]
    isequaln a t = true ∧ (sameValues a t = true ↔ k = l) := by
  simp [isequaln,sameValues,encode,tag]

theorem text_codes (d : Shape) (xs : List UInt16) (b : Bool) :
    encode b (.chars d xs) = [.array (if b then some .char else none) d
      (xs.map fun x => real x.toNat)] := by rw [encode]; rfl

theorem shape_exact (n : Nat) :
    shape true n = [n,1] ∧ shape false n = [1,n] ∧ (shape true n = shape false n ↔ n = 1) := by
  simp [shape,eq_comm]

theorem no_nan_exact (d : Shape) (xs : List Number) (t : Option Tag) :
    noNan (.array t d xs) = true ↔ ∀ v ∈ xs, v.1 ≠ .nan ∧ v.2 ≠ .nan := by
  simp [noNan,List.all_eq_true]

theorem cache_version (k : Class) (b : Bool) (xs : List Number) (d : Shape) :
    isequal (.numeric k d b xs) (num 3) = true ↔ d = [1,1] ∧ xs = [real 3] := by
  simp only [isequal,Bool.and_eq_true,num,(numeric_equality _ _ _ _ _ _ _ _).1]
  constructor
  · exact fun h => h.1
  · rintro ⟨rfl,rfl⟩
    simp [encode,noNan,real]

def handles (parent : String) (xs : List (String × Nat)) :=
  (((xs.filter fun p => p.1 == parent).map Prod.snd).dedup).mergeSort (· ≤ ·)

theorem handles_exact (parent : String) (xs : List (String × Nat)) :
    (handles parent xs).Pairwise (· ≤ ·) ∧ (handles parent xs).Nodup ∧
    ∀ i, i ∈ handles parent xs ↔ (parent,i) ∈ xs := by
  unfold handles
  refine ⟨List.pairwise_mergeSort' _ _, (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _),?_⟩
  simp

inductive Action | create | conflict | reuse (id : Nat) | replace (id : Nat)
  deriving DecidableEq

def reuse (parent name ref : String) (xs : List (String × Nat)) (source : Nat → String)
    (force : Bool) : String × Action :=
  (parent ++ "/" ++ name.replace "/" "//", match handles parent xs with
    | [] => .create
    | [i] => if (source i |>.replace "\n" " " |>.toLower) = ref.toLower ∨ force then .reuse i
             else .replace i
    | _ => .conflict)

theorem reuse_exact (p n r : String) (xs : List (String × Nat)) (src : Nat → String) (f : Bool) :
    reuse p n r xs src f =
      (p ++ "/" ++ n.replace "/" "//",match handles p xs with
        | [] => .create
        | [i] => if (src i |>.replace "\n" " " |>.toLower) = r.toLower ∨ f then .reuse i else .replace i
        | _ => .conflict) := rfl


structure Env where
  mask : String
  hash : Hash
  library : Bool
  /-- True if an evaluated empty with a nonempty expression failed
      reevaluation or reevaluated to a nonempty value. -/
  badEmpty : String → Bool
  parent : String
  found : String → List (String × Nat)
  source : Nat → String
  force : Bool
  deleteFails : Bool
  redrawFails : Bool

def guardFailed (e : Env) (a : Args) :=
  a.any fun p => p.2.size.contains 0 && e.badEmpty p.1

theorem numeric_guard (e : Env) (name : String) (k : Class) (d : Shape) (b : Bool)
    (xs : List Number) :
    guardFailed e [(name,.numeric k d b xs)] = true ↔ 0 ∈ d ∧ e.badEmpty name = true := by
  simp only [guardFailed,List.any_cons,List.any_nil,numeric_size,Bool.or_false,
    Bool.and_eq_true,List.contains_iff_mem]

def children (e : Env) : List Node → List (Node × String × Action)
  | [] => []
  | n::ns =>
    let r := reuse e.parent n.id.label n.op.recipe.1 (e.found n.id.label) e.source e.force
    (n,r)::children e ns

theorem children_exact (e : Env) (n : Node) (ns : List Node) :
    children e [] = [] ∧ children e (n::ns) =
      (n,reuse e.parent n.id.label n.op.recipe.1 (e.found n.id.label) e.source e.force)::children e ns :=
  ⟨rfl,rfl⟩

theorem inventory (e : Env) (ns : List Node) : (children e ns).map Prod.fst = ns := by
  induction ns with
  | nil => rfl
  | cons x xs h => simp [children,h]

inductive Event where
  | checkMask | readArgs | validateFormat | same | munge | expire | deleteLines | normalize
  | draw | clean | attributes | save
  deriving DecidableEq

inductive Status where
  | wrongMask | invalid (error : ConfigClass) | emptyError | cached | failed
  | forwarded (raw : Raw) | redrawn (graph : Graph) (annotation : String)

structure Result where
  status : Status
  cache : Cache
  events : List Event

def checked : List Event := [.checkMask,.readArgs,.validateFormat]
def began := checked ++ [.same,.munge,.expire,.deleteLines]
def finish (e : Env) (a : Args) (g : Graph) (s : String) (events : List Event) : Result :=
  ⟨.redrawn g s,save e.hash e.library (key a) (key a),events ++ [.clean,.attributes,.save]⟩

def redraw (e : Env) (old : Cache) (a : Args) (f : Format) : Result :=
  if e.deleteFails then ⟨.failed,expire old,began⟩
  else match f with
  | .reject err => ⟨.invalid err,old,checked⟩
  | .empty => if e.redrawFails then ⟨.failed,expire old,began⟩
      else finish e a ⟨[],[]⟩ "" began
  | .draw i b o p =>
    match resolved (load a) i b o p with
    | none => ⟨.forwarded (load a),expire old,began ++ [.normalize]⟩
    | some c =>
      let graph := generated c
      let steps := began ++ [.normalize,.draw]
      if e.redrawFails || (children e graph.nodes).any (fun x => decide (x.2.2 = .conflict)) then
        ⟨.failed,expire old,steps⟩
      else finish e a graph s!"[{i},{b}]->[{o},{p}]" steps

def init (e : Env) (s : Cache) (a : Args) : Result :=
  if e.mask ≠ "convert_of" then ⟨.wrongMask,s,[.checkMask]⟩
  else match validate (load a) with
  | .reject err => ⟨.invalid err,s,checked⟩
  | f => if guardFailed e (key a) then ⟨.emptyError,s,checked ++ [.same]⟩
         else if hit e.hash s (key a) then ⟨.cached,s,checked ++ [.same]⟩
         else redraw e s a f

theorem wrong_mask (e : Env) (s : Cache) (a : Args) (hm : e.mask ≠ "convert_of") :
    init e s a = ⟨.wrongMask,s,[.checkMask]⟩ := by simp [init,hm]

theorem validation_before_cache (e : Env) (s : Cache) (a : Args) (err : ConfigClass)
    (hm : e.mask = "convert_of") (hf : validate (load a) = .reject err) :
    init e s a = ⟨.invalid err,s,[.checkMask,.readArgs,.validateFormat]⟩ := by
  simp [init,hm,hf,checked]

theorem cache_order (e : Env) (s : Cache) (a : Args) (hm : e.mask = "convert_of")
    (hf : ∀ err, validate (load a) ≠ .reject err) :
    init e s a =
      if (key a).any (fun p => p.2.size.contains 0 && e.badEmpty p.1) then
        ⟨.emptyError,s,[.checkMask,.readArgs,.validateFormat,.same]⟩
      else if hit e.hash s (key a) then ⟨.cached,s,[.checkMask,.readArgs,.validateFormat,.same]⟩
      else redraw e s a (validate (load a)) := by
  cases h : validate (load a) with
  | reject err => exact (hf err h).elim
  | _ => simp [init,hm,h,guardFailed,checked]; rfl

theorem empty_redraw (e : Env) (s : Cache) (a : Args) (hm : e.mask = "convert_of")
    (hf : validate (load a) = .empty) (hg : guardFailed e (key a) = false)
    (hh : hit e.hash s (key a) = false) (hd : e.deleteFails = false) (hr : e.redrawFails = false) :
    init e s a = ⟨.redrawn ⟨[],[]⟩ "",save e.hash e.library (key a) (key a),
      [.checkMask,.readArgs,.validateFormat,.same,.munge,.expire,.deleteLines,.clean,.attributes,.save]⟩ := by
  simp [init,hm,hf,hg,hh,redraw,hd,hr,finish,began,checked]

theorem productive_redraw (e : Env) (s : Cache) (a : Args) (c : Config) (hm : e.mask = "convert_of")
    (hf : validate (load a) = .draw c.wi c.bi c.wo c.bo) (hg : guardFailed e (key a) = false)
    (hh : hit e.hash s (key a) = false) (hd : e.deleteFails = false)
    (hv : resolved (load a) c.wi c.bi c.wo c.bo = some c)
    (hr : e.redrawFails = false)
    (hc : (children e (generated c).nodes).any (fun x => decide (x.2.2 = .conflict)) = false) :
    init e s a = ⟨.redrawn (generated c) s!"[{c.wi},{c.bi}]->[{c.wo},{c.bo}]",
      save e.hash e.library (key a) (key a),
      [.checkMask,.readArgs,.validateFormat,.same,.munge,.expire,.deleteLines,
       .normalize,.draw,.clean,.attributes,.save]⟩ := by
  simp [init,hm,hf,hg,hh,redraw,hd,hv,hr,hc,finish,began,checked]

theorem deletion_failure (e : Env) (s : Cache) (a : Args) (f : Format) (hd : e.deleteFails = true) :
    redraw e s a f = ⟨.failed,expire s,
      [.checkMask,.readArgs,.validateFormat,.same,.munge,.expire,.deleteLines]⟩ := by
  simp [redraw,hd,began,checked]


theorem typed_draw (r : Raw) (wi bi wo bo : Int)
    (hi : natural r.wi = some wi) (ho : natural r.wo = some wo)
    (hbi : natural r.bi = some bi) (hbo : natural r.bo = some bo)
    (hw : 0 < wi ∧ 0 < wo ∧ wi ≤ 4096 ∧ wo ≤ 4096 ∧ bi ≤ wi ∧ bo ≤ wo) :
    validate (load (callback r)) = .draw wi bi wo bo := by
  rw [(callback_order r).2]
  simp [validate,hi,ho,hbi,hbo,Option.filter,show wi ≠ 0 by omega,show wo ≠ 0 by omega,
    show ¬wi > 4096 by omega,show ¬wo > 4096 by omega,show bi ≤ wi by omega,show bo ≤ wo by omega]

theorem saved_empty : validate (load []) = .empty ∧ validate (load (callback saved)) = .empty := by
  rw [default_parameters.2.1,(callback_order saved).2]
  exact ⟨validation_cases.1,validation_cases.1⟩

theorem formats_read (a : Args) : load a =
    ⟨read a "bit_width_i",read a "binary_point_i",read a "quantization",read a "overflow",
     read a "bit_width_o",read a "binary_point_o",read a "latency"⟩ ∧
    ∀ k, read a k = getVar k (pack (("defaults",pack defaults)::a)) := ⟨rfl,fun _ => rfl⟩

theorem failed_redraw_expired (e : Env) (s : Cache) (a : Args) (f : Format)
    (h : (redraw e s a f).status = .failed) :
    (redraw e s a f).cache = expire s := by
  by_cases hd : e.deleteFails = true
  · simp [redraw,hd]
  cases f with
  | reject => simp [redraw,hd] at h
  | empty =>
    cases hr : e.redrawFails <;> simp [redraw,hd,hr,finish] at h ⊢
  | draw i b o p =>
    cases hv : resolved (load a) i b o p with
    | none => simp [redraw,hd,hv] at h
    | some c =>
      cases hr : e.redrawFails <;> cases hc : (children e (generated c).nodes).any
        (fun x => decide (x.2.2 = .conflict)) <;> simp [redraw,hd,hv,hr,hc,finish] at h ⊢

end Casper.ConvertOfFamily.Mask

namespace Casper.ConvertOfFamily.Mask

theorem state_fields (s t : Cache) :
    equalStruct s t = (isequaln s.version t.version && decide (s.state = t.state) &&
      isequaln s.snapshot t.snapshot && equalParameters s.parameters t.parameters) := rfl

theorem scan_other (k : String) (x y z v : Value) (tail : List (Value × Value))
    (h : rowText x ≠ some k) : scan k ((x,y)::(z,v)::tail) = scan k tail := by
  simp only [scan,ite_eq_right h]

theorem repeated_key (k n : String) (a b : Value) (rest : Args) (h : n ≠ k) :
    getVar k (pack ((n,.text k)::(k,a)::(k,b)::rest)) = a := by
  simp [pack,serialize,recursion_exact,scan,rowText_text,h]

theorem recursive_collision (hash : Hash) (s : Cache) (a : Args)
    (h : encode true s.snapshot ≠ encode true (pack (key a))) :
    hit hash s (key a) = false := collision_miss hash s (key a) h

theorem row_character (s : String) :
    Value.size (.text s) = (if s.isEmpty then [0,0] else [1,(utf16 s).length]) ∧
    encode true (.text s) =
      [.array (some .char) (Value.size (.text s)) ((utf16 s).map fun x : Nat => real x)] := by
  refine ⟨rfl,?_⟩
  rw [encode]; rfl

theorem version_and_hash (hash : Hash) (s : Cache) (a : Args) :
    hit hash s a = (isequal s.version (num 3) && decide (s.state = some (hash (pack a))) &&
      sameValues s.snapshot (pack a)) := rfl

theorem fir_reject (s : String) (w p l : Int) (h : firQ s = none) :
    firOutputs s w p l = none := by simp [firOutputs,h]

end Casper.ConvertOfFamily.Mask

namespace Casper.ConvertOfFamily.Mask

theorem config_defaults : ({} : Config) = ⟨0,2,8,7,2,.truncate,.wrap⟩ := rfl

theorem integer_value (x : Int) : integer (num x) = some x := by
  simp [integer,num,real]

theorem natural_value (x : Int) (h : 0 ≤ x) : natural (num x) = some x := by
  simp [natural,integer_value,Option.filter,h]

def rawConfig (c : Config) : Raw :=
  ⟨num c.wi,num c.bi,.text c.quantization.sourceToken,.text c.overflow.sourceToken,
   num c.wo,num c.bo,num c.latency⟩

theorem menu_to_request (c : Config) (hp : Productive c) :
    let r := load (callback (rawConfig c))
    validate r = .draw c.wi c.bi c.wo c.bo ∧ resolved r c.wi c.bi c.wo c.bo = some c := by
  rcases hp with ⟨hi,ho,_,hi',ho',hbi,hbi',hbo,hbo'⟩
  constructor
  · apply typed_draw _ _ _ _ _ (natural_value _ hi.le) (natural_value _ ho.le)
      (natural_value _ hbi) (natural_value _ hbo) ⟨hi,ho,hi',ho',hbi',hbo'⟩
  · rw [(callback_order _).2]
    exact (selector_contract c.wi c.bi c.wo c.bo c.latency (rawConfig c)
      c.quantization c.overflow (integer_value c.latency)).1

theorem initialized_graph (c : Config) (hp : Productive c) (e : Env) (s : Cache)
    (hm : e.mask = "convert_of") (hg : guardFailed e (key (callback (rawConfig c))) = false)
    (hh : hit e.hash s (key (callback (rawConfig c))) = false)
    (hd : e.deleteFails = false) (hr : e.redrawFails = false)
    (hc : (children e (generated c).nodes).any (fun x => decide (x.2.2 = .conflict)) = false) :
    (init e s (callback (rawConfig c))).status =
      .redrawn (required c (detector c)) s!"[{c.wi},{c.bi}]->[{c.wo},{c.bo}]" := by
  rw [productive_redraw e s _ c hm (menu_to_request c hp).1 hg hh hd (menu_to_request c hp).2 hr hc]
  simp [generated_productive c hp,structure_exact]

def rawChars (c : Config) : Raw :=
  {rawConfig c with q := asChars c.quantization.sourceToken,o := asChars c.overflow.sourceToken}

theorem chars_to_request (c : Config) (hp : Productive c) :
    let r := load (callback (rawChars c))
    validate r = .draw c.wi c.bi c.wo c.bo ∧ resolved r c.wi c.bi c.wo c.bo = some c := by
  have ht := menu_to_request c hp
  rw [(callback_order _).2] at ht ⊢
  exact ⟨ht.1,(resolved_chars (rawConfig c) _ _ _ _ _ _).trans ht.2⟩

/-- The cache may use an external hash. On misses both representations draw
    the same graph, annotation and events, retaining their own serialized keys. -/
theorem initialized_chars (c : Config) (hp : Productive c) (e : Env) (s : Cache)
    (hm : e.mask = "convert_of") (hg : guardFailed e (key (callback (rawConfig c))) = false)
    (ht : hit e.hash s (key (callback (rawConfig c))) = false)
    (hu : hit e.hash s (key (callback (rawChars c))) = false)
    (hd : e.deleteFails = false) (hr : e.redrawFails = false)
    (hc : (children e (generated c).nodes).any (fun x => decide (x.2.2 = .conflict)) = false) :
    let u := init e s (callback (rawChars c))
    let t := init e s (callback (rawConfig c))
    u.status = t.status ∧ u.events = t.events ∧
    u.status = .redrawn (required c (detector c)) s!"[{c.wi},{c.bi}]->[{c.wo},{c.bo}]" := by
  have hgu : guardFailed e (key (callback (rawChars c))) = false := hg
  dsimp only
  rw [productive_redraw e s _ c hm (chars_to_request c hp).1 hgu hu hd (chars_to_request c hp).2 hr hc,
      productive_redraw e s _ c hm (menu_to_request c hp).1 hg ht hd (menu_to_request c hp).2 hr hc]
  simp [generated_productive c hp,structure_exact]

theorem fir_normalization (s : String) :
    firQ s = (match String.intercalate " " ((s.toLower.splitToList
        (fun c => c.isWhitespace || c.toNat = 11 || c.toNat = 12)).filter (fun x => !x.isEmpty)) with
      | "truncate" => some .truncate
      | "round (unbiased: +/- inf)" => some .nearestAway
      | "round (unbiased: even values)" => some .nearestEven
      | _ => none) := rfl

theorem empty_guard_exact (e : Env) (a : Args) :
    guardFailed e a = true ↔ ∃ p ∈ a, 0 ∈ p.2.size ∧ e.badEmpty p.1 = true := by
  simp [guardFailed,List.any_eq_true]

theorem direct_handles (parent : String) (xs : List (String × Nat)) :
    handles parent xs =
      (((xs.filter fun p => p.1 == parent).map Prod.snd).dedup).mergeSort (· ≤ ·) := rfl

end Casper.ConvertOfFamily.Mask

namespace Casper.ConvertOfFamily.Simulink
open Casper.Simulink Casper.HW

/-- A zero-width configuration clears the drawing, including both output pins. -/
def inputs (c : Config) : Ports :=
  ⟨Fin (if Empty c then 0 else 1), fun _ => inputTy c, decide (¬ Empty c)⟩

def outputs (c : Config) : Ports :=
  ⟨Fin (if Empty c then 0 else 2),
    fun i => if i.val = 0 then outputTy c else ConvertOfFamily.flagTy, decide (¬ Empty c)⟩

def words (c : Config) (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Nat :=
  if h : Empty c then 0 else
    ((x t).data ⟨0, by simp [h]⟩).toNat

def decode (c : Config) (x : Casper.Simulink.Stream (inputs c)) (t : Nat) (y : Bridge.Bank) :
    PortFrame (outputs c) :=
  ⟨fun i => Bridge.unpack ((outputs c).ty i) (sample y i.val t),
    Casper.Simulink.shift c.latency.toNat false (pulses x) t⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c x t ((generated c).run (denseInputs c (words c x) t) t)⟩

theorem spec (c : Config) (hr : ResolvedDomain c) :
    Spec (block c) (fun x t => decode c x t
      (if Empty c then #[] else independentTrace c (words c x) t)) := by
  intro x
  funext t
  exact congrArg (decode c x t) (resolved_contract c hr _ _ t
    (fun _ => denseInputs_prefix c (words c x) t))

theorem sync (c : Config) (hp : Productive c) :
    SyncContract (block c) c.latency.toNat := by
  have h := productive_not_empty c hp
  refine ⟨decide_eq_true h, decide_eq_true h, fun x => ?_⟩
  funext t
  simp [block, decode, pulses, PortFrame.sync, outputs, h]

end Casper.ConvertOfFamily.Simulink
