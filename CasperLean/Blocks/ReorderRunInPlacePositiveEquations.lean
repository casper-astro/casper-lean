/- Local causal equations of the actual positive-latency source candidate. -/
import CasperLean.Blocks.ReorderRunInPlacePositiveTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The inclusive sequence of an actual candidate record field. -/
def reorderInPlacePositiveFieldPrefix (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (f : ReorderInPlaceCycle → Option TV) :
    Array (Option TV) :=
  reorderInPlaceSamplePrefix t (fun s => f (reorderInPlacePositiveAt map ml bl fl bramMap ins T s))

/-- The exact current-map prefix, including both unused physical source inputs
in the six-input block-RAM layout. -/
def reorderInPlacePositiveCurrentInputs (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) : Array (Array (Option TV)) :=
  let e := reorderInPlaceExtra bramMap
  let src (i q s : ℕ) := reorderInPlaceSourceSample map ml bl fl bramMap ins T i q s
  #[reorderInPlaceSamplePrefix t (src (31+e) 1),
    reorderInPlacePositiveFieldPrefix map ml bl fl bramMap ins T t (·.dnew),
    reorderInPlaceSamplePrefix t (src (30+e) 1),
    reorderInPlaceSamplePrefix t (src 27 1)] ++
    (if bramMap then #[reorderInPlaceSamplePrefix t (src 30 1),
      reorderInPlaceSamplePrefix t (src 31 1)] else #[])

/-- The exact three source prefixes supplied to the data RAM child. -/
def reorderInPlacePositiveBufferInputs (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) : Array (Array (Option TV)) :=
  let src (i q s : ℕ) := reorderInPlaceSourceSample map ml bl fl bramMap ins T i q s
  #[reorderInPlacePositiveFieldPrefix map ml bl fl bramMap ins T t (·.addrExpand),
    reorderInPlaceSamplePrefix t (src 15 1),reorderInPlaceSamplePrefix t (src 7 1)]

/-- Positive-latency ROM fill is zero, then its true table lookup consumes the
mux value from `ml` cycles earlier; missing input remains missing. -/
theorem reorderInPlacePositive_rom (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (hml : 0 < ml) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).rom =
      if t < ml then some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩ else
        ((reorderInPlacePositiveAt map ml bl fl bramMap ins T (t-ml)).mux).map
          (fun v => ⟨{w:=Nat.log2 (map.length-1)+1},
            (map.map Int.toNat).getD (v.bits % (map.map Int.toNat).length) 0⟩) := by
  change (if t < ml then some (⟨{w:=Nat.log2 (map.length-1)+1},0⟩ : TV) else
    (reorderInPlaceHistorySample
      (reorderInPlacePositiveHistory map ml bl fl bramMap ins T t) (·.mux) (t-ml)).map
      (fun v => (⟨{w:=Nat.log2 (map.length-1)+1},
        (map.map Int.toNat).getD (v.bits % (map.map Int.toNat).length) 0⟩ : TV))) = _
  by_cases h : t < ml
  · simp [h]
  · simp only [h,↓reduceIte]
    rw [reorderInPlaceHistorySample_at map ml bl fl bramMap ins T t (t-ml) (by omega)]

/-- Initial ROM zero provides the real one-cycle dnew register's initial type. -/
theorem reorderInPlacePositive_dnew_zero (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).dnew =
      some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩ := by
  change (if 0 < ml then some (⟨{w:=Nat.log2 (map.length-1)+1},0⟩ : TV) else
    (reorderInPlaceHistorySample
      (reorderInPlacePositiveHistory map ml bl fl bramMap ins T 0) (·.mux) (0-ml)).map
      (fun v => (⟨{w:=Nat.log2 (map.length-1)+1},
        (map.map Int.toNat).getD (v.bits % (map.map Int.toNat).length) 0⟩ : TV))).map
      (fun v => {v with bits:=0}) = _
  simp [hml]

/-- After its initial cycle, dnew uses the previous actual ROM sample. -/
theorem reorderInPlacePositive_dnew_succ (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T (t+1)).dnew =
      (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).rom := by
  change reorderInPlaceHistorySample
    (reorderInPlacePositiveHistory map ml bl fl bramMap ins T (t+1)) (·.rom) t = _
  exact reorderInPlaceHistorySample_at map ml bl fl bramMap ins T (t+1) t (by omega) (·.rom)

/-- Current-cycle mux inputs determine the initial zero's type and presence. -/
theorem reorderInPlacePositive_mux_zero (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).mux =
      (reorderInPlaceComb (.mux 2 1)
        [reorderInPlaceSourceSample map ml bl fl bramMap ins T 25 1 0,
         reorderInPlaceSourceSample map ml bl fl bramMap ins T (31+reorderInPlaceExtra bramMap) 1 0,
         (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).currentB]).map
           (fun v => {v with bits:=0}) := by
  rfl

/-- Once registered, the residual mux uses the previous select and both data
inputs, preserving the primitive's actual missing/type behavior. -/
theorem reorderInPlacePositive_mux_succ (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T (t+1)).mux =
      reorderInPlaceComb (.mux 2 1)
        [reorderInPlaceSourceSample map ml bl fl bramMap ins T 25 1 t,
         reorderInPlaceSourceSample map ml bl fl bramMap ins T (31+reorderInPlaceExtra bramMap) 1 t,
         (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).currentB] := by
  change reorderInPlaceComb (.mux 2 1)
    [reorderInPlaceSourceSample map ml bl fl bramMap ins T 25 1 t,
     reorderInPlaceSourceSample map ml bl fl bramMap ins T (31+reorderInPlaceExtra bramMap) 1 t,
     reorderInPlaceHistorySample
      (reorderInPlacePositiveHistory map ml bl fl bramMap ins T (t+1)) (·.currentB) t] = _
  rw [reorderInPlaceHistorySample_at map ml bl fl bramMap ins T (t+1) t (by omega)]

/-- The generated dual-port child supplies each current-map sample from the
actual source input prefixes, before any write at the corresponding read. -/
theorem reorderInPlacePositive_current (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (q : Bool) :
    (if q then (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).currentB
      else (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).currentA) =
      reorderInPlaceChildSample
        (busDpramSem (reorderCm0 (2^(Nat.log2 (map.length-1)+1)))
          {w:=Nat.log2 (map.length-1)+1} ml (1+ml+1)
          (reorderInPlacePositiveCurrentInputs map ml bl fl bramMap ins T t) t)
        (if q then 1 else 0) t := by
  dsimp only [reorderInPlacePositiveCurrentInputs,reorderInPlacePositiveFieldPrefix]
  rw [← reorderInPlacePositiveHistory_prefix map ml bl fl bramMap ins T t (·.dnew)]
  cases q <;> rfl


/-- The one-copy replication child is the original nested semantic runner,
sampled on the complete actual mux prefix. -/
theorem reorderInPlacePositive_addrRep (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).addrRep =
      reorderInPlaceChildSample
        (Netlist.sem 64 (busReplicate ⟨1,0,false,false⟩)
          #[reorderInPlacePositiveFieldPrefix map ml bl fl bramMap ins T t (·.mux)] t) 0 t := by
  dsimp only [reorderInPlacePositiveFieldPrefix]
  rw [← reorderInPlacePositiveHistory_prefix map ml bl fl bramMap ins T t (·.mux)]
  rfl

/-- The address splitter is the original generated child on the replication
prefix; it retains absent samples and the source's width handling. -/
theorem reorderInPlacePositive_addrExpand (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).addrExpand =
      reorderInPlaceChildSample
        (Netlist.sem 64 (busExpand ⟨true,1,[Nat.log2 (map.length-1)+1],[0],[0]⟩)
          #[reorderInPlacePositiveFieldPrefix map ml bl fl bramMap ins T t (·.addrRep)] t) 0 t := by
  dsimp only [reorderInPlacePositiveFieldPrefix]
  rw [← reorderInPlacePositiveHistory_prefix map ml bl fl bramMap ins T t (·.addrRep)]
  rfl

/-- The data RAM is the source's type-dependent initialized child on the
actual address, data, and write-enable prefixes. -/
theorem reorderInPlacePositive_buf (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).buf =
      reorderInPlaceChildSample
        (spramInitSem (2^(Nat.log2 (map.length-1)+1)) (bl+fl)
          (spramDefaultInit (2^(Nat.log2 (map.length-1)+1)))
          (reorderInPlacePositiveBufferInputs map ml bl fl bramMap ins T t) t) 0 t := by
  dsimp only [reorderInPlacePositiveBufferInputs,reorderInPlacePositiveFieldPrefix]
  rw [← reorderInPlacePositiveHistory_prefix map ml bl fl bramMap ins T t (·.addrExpand)]
  rfl

private theorem ripCurrent_startup (init : List ℕ) (ty : Ty) (ml fan : ℕ)
    (ins : Array (Array (Option TV))) (q : ℕ) (hq : q<2) (hml : 0 < ml) :
    reorderInPlaceChildSample (busDpramSem init ty ml fan ins 0) q 0 = some ⟨ty,0⟩ := by
  change ((busDpramSem init ty ml fan ins 0)[q]?.bind (·[0]?)).getD none = _
  rw [busDpramSem_sample init ty ml fan ins 0 q 0 hq (by omega)]
  simp [reorderDpramOutput,hml]

/-- With positive map latency, both actual current-map output registers begin
at the source address type's zero, independently of all input samples. -/
theorem reorderInPlacePositive_current_zero (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).currentA =
      some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩ ∧
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).currentB =
      some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩ := by
  have hA := reorderInPlacePositive_current map ml bl fl bramMap ins T 0 false
  have hB := reorderInPlacePositive_current map ml bl fl bramMap ins T 0 true
  simp only [Bool.false_eq_true,↓reduceIte] at hA hB
  constructor
  · rw [hA]
    exact ripCurrent_startup _ _ _ _ _ 0 (by omega) hml
  · rw [hB]
    exact ripCurrent_startup _ _ _ _ _ 1 (by omega) hml

/-- Positive map latency fixes the real initial ROM and registered-mux inputs. -/
theorem reorderInPlacePositive_rom_zero (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).rom =
      some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩ := by
  simpa [hml] using reorderInPlacePositive_rom map ml bl fl bramMap ins T 0 hml

theorem reorderInPlacePositive_mux_zero_positive (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hml : 0 < ml) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T 0).mux =
      (reorderInPlaceComb (.mux 2 1)
        [reorderInPlaceSourceSample map ml bl fl bramMap ins T 25 1 0,
         reorderInPlaceSourceSample map ml bl fl bramMap ins T (31+reorderInPlaceExtra bramMap) 1 0,
         some ⟨{w:=Nat.log2 (map.length-1)+1},0⟩]).map
           (fun v => {v with bits:=0}) := by
  rw [reorderInPlacePositive_mux_zero,
    (reorderInPlacePositive_current_zero map ml bl fl bramMap ins T hml).2]

/-- Both the data output and Terminator placeholder retain their source ports. -/
theorem reorderInPlacePositive_dout (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) :
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).dout =
      (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).buf ∧
    (reorderInPlacePositiveAt map ml bl fl bramMap ins T t).term = none := by
  exact ⟨rfl,rfl⟩

end Casper.Blocks
