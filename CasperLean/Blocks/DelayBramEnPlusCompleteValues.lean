/- Normal-operation values, metadata and actual-run event delivery. -/
import CasperLean.Blocks.DelayBramEnPlusCompleteRun
import CasperLean.Blocks.DelayBramEnPlusCompleteHistory

namespace Casper.Blocks.DelayBramEnPlusComplete
open Casper.HW Casper.HW.Netlist

/-- Only input-side assumptions: fixed data format and present Boolean control
on the inspected prefix. Payloads and all enable/stall histories are arbitrary. -/
structure TotalInputs (ins : Inputs) (T : ℕ) (ty : Ty)
    (x : ℕ → ℕ) (en : ℕ → Bool) : Prop where
  data : ∀ s ≤ T, sample ins 0 s = some ⟨ty,x s⟩
  control : ∀ s ≤ T, sample ins 1 s = some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩

theorem enabled_total (ins : Inputs) (T : ℕ) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (h : TotalInputs ins T ty x en) (s : ℕ) (hs : s ≤ T) : enabled ins s = en s := by
  simp only [enabled,h.control s hs]
  cases en s <;> rfl

theorem count_total (ins : Inputs) (T : ℕ) (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool)
    (h : TotalInputs ins T ty x en) (s : ℕ) (hs : s ≤ T+1) :
    enabledCount (enabled ins) s = enabledCount en s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [enabledCount,enabled_total ins T ty x en h s (by omega),ih (by omega)]

/-- The physical memory evolves as the proved enabled circular memory; its
output pipeline remains ungated. No RAM correctness assumption is supplied. -/
theorem total_memory (D : ℕ) (hD : 0 < D) (ins : Inputs) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en)
    (t : ℕ) (ht : t ≤ T+1) :
    (spramState (2^delayBramBitwidth D) false (ramInputs D ins T) t).1 =
      spramEnabledMemory (2^delayBramBitwidth D) D x en t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hs : t ≤ T := by omega
    cases he : en t <;>
      simp [spramState,spramAdvance,ram_address D hD ins T t hs,
        ram_data D ins T t hs,ram_write D ins T t hs,h.data t hs,h.control t hs,he,
        ih (by omega),spramEnabledMemory,address,
        Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt (enabledCount en t) hD)
          (delayBramBitwidth_fits D)),
        count_total ins T ty x en h t (by omega)]

theorem total_cell (D : ℕ) (hD : 0 < D) (ins : Inputs) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en)
    (t : ℕ) (ht : t ≤ T) :
    cellValue D ins t (address D ins t) = enabledPipeline D x en t := by
  have hadr : address D ins t < 2^delayBramBitwidth D :=
    lt_of_lt_of_le (address_lt D hD ins t) (delayBramBitwidth_fits D)
  rw [← memory_contract D hD ins T t (address D ins t) (by omega) hadr,
    total_memory D hD ins T ty x en h t (by omega)]
  simpa [address,count_total ins T ty x en h t (by omega),Array.getElem!_eq_getD] using
    spramEnabledMemory_read (2^delayBramBitwidth D) D hD (delayBramBitwidth_fits D) x en t

/-- Exact original data output against the independent event-history contract. -/
theorem data_total (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en) (ht : t ≤ T) :
    sample ((delayBramEnPlusDrawing D L).run ins T) 0 t = some ⟨ty,dataSpec D L x en t⟩ := by
  rw [data_sample D L hD ins T t ht,dataSpec_pipeline]
  have hb : bootTy ins = ty := by simp [bootTy,h.data 0 (by omega)]
  by_cases hL : t<L
  · simp [optionalDataSpec,hL,hb]
  · simp [optionalDataSpec,hL,hb,h.data (t-L) (by omega),h.control (t-L) (by omega),
      total_cell D hD ins T ty x en h (t-L) (by omega)]

/-- Exact original valid output, independently aligned to the input enable. -/
theorem valid_total (D L : ℕ) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en) (ht : t ≤ T) :
    sample ((delayBramEnPlusDrawing D L).run ins T) 1 t =
      some ⟨{w:=1,bool:=true},if validSpec L en t then 1 else 0⟩ := by
  rw [valid_sample D L ins T t ht]
  by_cases hL : t<L
  · simp [optionalValidSpec,h.control t ht,show ¬ L≤t by omega,validSpec,hL]
  · simp [optionalValidSpec,h.control t ht,show L≤t by omega,
      h.control (t-L) (by omega),validSpec,hL]

theorem total_contract (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en) (ht : t ≤ T) :
    sample ((delayBramEnPlusDrawing D L).run ins T) 0 t = some ⟨ty,dataSpec D L x en t⟩ ∧
    sample ((delayBramEnPlusDrawing D L).run ins T) 1 t =
      some ⟨{w:=1,bool:=true},if validSpec L en t then 1 else 0⟩ :=
  ⟨data_total D L hD ins T t ty x en h ht,valid_total D L ins T t ty x en h ht⟩

/-- Fixed-point interpretation of the represented word; storage has no arithmetic. -/
def decode (v : TV) : ℚ := (v.val : ℚ) / (2 : ℚ)^v.ty.bp

/-- Actual delivered word, all metadata, integer interpretation, and rational
fixed-point value are preserved under the input-side stable-format assumption. -/
theorem decoded_delivery (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T t n : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins T ty x en) (ht : t ≤ T)
    (ho : deliveryOrigin D L en t = some n) :
    sample ((delayBramEnPlusDrawing D L).run ins T) 0 t = some ⟨ty,x n⟩ ∧
    sample ((delayBramEnPlusDrawing D L).run ins T) 1 t = some ⟨{w:=1,bool:=true},1⟩ ∧
    (sample ((delayBramEnPlusDrawing D L).run ins T) 0 t).map
      (fun v => (v.ty,v.bits,v.val,decode v)) =
      some (ty,x n,(⟨ty,x n⟩ : TV).val,decode ⟨ty,x n⟩) := by
  have hv := delivery_value D L hD x en t n ho
  have he := delivery_valid D L hD en t n ho
  simp [data_total D L hD ins T t ty x en h ht,valid_total D L ins T t ty x en h ht,hv,he]

/-- The canonical finite observation of infinite total input streams. -/
def totalStream (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (T : ℕ) : Inputs :=
  #[(List.range (T+1)).toArray.map (fun s => some (⟨ty,x s⟩ : TV)),
    (List.range (T+1)).toArray.map (fun s =>
      some (⟨{w:=1,bool:=true},if en s then 1 else 0⟩ : TV))]

theorem totalStream_legal (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (T : ℕ) :
    TotalInputs (totalStream ty x en T) T ty x en := by
  constructor <;> intro s hs <;>
    simp [totalStream,sample,Array.getD_eq_getD_getElem?,show s<T+1 by omega]

/-- Every positive D, every L and every type admits sustained useful operation. -/
theorem productive (D L : ℕ) (hD : 0 < D) (ty : Ty) (x : ℕ → ℕ) (n : ℕ) :
    sample ((delayBramEnPlusDrawing D L).run
      (totalStream ty x (fun _ => true) (n+D+L)) (n+D+L)) 0 (n+D+L) = some ⟨ty,x n⟩ ∧
    sample ((delayBramEnPlusDrawing D L).run
      (totalStream ty x (fun _ => true) (n+D+L)) (n+D+L)) 1 (n+D+L) =
      some ⟨{w:=1,bool:=true},1⟩ := by
  have ho := (always_delivery D L hD x n).1
  have h := decoded_delivery D L hD _ (n+D+L) (n+D+L) n ty x (fun _ => true)
    (totalStream_legal ty x (fun _ => true) _) (by omega) ho
  exact ⟨h.1,h.2.1⟩

/-- Arbitrary finite prefixes observe the same infinite histories, indefinitely. -/
theorem total_stream_prefix (D L : ℕ) (hD : 0 < D) (ty : Ty) (x : ℕ → ℕ)
    (en : ℕ → Bool) (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    (sample ((delayBramEnPlusDrawing D L).run (totalStream ty x en T) T) 0 t,
     sample ((delayBramEnPlusDrawing D L).run (totalStream ty x en T) T) 1 t) =
    (sample ((delayBramEnPlusDrawing D L).run (totalStream ty x en U) U) 0 t,
     sample ((delayBramEnPlusDrawing D L).run (totalStream ty x en U) U) 1 t) := by
  rw [data_total D L hD _ T t ty x en (totalStream_legal ty x en T) ht,
    data_total D L hD _ U t ty x en (totalStream_legal ty x en U) hu,
    valid_total D L _ T t ty x en (totalStream_legal ty x en T) ht,
    valid_total D L _ U t ty x en (totalStream_legal ty x en U) hu]

/-- Finite input-side service implies delivery through the actual original
runner before the stated clock bound. No output condition is assumed. -/
theorem run_bounded_progress (D L : ℕ) (hD : 0 < D) (ins : Inputs) (T n : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (en : ℕ → Bool) (h : TotalInputs ins (T+L) ty x en)
    (hen : en n = true) (hs : enabledCount en n + D < enabledCount en T) :
    ∃ t, n < t ∧ t < T+L ∧ deliveryOrigin D L en t = some n ∧
      sample ((delayBramEnPlusDrawing D L).run ins (T+L)) 0 t = some ⟨ty,x n⟩ ∧
      sample ((delayBramEnPlusDrawing D L).run ins (T+L)) 1 t =
        some ⟨{w:=1,bool:=true},1⟩ := by
  obtain ⟨t,hnt,ht,ho,_,_⟩ := delivery_bounded_progress D L hD x en n T hen hs
  have hd := decoded_delivery D L hD ins (T+L) t n ty x en h (by omega) ho
  exact ⟨t,hnt,ht,ho,hd.1,hd.2.1⟩

/-- Unbounded input service yields unique delivery for each admitted event in
a finite observation of the actual runner. Prefix consistency extends that
same event to every longer observation without assuming an infinite array. -/
theorem run_fair_progress (D L : ℕ) (hD : 0 < D) (ty : Ty) (x : ℕ → ℕ)
    (en : ℕ → Bool) (fair : ∀ k, ∃ T, k < enabledCount en T)
    (n : ℕ) (hen : en n = true) :
    ∃ t, n < t ∧ deliveryOrigin D L en t = some n ∧
      sample ((delayBramEnPlusDrawing D L).run (totalStream ty x en t) t) 0 t = some ⟨ty,x n⟩ ∧
      sample ((delayBramEnPlusDrawing D L).run (totalStream ty x en t) t) 1 t =
        some ⟨{w:=1,bool:=true},1⟩ ∧
      ∀ u, deliveryOrigin D L en u = some n → u=t := by
  obtain ⟨t,hnt,ho,_,_,hu⟩ := delivery_fair_progress D L hD x en fair n hen
  have hd := decoded_delivery D L hD _ t t n ty x en
    (totalStream_legal ty x en t) (by omega) ho
  exact ⟨t,hnt,ho,hd.1,hd.2.1,hu⟩

end Casper.Blocks.DelayBramEnPlusComplete
