import CasperLean.Blocks.BusMuxCompleteFields
import CasperLean.Blocks.BusMuxCompletePromotion
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Independent unsigned full-precision selection. Unused selector encodings
are represented explicitly as absent; no modulo-fan-in assumption is made. -/
def muxSelectUnsigned (selector : Option TV) (data : List (Option TV)) : Option TV := do
  let s ← selector
  let vs ← data.mapM id
  let v ← vs[s.bits]?
  if s.ty.bp=0 then
    pure ⟨{w:=(vs.map (·.ty.w)).foldl max 0},v.bits⟩
  else none

theorem mux_mapM_properties (xs : List (Option TV)) (vs : List TV)
    (h : xs.mapM id=some vs) (P : TV → Prop)
    (hp : ∀ x∈xs,∀v,x=some v→P v) :
    vs.length=xs.length ∧ ∀v∈vs,P v := by
  induction xs generalizing vs with
  | nil => simp at h; subst vs; simp
  | cons x xs ih =>
    cases x with
    | none => simp at h
    | some v =>
      cases he : xs.mapM id with
      | none => simp [List.mapM_cons,he] at h
      | some tail =>
        simp [List.mapM_cons,he] at h
        subst vs
        obtain ⟨hl,hp'⟩ := ih tail he (by intro x hx; exact hp x (by simp [hx]))
        refine ⟨by simp [hl],?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact hp (some u) (by simp) u rfl
        · exact hp' u hu

theorem muxSelectUnsigned_actual (n L : ℕ) (hn : 0<n)
    (selector : Option TV) (data : List (Option TV)) (hlen : data.length=n)
    (hc : ∀x∈data,∀v,x=some v→v.ty={w:=v.ty.w})
    (hf : ∀x∈data,∀v,x=some v→v.bits<2^v.ty.w) :
    ((selector::data).mapM id).bind ((Prim.mux n L).evalComb) =
      muxSelectUnsigned selector data := by
  cases selector with
  | none => simp [muxSelectUnsigned]
  | some s =>
    cases he : data.mapM id with
    | none => simp [List.mapM_cons,he,muxSelectUnsigned]
    | some vs =>
      obtain ⟨hl,hcanon⟩ := mux_mapM_properties data vs he _ hc
      have hfit := (mux_mapM_properties data vs he _ hf).2
      have hv : 0<vs.length := by omega
      simp only [List.mapM_cons,he,Option.bind_eq_bind,Option.bind_some,
        Option.map_some,muxSelectUnsigned,id_eq,Option.bind_some,pure]
      by_cases hb : s.ty.bp=0
      · by_cases hs : s.bits<vs.length
        · rw [← hlen, ← hl, mux_evalComb_exact_max vs hv hcanon hfit s hb hs L]
          simp [List.getElem?_eq_getElem hs,hb]
        · have hs' : ¬s.bits<n := by omega
          cases vs with
          | nil => simp at hv
          | cons v vs =>
            have hz : (v::vs)[s.bits]?=none := List.getElem?_eq_none (by omega)
            simp [Prim.evalComb,hs',hz]
      · cases vs with
        | nil => simp at hv
        | cons v vs => simp [Prim.evalComb,hb]

/-- Slice outputs are canonical unsigned words regardless of the raw input's
metadata or width. These are input-side facts, not assumed mux correctness. -/
theorem busMux_field_canonical (ws : List ℕ) (q : ℕ) (x : Option TV) (v : TV)
    (h : busDelaySourceField ws q x=some v) : v.ty={w:=v.ty.w} := by
  cases x with
  | none => simp [busDelaySourceField] at h
  | some a =>
    simp only [busDelaySourceField,Option.bind_eq_bind,Option.bind_some] at h
    split_ifs at h with hw
    · cases h; rfl

/-- Pointwise congruence makes the history equation apply to arbitrary control
and data histories, including startup and missing-current-input behavior. -/
theorem muxRegisteredSample_congr (L t : ℕ) (a b : ℕ→Option TV)
    (h : ∀s≤t,a s=b s) : muxRegisteredSample L a t=muxRegisteredSample L b t := by
  simp only [muxRegisteredSample,h t (by omega)]
  cases b t <;> simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some]
  split_ifs <;> try rfl
  exact h (t-L) (by omega)
end Casper.Blocks
