import CasperLean.Blocks.BusMuxCompleteCoverage
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem muxMax_seed (ws : List ℕ) (z : ℕ) : z ≤ ws.foldl max z := by
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih => exact (le_max_left z w).trans (ih _)
private theorem muxMax_mem (ws : List ℕ) (z w : ℕ) (hw : w∈ws) : w ≤ ws.foldl max z := by
  induction ws generalizing z with
  | nil => simp at hw
  | cons a ws ih =>
    rcases List.mem_cons.mp hw with rfl|hw
    · exact (le_max_right z w).trans (muxMax_seed ws _)
    · exact ih (max z a) hw

theorem muxSelectUnsigned_fits (s : Option TV) (data : List (Option TV))
    (hf : ∀x∈data,busOptionalFits x) : busOptionalFits (muxSelectUnsigned s data) := by
  cases s with
  | none => trivial
  | some s =>
    cases he : data.mapM id with
    | none => simp [muxSelectUnsigned,he,busOptionalFits]
    | some vs =>
      have hfits : ∀v∈vs,v.bits<2^v.ty.w :=
        (mux_mapM_properties data vs he _ (by
          intro x hx v hv
          have h := hf x hx
          rw [hv] at h
          exact h)).2
      unfold muxSelectUnsigned
      simp only [Option.bind_eq_bind,Option.bind_some,he]
      cases hv : vs[s.bits]? with
      | none => trivial
      | some v =>
        have hmem : v∈vs := List.mem_of_getElem? hv
        have hmax : v.ty.w ≤ (vs.map (·.ty.w)).foldl max 0 :=
          muxMax_mem _ _ _ (List.mem_map.mpr ⟨v,hmem,rfl⟩)
        have hbound : v.bits<2^((vs.map (·.ty.w)).foldl max 0) :=
          (hfits v hmem).trans_le (Nat.pow_le_pow_right (by decide) hmax)
        by_cases hb : s.ty.bp=0 <;> simp [hb,busOptionalFits,hbound]

theorem muxRegisteredSample_fits (L t : ℕ) (comb : ℕ→Option TV)
    (hf : ∀u ≤ t,busOptionalFits (comb u)) : busOptionalFits (muxRegisteredSample L comb t) := by
  unfold muxRegisteredSample
  cases hn : comb t with
  | none => trivial
  | some now =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    split_ifs with hL ht
    · simpa [hn] using hf t (by omega)
    · exact hf (t-L) (by omega)
    · exact Nat.pow_pos (by decide)

theorem busMux_single_output_fits (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    busOptionalFits (((Netlist.sem fuel (busMux (busMuxParams 1 ws L m)) ins T)[0]?.bind (·[t]?)).getD none) := by
  rw [busMux_single_optional_allwidth ws L m hN hw fuel T t ins ht]
  apply busPackOptional_fits
  intro x hx
  have hx' : x=busMuxSingleLaneSpec ws L ins t := by simpa [busMuxSingleOutputSpec] using hx
  subst x
  apply muxRegisteredSample_fits
  intro u hu
  apply muxSelectUnsigned_fits
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact busDelaySourceField_fits _ _ _

theorem busMux_multi_output_fits (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0<ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t ≤ T) :
    busOptionalFits (((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none) := by
  rw [busMux_multi_optional_allwidth n ws L m hn hN hw fuel T t ins ht]
  apply busPackOptional_fits
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  apply muxRegisteredSample_fits
  intro u hu
  apply muxSelectUnsigned_fits
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  exact busDelaySourceField_fits _ _ _
end Casper.Blocks
