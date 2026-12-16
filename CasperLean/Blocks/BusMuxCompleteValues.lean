import CasperLean.Blocks.BusMuxCompleteHistory
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Arithmetic field extraction from the actual raw bus MSB. -/
def busMuxSourceValue (ws : List ℕ) (q : ℕ) (v : TV) : TV :=
  ⟨{w:=ws.getD q 0},v.bits/2^(v.ty.w-(ws.take q).sum-ws.getD q 0)%2^(ws.getD q 0)⟩

def busMuxSourceValues (ws : List ℕ) (v : TV) : List TV :=
  (List.range ws.length).map fun q => busMuxSourceValue ws q v

theorem busMux_source_present (ws : List ℕ) (q : ℕ) (v : TV)
    (hq : q<ws.length) (hw : ws.sum ≤ v.ty.w) :
    busDelaySourceField ws q (some v)=some (busMuxSourceValue ws q v) := by
  have hs := List.sum_take_succ ws q hq
  have hle : (ws.take (q+1)).sum ≤ ws.sum := by
    have hh := List.sum_take_add_sum_drop ws (q+1)
    omega
  have hfield : (ws.take q).sum+ws.getD q 0 ≤ v.ty.w := by
    have hh : ws.getD q 0=ws[q] := by simp [List.getD,List.getElem?_eq_getElem hq]
    rw [hh]
    omega
  simp only [List.getD] at hfield
  simp [busDelaySourceField,hfield,busMuxSourceValue]

theorem busMux_source_sequence (ws : List ℕ) (v : TV) (hw : ws.sum ≤ v.ty.w) :
    ((List.range ws.length).map fun q => busDelaySourceField ws q (some v)) =
      (busMuxSourceValues ws v).map some := by
  simp only [busMuxSourceValues,List.map_map]
  apply List.map_congr_left
  intro q hq
  exact busMux_source_present ws q v (List.mem_range.mp hq) hw

/-- All widths at least the configured sum, arbitrary input tags and bits.
Only the actual extracted selector index must be in range; surplus low bits
are accepted and ignored exactly as in the source slicer. -/
theorem busMux_single_comb_present (ws : List ℕ) (hN : 2 ≤ ws.length)
    (ins : Array BdeStream) (t : ℕ) (s v : TV)
    (hs : busMuxRaw ins 0 t=some s) (hv : busMuxRaw ins 1 t=some v)
    (hsw : clog2 ws.length ≤ s.ty.w) (hvw : ws.sum ≤ v.ty.w)
    (hi : (busMuxSourceValue [clog2 ws.length] 0 s).bits<ws.length) :
    busMuxSingleCombSpec ws ins t=some
      ⟨{w:=((busMuxSourceValues ws v).map (·.ty.w)).foldl max 0},
        ((busMuxSourceValues ws v)[(busMuxSourceValue [clog2 ws.length] 0 s).bits]'(by simpa [busMuxSourceValues] using hi)).bits⟩ := by
  unfold busMuxSingleCombSpec
  rw [hs,hv,busMux_source_present [clog2 ws.length] 0 s (by simp) (by simpa using hsw),
    busMux_source_sequence ws v hvw]
  exact muxSelectUnsigned_values _ _ rfl (by simpa [busMuxSourceValues] using hi)

/-- Every clock of an admissible finite history produces a value, including
startup. This is progress on arbitrary raw input histories, not an output
condition or a chosen fixed input word. -/
theorem busMux_single_productive_history (ws : List ℕ) (L : ℕ) (m : Bool)
    (hN : 2 ≤ ws.length) (hw : ∀w∈ws,0<w) (fuel T t : ℕ) (ht : t ≤ T)
    (ins : Array BdeStream) (s v : ℕ→TV)
    (hs : ∀u ≤ T,busMuxRaw ins 0 u=some (s u))
    (hv : ∀u ≤ T,busMuxRaw ins 1 u=some (v u))
    (hsw : ∀u ≤ T,clog2 ws.length ≤ (s u).ty.w)
    (hvw : ∀u ≤ T,ws.sum ≤ (v u).ty.w)
    (hi : ∀u ≤ T,(busMuxSourceValue [clog2 ws.length] 0 (s u)).bits<ws.length) :
    ∃out,((Netlist.sem fuel (busMux (busMuxParams 1 ws L m)) ins T)[0]?.bind (·[t]?)).getD none=some out := by
  have hc : ∀u ≤ T,∃a,busMuxSingleCombSpec ws ins u=some a := by
    intro u hu
    exact ⟨_,busMux_single_comb_present ws hN ins u (s u) (v u) (hs u hu) (hv u hu) (hsw u hu) (hvw u hu) (hi u hu)⟩
  obtain ⟨now,hn⟩ := hc t ht
  rw [busMux_single_optional_allwidth ws L m hN hw fuel T t ins ht]
  unfold busMuxSingleOutputSpec busMuxSingleLaneSpec
  have hp : ∃a,muxRegisteredSample L (busMuxSingleCombSpec ws ins) t=some a := by
    by_cases hL : L=0
    · exact ⟨now,by simp [muxRegisteredSample,hL,hn]⟩
    · by_cases hlt : t<L
      · exact ⟨_,muxRegisteredSample_startup L t _ hlt now hn⟩
      · obtain ⟨old,ho⟩ := hc (t-L) (by omega)
        exact ⟨old,by simp [muxRegisteredSample,hL,hn,ho,show L ≤ t by omega]⟩
  obtain ⟨a,ha⟩ := hp
  rw [ha]
  simp [busPackOptional]

theorem busMux_multi_comb_present (n : ℕ) (ws : List ℕ) (q : ℕ) (hq : q<ws.length)
    (ins : Array BdeStream) (t : ℕ) (s : TV) (xs : ℕ→TV)
    (hs : busMuxRaw ins 0 t=some s)
    (hx : ∀k<n,busMuxRaw ins (k+1) t=some (xs k))
    (hsw : (List.replicate ws.length (clog2 n)).sum ≤ s.ty.w)
    (hxw : ∀k<n,ws.sum ≤ (xs k).ty.w)
    (hi : (busMuxSourceValue (List.replicate ws.length (clog2 n)) q s).bits<n) :
    ∃v,busMuxMultiCombSpec n ws ins q t=some v := by
  unfold busMuxMultiCombSpec
  rw [hs,busMux_source_present _ q s (by simpa using hq) hsw]
  have hm : (List.range n).map (fun k => busDelaySourceField ws q (busMuxRaw ins (k+1) t)) =
      ((List.range n).map fun k => busMuxSourceValue ws q (xs k)).map some := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro k hk
    rw [hx k (List.mem_range.mp hk),busMux_source_present ws q (xs k) hq (hxw k (List.mem_range.mp hk))]
    rfl
  rw [hm,muxSelectUnsigned_values _ _ rfl (by simpa using hi)]
  exact ⟨_,rfl⟩

theorem muxRegisteredSample_productive (L t : ℕ) (comb : ℕ→Option TV)
    (h : ∀u ≤ t,∃a,comb u=some a) : ∃a,muxRegisteredSample L comb t=some a := by
  obtain ⟨now,hn⟩ := h t (by omega)
  by_cases hL : L=0
  · exact ⟨now,by simp [muxRegisteredSample,hL,hn]⟩
  · by_cases hlt : t<L
    · exact ⟨_,muxRegisteredSample_startup L t _ hlt now hn⟩
    · obtain ⟨old,ho⟩ := h (t-L) (by omega)
      exact ⟨old,by simp [muxRegisteredSample,hL,hn,ho,show L ≤ t by omega]⟩

/-- All lanes progress on all sufficiently wide raw data/control histories,
including non-power-of-two fan-ins with valid extracted selector codes. -/
theorem busMux_multi_productive_history (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2 ≤ n) (hN : 0<ws.length) (hw : ∀w∈ws,0<w)
    (fuel T t : ℕ) (ht : t ≤ T) (ins : Array BdeStream) (s : ℕ→TV) (xs : ℕ→ℕ→TV)
    (hs : ∀u ≤ T,busMuxRaw ins 0 u=some (s u))
    (hx : ∀k<n,∀u ≤ T,busMuxRaw ins (k+1) u=some (xs k u))
    (hsw : ∀u ≤ T,(List.replicate ws.length (clog2 n)).sum ≤ (s u).ty.w)
    (hxw : ∀k<n,∀u ≤ T,ws.sum ≤ (xs k u).ty.w)
    (hi : ∀q<ws.length,∀u ≤ T,(busMuxSourceValue (List.replicate ws.length (clog2 n)) q (s u)).bits<n) :
    ∃out,((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none=some out := by
  rw [busMux_multi_optional_allwidth n ws L m hn hN hw fuel T t ins ht]
  unfold busMuxMultiOutputSpec
  have hp : ∀q∈List.range ws.length,∃v,busMuxMultiLaneSpec n ws L ins q t=some v := by
    intro q hq
    apply muxRegisteredSample_productive
    intro u hu
    exact busMux_multi_comb_present n ws q (List.mem_range.mp hq) ins u (s u) (fun k => xs k u)
      (hs u (by omega)) (by intro k hk; exact hx k hk u (by omega)) (hsw u (by omega))
      (by intro k hk; exact hxw k hk u (by omega)) (hi q (List.mem_range.mp hq) u (by omega))
  have hsequence : ∃vs,((List.range ws.length).map fun q => busMuxMultiLaneSpec n ws L ins q t).mapM id=some vs := by
    generalize List.range ws.length=qs at *
    induction qs with
    | nil => exact ⟨[],rfl⟩
    | cons q qs ih =>
      obtain ⟨v,hv⟩ := hp q (by simp)
      obtain ⟨vs,hvs⟩ := ih (by intro k hk; exact hp k (by simp [hk]))
      exact ⟨v::vs,by simp only [List.map_cons,List.mapM_cons,id_eq,Option.bind_eq_bind,hv,hvs,Option.bind_some];rfl⟩
  obtain ⟨vs,hvs⟩ := hsequence
  simp [busPackOptional,hvs]
end Casper.Blocks
