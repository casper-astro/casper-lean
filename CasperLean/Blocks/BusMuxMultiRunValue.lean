/- Finite-prefix selection laws for the actual multiple-input mux runner. -/
import CasperLean.Blocks.BusMuxMultiRunProofs
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem bmm_comb (n L : ℕ) (hn : 0 < n) (sel : TV) (ty : Ty) (x : ℕ → ℕ)
    (hb : sel.ty.bp = 0) (hs : sel.bits < n) :
    (Prim.mux n L).evalComb (sel :: (List.range n).map (fun k => (⟨ty,x k⟩ : TV))) =
      some ⟨ty,x sel.bits⟩ := by
  cases he : (List.range n).map (fun k => (⟨ty,x k⟩ : TV)) with
  | nil =>
    have := congrArg List.length he
    simp at this
    omega
  | cons d ds =>
    have hm : d ∈ (List.range n).map (fun k => (⟨ty,x k⟩ : TV)) := by rw [he]; simp
    obtain ⟨k,hk,hd⟩ := List.mem_map.mp hm
    have hdty : d.ty = ty := by rw [← hd]
    have hl : (d::ds).length = n := by rw [← he]; simp
    have hall : (d::ds).all (fun v => v.ty = d.ty) = true := by
      rw [← he,hdty]
      simp
    simp only [Prim.evalComb,hl,hb,hs,and_self,↓reduceIte,hall]
    rw [← he]
    simp [List.getElem?_eq_getElem (show sel.bits < (List.range n).length by simpa using hs)]


private theorem bmm_lanes_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0<w) :
    ∀ a ∈ busMuxInputLanes ws, a.Valid := by
  intro a ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp ha
  exact ⟨hw w hw',by simp⟩

theorem busMuxMultiRunSelector_value (n : ℕ) (ws : List ℕ) (hn : 2≤n) (hN : 0<ws.length)
    (ins : Array (Array (Option TV))) (T : ℕ) (sel : ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxMultiRunSelector n ws ins T) T q)[t]?.getD none =
      some ⟨{w:=clog2 n},busMuxSelection n ws (sel t) q⟩ := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunSelector busMuxMultiRunSelectorPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq]
  have hin : (#[busMuxMultiRunInput ins T 0][0]?.bind (·[t]?)).getD none = some (sel t) := by
    simp [busMuxMultiRunInput,show t<T+1 by omega,hs t ht]
  exact busExpandEqual_sem_value ws.length (clog2 n) 0 false hN (clog2_pos_of_two_le n hn)
    (by omega) q 64 T t hq ht _ (sel t) (hsw t ht) hin

theorem busMuxMultiRunSplit_value (ws : List ℕ) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (T k : ℕ) (x : ℕ → TV)
    (hxw : ∀ s ≤ T, (x s).ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (x s))
    (q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxMultiRunSplit ws ins T k) T q)[t]?.getD none =
      some ⟨{w:=ws.getD q 0},field ws (x t).bits q⟩ := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunSplit busMuxMultiRunSplitPrim debusPrim
  rw [run_lib_sample]
  rotate_left
  · simpa using hq
  have hin : (#[busMuxMultiRunInput ins T (k+1)][0]?.bind (·[t]?)).getD none = some (x t) := by
    simp [busMuxMultiRunInput,show t<T+1 by omega,hx t ht]
  have h := busExpand_sem_value (busMuxInputLanes ws) (by simpa [busMuxInputLanes] using hN)
    (bmm_lanes_valid ws hw) q 64 T t (by simpa [busMuxInputLanes] using hq) ht _ (x t)
    (by simpa [busExpandWidths,busMuxInputLanes,List.map_map,Function.comp_def] using hxw t ht) hin
  simpa [debusPrim,busMuxInputLanes,busExpandParams,busExpandWidths,
    BusExpandLane.ty,List.map_map,Function.comp_def,← List.map_eq_flatMap,List.getD,
    List.getElem?_eq_getElem hq] using h

theorem busMuxMultiRunMux_value (n : ℕ) (ws : List ℕ) (L : ℕ)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (T : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ T, (xs k s).ty.w = ws.sum)
    (hx : ∀ k<n, ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (xs k s))
    (hselect : ∀ s ≤ T, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (q t : ℕ) (hq : q<ws.length) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxMultiRunMux n ws L ins T q) T 0)[t]?.getD none =
      some (busMuxLaneValue n ws L sel xs t q) := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunMux
  apply run_comb_delayed ins T (.mux n L) _ rfl rfl (by intro j hj; cases hj)
    (fun s => ⟨{w:=clog2 n},busMuxSelection n ws (sel s) q⟩ ::
      (List.range n).map (fun k => (⟨{w:=ws.getD q 0},field ws (xs k s).bits q⟩ : TV)))
    {w:=ws.getD q 0} (fun s => busMuxLaneBits n ws (sel s) (fun k => xs k s) q) _ _ t ht
  · intro s hsT
    have hd : (List.range n).mapM (fun k =>
        (busMuxMultiRunAt (busMuxMultiRunSplit ws ins T k) T q)[s]?.getD none) =
        some ((List.range n).map (fun k => (⟨{w:=ws.getD q 0},field ws (xs k s).bits q⟩ : TV))) := by
      apply bc_mapM_some
      intro k hk
      have hk' : k<n := List.mem_range.mp hk
      exact busMuxMultiRunSplit_value ws hN hw ins T k (xs k) (hxw k hk') (hx k hk') q s hq hsT
    simpa [busMuxMultiRunMuxInputs,List.mapM_map,Function.comp_def,
      busMuxMultiRunSelector_value n ws hn hN ins T sel hsw hs q s hq hsT] using
      congrArg (fun tail => (tail.bind fun vs => some
        ((⟨{w:=clog2 n},busMuxSelection n ws (sel s) q⟩ : TV)::vs))) hd
  · intro s hsT
    exact bmm_comb n L (by omega) _ _ _ rfl (hselect s hsT q hq)

private theorem bmm_lane_widths (n : ℕ) (ws : List ℕ) (L : ℕ) (sel : ℕ → TV)
    (xs : ℕ → ℕ → TV) (t : ℕ) :
    (List.range ws.length).map (fun q => (busMuxLaneValue n ws L sel xs t q).ty.w) = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [busMuxLaneValue,List.getElem?_eq_getElem hi']

theorem busMuxMultiRunPack_value (n : ℕ) (ws : List ℕ) (L : ℕ)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (T : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ T, (xs k s).ty.w = ws.sum)
    (hx : ∀ k<n, ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (xs k s))
    (hselect : ∀ s ≤ T, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)
    (t : ℕ) (ht : t≤T) :
    (busMuxMultiRunAt (busMuxMultiRunPack n ws L ins T) T 0)[t]?.getD none =
      some (busMuxOutput n ws L sel xs t) := by
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunPack bussifyPrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ (by omega : 0<1)]
  have hsrc : ∀ q<ws.length, ((((List.range ws.length).map fun q => busMuxMultiRunAt
      (busMuxMultiRunMux n ws L ins T q) T 0).toArray)[q]?.bind (·[t]?)).getD none =
      some (busMuxLaneValue n ws L sel xs t q) := by
    intro q hq
    simpa [hq] using busMuxMultiRunMux_value n ws L hn hN hw ins T sel xs hsw hs hxw hx hselect q t hq ht
  have h := busCreate_sem_value ws.length hN 64 T t _ (busMuxLaneValue n ws L sel xs t) ht hsrc
  simpa [busMuxOutput,List.map_map,Function.comp_def,bmm_lane_widths] using h

section Values
variable (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (hn : 2≤n) (hN : 0<ws.length) (hw : ∀ w ∈ ws, 0<w)
    (ins : Array (Array (Option TV))) (fuel T : ℕ) (sel : ℕ → TV) (xs : ℕ → ℕ → TV)
    (hsw : ∀ s ≤ T, (sel s).ty.w = ws.length * clog2 n)
    (hs : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some (sel s))
    (hxw : ∀ k<n, ∀ s ≤ T, (xs k s).ty.w = ws.sum)
    (hx : ∀ k<n, ∀ s ≤ T, (ins[k+1]?.bind (·[s]?)).getD none = some (xs k s))
    (hselect : ∀ s ≤ T, ∀ q<ws.length, busMuxSelection n ws (sel s) q < n)

include hn hN hw hsw hs hxw hx hselect

/-- Each source-selected field passes through the actual splitter/mux/packer
hierarchy with latency L. Input metadata may vary, and raw bits are unrestricted. -/
theorem busMux_multi_sem_value (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busMuxOutput n ws L sel xs t) := by
  rw [busMux_multi_sem n ws L m hn]
  have h := busMuxMultiRunPack_value n ws L hn hN hw ins T sel xs hsw hs hxw hx hselect t ht
  cases m <;> simpa [busMuxMultiRunStreams] using h

/-- Recovery of each independent selected field from the actual packed output. -/
theorem busMux_multi_sem_field (t q : ℕ) (ht : t≤T) (hq : q<ws.length) :
    (((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field ws v.bits q) =
      some (delayed L 0 (fun s => busMuxLaneBits n ws (sel s) (fun k => xs k s) q) t) := by
  rw [busMux_multi_sem_value n ws L m hn hN hw ins fuel T sel xs hsw hs hxw hx hselect t ht]
  simp only [Option.map_some,busMuxOutput_field n ws L sel xs t q hq]

/-- Present legal prefixes produce zero startup bits before latency L. -/
theorem busMux_multi_sem_startup (t : ℕ) (ht : t≤T) (hstart : t<L) :
    ((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=ws.sum},0⟩ := by
  rw [busMux_multi_sem_value n ws L m hn hN hw ins fuel T sel xs hsw hs hxw hx hselect t ht,
    busMuxOutput_startup n ws L sel xs t hstart]

end Values

/-- The independent misc path uses the actual current-input-gated delay primitive. -/
theorem busMux_multi_sem_misc (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (ins : Array (Array (Option TV))) (fuel T t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, (ins[n+1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxParams n ws L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busMux_multi_sem n ws L true hn]
  change (busMuxMultiRunAt (busMuxMultiRunMisc n L ins T) T 0)[t]?.getD none = _
  rw [busMuxMultiRunAt,run_sample_default]
  unfold busMuxMultiRunMisc
  by_cases hL : L≤t <;>
    simp [runBlockStreams,busMuxMultiRunInput,show t<T+1 by omega,show t-L<T+1 by omega,
      hx t ht,hx (t-L) (by omega),hL,delayed]

end Casper.Blocks
