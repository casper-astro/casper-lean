import CasperLean.Blocks.BusMuxCompleteSingle
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem muxRegisteredSample_zero (comb : ℕ→Option TV) (t : ℕ) :
    muxRegisteredSample 0 comb t=comb t := by simp [muxRegisteredSample]

theorem muxRegisteredSample_missing_current (L t : ℕ) (comb : ℕ→Option TV)
    (h : comb t=none) : muxRegisteredSample L comb t=none := by simp [muxRegisteredSample,h]

theorem muxRegisteredSample_startup (L t : ℕ) (comb : ℕ→Option TV) (ht : t<L)
    (v : TV) (hv : comb t=some v) :
    muxRegisteredSample L comb t=some {v with bits:=0} := by
  simp [muxRegisteredSample,hv,show L≠0 by omega,show ¬L≤t by omega]

/-- Exact service: an input combination admitted at u is delivered at u+L
when the current input combination is valid. For physically present valid
streams this service condition holds at every clock; no sparse pulses needed. -/
theorem muxRegisteredSample_delivery (L u : ℕ) (comb : ℕ→Option TV)
    (old now : TV) (hold : comb u=some old) (hnow : comb (u+L)=some now) :
    muxRegisteredSample L comb (u+L)=some old := by
  by_cases hL : L=0
  · subst L
    simpa [muxRegisteredSample] using hold
  · simp [muxRegisteredSample,hL,hnow,hold]

theorem muxSelectUnsigned_values (s : TV) (vs : List TV) (hbp : s.ty.bp=0)
    (hi : s.bits<vs.length) :
    muxSelectUnsigned (some s) (vs.map some)=
      some ⟨{w:=(vs.map (·.ty.w)).foldl max 0},(vs[s.bits]'hi).bits⟩ := by
  have hm : (vs.map some).mapM id=some vs := by
    clear hbp hi
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons,List.mapM_cons,id_eq,Option.bind_eq_bind,Option.bind_some,ih,Option.pure_def]
  simp [muxSelectUnsigned,hm,List.getElem?_eq_getElem hi,hbp]

theorem muxSelectUnsigned_unused_code (s : TV) (vs : List TV) (hi : vs.length ≤ s.bits) :
    muxSelectUnsigned (some s) (vs.map some)=none := by
  have hm : (vs.map some).mapM id=some vs := by
    clear hi
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons,List.mapM_cons,id_eq,Option.bind_eq_bind,Option.bind_some,ih,Option.pure_def]
  simp [muxSelectUnsigned,hm,List.getElem?_eq_none hi]

/-- Independent misc path never depends on selector validity or data inputs. -/
theorem busMux_multi_misc_optional (n : ℕ) (ws : List ℕ) (L : ℕ) (hn : 2≤n)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxParams n ws L true)) ins T)[1]?.bind (·[t]?)).getD none =
      busDelayClockSample L (busMuxRaw ins (n+1)) t := by
  rw [busMux_multi_sem n ws L true hn fuel T ins]
  change ((runBlockStreams ins T (.delay L true) [busMuxMultiRunInput ins T (n+1)])[0]?.getD
    (Array.replicate (T+1) none))[t]?.getD none = _
  simp [runBlockStreams,busMuxMultiRunInput,busMuxRaw,show t<T+1 by omega,
    show t-L<T+1 by omega,busDelayClockSample]

theorem busMux_single_misc_optional (ws : List ℕ) (L : ℕ)
    (fuel T t : ℕ) (ins : Array BdeStream) (ht : t≤T) :
    ((Netlist.sem fuel (busMux (busMuxParams 1 ws L true)) ins T)[1]?.bind (·[t]?)).getD none =
      busDelayClockSample L (busMuxRaw ins 2) t := by
  rw [busMux_single_sem ws L true fuel T ins]
  change ((runBlockStreams ins T (.delay L true) [busMuxSingleRunInput ins T 2])[0]?.getD
    (Array.replicate (T+1) none))[t]?.getD none = _
  simp [runBlockStreams,busMuxSingleRunInput,busMuxRaw,show t<T+1 by omega,
    show t-L<T+1 by omega,busDelayClockSample]

/-- Family progress through the actual graph. Every premise is an independent
arithmetic input-slicing/selection condition at the admission and service clock. -/
theorem busMux_single_delivery (ws : List ℕ) (L u : ℕ) (m : Bool)
    (hN : 2≤ws.length) (hw : ∀w∈ws,0<w) (fuel T : ℕ) (ins : Array BdeStream)
    (ht : u+L≤T) (old now : TV)
    (ho : busMuxSingleCombSpec ws ins u=some old)
    (hn : busMuxSingleCombSpec ws ins (u+L)=some now) :
    ((Netlist.sem fuel (busMux (busMuxParams 1 ws L m)) ins T)[0]?.bind (·[u+L]?)).getD none =
      busPackOptional [some old] := by
  rw [busMux_single_optional_allwidth ws L m hN hw fuel T (u+L) ins ht]
  unfold busMuxSingleOutputSpec busMuxSingleLaneSpec
  rw [muxRegisteredSample_delivery L u _ old now ho hn]

theorem busMux_multi_delivery (n : ℕ) (ws : List ℕ) (L u : ℕ) (m : Bool)
    (hN : 0<ws.length) (hw : ∀w∈ws,0<w) (hn : 2≤n)
    (fuel T : ℕ) (ins : Array BdeStream) (ht : u+L≤T) (old now : ℕ→TV)
    (ho : ∀q<ws.length,busMuxMultiCombSpec n ws ins q u=some (old q))
    (hc : ∀q<ws.length,busMuxMultiCombSpec n ws ins q (u+L)=some (now q)) :
    ((Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T)[0]?.bind (·[u+L]?)).getD none =
      busPackOptional ((List.range ws.length).map fun q => some (old q)) := by
  rw [busMux_multi_optional_allwidth n ws L m hn hN hw fuel T (u+L) ins ht]
  unfold busMuxMultiOutputSpec
  congr 1
  apply List.map_congr_left
  intro q hq
  exact muxRegisteredSample_delivery L u _ (old q) (now q)
    (ho q (List.mem_range.mp hq)) (hc q (List.mem_range.mp hq))

/-- No reset or enable port exists: arbitrary future changes have no effect on
any output at an earlier clock in the independent registered contract. -/
theorem muxRegisteredSample_causal (L t : ℕ) (a b : ℕ→Option TV)
    (h : ∀s≤t,a s=b s) : muxRegisteredSample L a t=muxRegisteredSample L b t :=
  muxRegisteredSample_congr L t a b h
end Casper.Blocks
