import CasperLean.Fixed.BusMux.Output

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (Inputs)

/-- Value presented to the output registers. Terminated selectors are
unobservable. All other codes address the complete tuple without wrapping. -/
def comb (c : Config) (ins : Inputs) (q t : Nat) : Option TV :=
  if c.n = 1 then
    if c.ws.length = 1 then busDelaySourceField c.ws 0 (busMuxRaw ins 1 t)
    else busMuxSingleCombSpec c.ws ins t
  else busMuxMultiCombSpec c.n c.ws ins q t

theorem registered (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (q t : Nat)
    (hq : q < lanes c) :
    routed c.n (install c v) ins q t = muxRegisteredSample c.delay (comb c ins q) t := by
  simp only [routed,terminated]
  cases hb : bypass c with
  | true =>
    obtain ⟨hn,hw⟩ := (bypass_iff c).mp hb
    simp only [↓reduceIte,singleton_history _ _ h hb]
    have he : comb c ins q = slice c.ws 0 (busMuxRaw ins 1) := by
      funext u; simp [comb,hn,hw,slice]
    rw [he]
    by_cases hl : c.delay = 0
    · simp [hl,busDelayClockSample,muxRegisteredSample]
      cases slice c.ws 0 (busMuxRaw ins 1) t <;> rfl
    · simp [busDelayClockSample,muxRegisteredSample,hl]
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,mux_history c v h hb ins q t hq]
    by_cases hn : c.n = 1
    · have hw : c.ws.length ≠ 1 := fun hw => by
        rw [(bypass_iff c).mpr ⟨hn,hw⟩] at hb; contradiction
      have he : comb c ins q = busMuxSingleCombSpec c.ws ins := by
        funext u; simp [comb,hn,hw]
      rw [he,ite_eq_left hn]; rfl
    · have he : comb c ins q = busMuxMultiCombSpec c.n c.ws ins q := by
        funext u; simp [comb,hn]
      rw [he,ite_eq_right hn]; rfl

theorem startup (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (q t : Nat)
    (hq : q < lanes c) (early : t < c.delay) :
    routed c.n (install c v) ins q t = (comb c ins q t).map (fun y => {y with bits := 0}) := by
  rw [registered _ _ h _ _ _ hq]
  cases he : comb c ins q t with
  | none => exact muxRegisteredSample_missing_current _ _ _ he
  | some y => exact muxRegisteredSample_startup _ _ _ early y he

theorem service (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (q u : Nat)
    (hq : q < lanes c) :
    routed c.n (install c v) ins q (u+c.delay) =
      if (comb c ins q (u+c.delay)).isSome then comb c ins q u else none := by
  rw [registered _ _ h _ _ _ hq]
  by_cases hl : c.delay = 0
  · simp [hl,muxRegisteredSample_zero]
  · simp [muxRegisteredSample,hl]
    cases comb c ins q (u+c.delay) <;> rfl

theorem delivery_bits (c : Config) (v : Values) (h : Legal c) (ins : Inputs) (u : Nat)
    (old now : Nat → TV)
    (ho : ∀ q < lanes c, comb c ins q u = some (old q))
    (hn : ∀ q < lanes c, comb c ins q (u+c.delay) = some (now q)) :
    (run c.n (install c v) ins (u+c.delay)).head? =
      some (some ⟨{w:=((List.range (lanes c)).map (fun q => (old q).ty.w)).sum},
        Casper.concat ((List.range (lanes c)).map (fun q => ((old q).bits,(old q).ty.w)))⟩) := by
  have he : (List.range (lanes c)).map (fun q => routed c.n (install c v) ins q (u+c.delay)) =
      ((List.range (lanes c)).map old).map some := by
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    have hi := List.mem_range.mp hq
    rw [service _ _ h _ _ _ hi,hn q hi,ho q hi]
    rfl
  have seq (xs : List TV) : (xs.map some).mapM id = some xs := by
    induction xs with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.mapM_cons,id_eq,Option.bind_eq_bind,Option.bind_some,ih,Option.pure_def]
  rw [run,List.head?_cons,output_path _ _ h,he,busPackOptional,seq]
  simp [Function.comp_def]

theorem selector_irrelevant (c : Config) (v : Values) (h : Legal c)
    (hn : c.n = 1) (hw : c.ws.length = 1) (a b : Inputs) (t : Nat)
    (same : ∀ u ≤ t, busMuxRaw a 1 u = busMuxRaw b 1 u) :
    data c.n (install c v) a t = data c.n (install c v) b t := by
  rw [direct_output _ _ h hn hw,direct_output _ _ h hn hw]
  simp only [busDelayClockSample,same t (by omega),same (t-c.delay) (by omega)]

theorem singleton_value (w l u : Nat) (m : Bool) (v : Values) (ins : Inputs)
    (hw : 0 < w) (bound : w ≤ 2^53) (x y : TV)
    (hx : busMuxRaw ins 1 u = some x) (hy : busMuxRaw ins 1 (u+l) = some y)
    (wx : w ≤ x.ty.w) (wy : w ≤ y.ty.w) :
    data 1 (install ⟨1,[w],l,m⟩ v) ins (u+l) =
      some ⟨{w:=w},x.bits / 2^(x.ty.w-w) % 2^w⟩ := by
  have h : Legal ⟨1,[w],l,m⟩ := by simp [Legal,hw]; exact bound
  rw [direct_output _ _ h rfl rfl]
  simp [busDelayClockSample,busDelaySourceField,hx,hy,wx,wy,busPackOptional,Casper.concat]

theorem single_choice (c : Config) (ins : Inputs) (t : Nat) (s x : TV)
    (hn : c.n = 1) (hf : 2 ≤ c.ws.length)
    (hs : busMuxRaw ins 0 t = some s) (hx : busMuxRaw ins 1 t = some x)
    (sw : clog2 c.ws.length ≤ s.ty.w) (xw : c.ws.sum ≤ x.ty.w)
    (hi : (busMuxSourceValue [clog2 c.ws.length] 0 s).bits < c.ws.length) :
    comb c ins 0 t = some ⟨{w:=((busMuxSourceValues c.ws x).map (·.ty.w)).foldl max 0},
      ((busMuxSourceValues c.ws x)[(busMuxSourceValue [clog2 c.ws.length] 0 s).bits]'(by
        simpa [busMuxSourceValues] using hi)).bits⟩ := by
  rw [comb,ite_eq_left hn,ite_eq_right (by omega)]
  exact busMux_single_comb_present _ hf _ _ _ _ hs hx sw xw hi

theorem multi_choice (c : Config) (ins : Inputs) (q t : Nat) (s : TV) (xs : Nat → TV)
    (hn : 2 ≤ c.n) (hq : q < c.ws.length) (hs : busMuxRaw ins 0 t = some s)
    (hx : ∀ k < c.n, busMuxRaw ins (k+1) t = some (xs k))
    (sw : (List.replicate c.ws.length (clog2 c.n)).sum ≤ s.ty.w)
    (xw : ∀ k < c.n, c.ws.sum ≤ (xs k).ty.w) :
    let code := (busMuxSourceValue (List.replicate c.ws.length (clog2 c.n)) q s).bits
    comb c ins q t = if code < c.n then some (busMuxSourceValue c.ws q (xs code)) else none := by
  intro code
  let ys := (List.range c.n).map fun k => busMuxSourceValue c.ws q (xs k)
  have eq : (List.range c.n).map (fun k => busDelaySourceField c.ws q (busMuxRaw ins (k+1) t)) =
      ys.map some := by
    unfold ys
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    rw [hx k (List.mem_range.mp hk),busMux_source_present _ _ _ hq (xw k (List.mem_range.mp hk))]
    rfl
  rw [comb,ite_eq_right (by omega),busMuxMultiCombSpec,hs,
    busMux_source_present _ _ _ (by simpa using hq) sw,eq]
  have hl : ys.length = c.n := by simp [ys]
  split
  · rename_i hi
    have ok : code < ys.length := by omega
    rw [muxSelectUnsigned_values _ _ rfl ok]
    have hw : (ys.map (·.ty.w)).foldl max 0 = c.ws.getD q 0 := by
      let w := c.ws.getD q 0
      have hc : ∀ n, (List.replicate (n+1) w).foldl max 0 = w := by
        intro n
        simp only [List.replicate_succ,List.foldl_cons,Nat.zero_max]
        induction n <;> simp [List.replicate_succ, *]
      have e : ys.map (·.ty.w) = List.replicate c.n w := by simp [ys,busMuxSourceValue,w,Function.comp_def]
      rw [e,show c.n = c.n - 1 + 1 by omega]
      exact hc _
    rw [hw]
    simp [ys,code,busMuxSourceValue]
  · rename_i hi
    exact muxSelectUnsigned_unused_code _ _ (show ys.length ≤ code by omega)

end Casper.Fixed.BusMux
