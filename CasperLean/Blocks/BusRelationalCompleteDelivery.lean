import CasperLean.Blocks.BusRelationalCompleteProgress
import CasperLean.Blocks.BusRelationalCompleteTiming
namespace Casper.Blocks
open Casper.HW

private theorem relationalHistoryIdentity {α : Type} (data : ℕ→α) (en : ℕ→Bool)
    (n t : ℕ) (hnt : n<t) (hen : en n=true) :
    (admittedHistory data en t)[enabledCount en t-enabledCount en (n+1)]?=some (data n) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hnt' : n<t
    · have hp:=ih hnt'
      have hc:=enabledCount_mono en (show n+1≤t by omega)
      cases he : en t
      · simpa [admittedHistory,enabledCount,he] using hp
      · have hi : enabledCount en t+1-enabledCount en (n+1)=
            (enabledCount en t-enabledCount en (n+1))+1 := by omega
        simp only [admittedHistory,he,ite_true]
        rw [show enabledCount en (t+1)=enabledCount en t+1 by simp [enabledCount,he],hi]
        simpa using hp
    · have hnt0 : n=t := by omega
      subst n
      simp [admittedHistory,enabledCount,hen]

/-- Exact identity delivery after L lane service events. It preserves admitted
absence as well as every numeric comparison value and input metadata history. -/
theorem busRelational_enabled_delivery (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q n t : ℕ) (hen : p.en=true) (hL : 0<p.latency)
    (hnt : n<t) (he : busRelationalEnableEvent ins q n=true)
    (hc : enabledCount (busRelationalEnableEvent ins q) t=
      enabledCount (busRelationalEnableEvent ins q) (n+1)+(p.latency-1)) :
    busRelationalLaneSample r p ins q t=busRelationalCompareSample r.relation
      (busRelationalOperandA r ins q n) (busRelationalOperandB r ins q n) := by
  simp only [busRelationalLaneSample,hen,ite_true,servicedOutput,show p.latency≠0 by omega,ite_false]
  have hi : enabledCount (busRelationalEnableEvent ins q) t-
      enabledCount (busRelationalEnableEvent ins q) (n+1)=p.latency-1 := by omega
  rw [←hi,relationalHistoryIdentity _ _ n t hnt he]
  rfl

/-- Finite input-side service suffices for eventual exact comparison delivery;
no output assumption or always-enabled control shortcut is used. -/
theorem busRelational_enabled_eventual (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q n t : ℕ) (hen : p.en=true) (hL : 0<p.latency)
    (hnt : n+1≤t) (he : busRelationalEnableEvent ins q n=true)
    (hc : enabledCount (busRelationalEnableEvent ins q) (n+1)+(p.latency-1)≤
      enabledCount (busRelationalEnableEvent ins q) t) :
    ∃u,n<u ∧ u≤t ∧ busRelationalLaneSample r p ins q u=
      busRelationalCompareSample r.relation (busRelationalOperandA r ins q n) (busRelationalOperandB r ins q n) := by
  obtain ⟨u,hnu,hut,hcount⟩:=enabledCount_reaches (busRelationalEnableEvent ins q) (n+1) (p.latency-1) t hnt hc
  exact ⟨u,by omega,hut,busRelational_enabled_delivery r p ins q n u hen hL (by omega) he hcount⟩

/-- Relative FIFO positions preserve admission order independently per lane. -/
theorem busRelational_enabled_order (ins : RelStreams) (q a b t : ℕ)
    (hab : a<b) (hbt : b<t) (ha : busRelationalEnableEvent ins q a=true)
    (hb : busRelationalEnableEvent ins q b=true) :
    enabledCount (busRelationalEnableEvent ins q) t-enabledCount (busRelationalEnableEvent ins q) (b+1)<
      enabledCount (busRelationalEnableEvent ins q) t-enabledCount (busRelationalEnableEvent ins q) (a+1) :=
  enabledHistory_index_order _ a b t hab hbt ha hb

/-- Actual PUBLIC bus delivers the exact independently admitted comparison for
each lane, packed in source order, under input-side service counts alone. -/
theorem busRelational_public_enabled_delivery (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t≤T) (n : ℕ→ℕ)
    (hen : p.en=true) (hL : 0<p.latency)
    (hnt : ∀q<r.components,n q<t)
    (he : ∀q<r.components,busRelationalEnableEvent ins q (n q)=true)
    (hc : ∀q<r.components,enabledCount (busRelationalEnableEvent ins q) t=
      enabledCount (busRelationalEnableEvent ins q) (n q+1)+(p.latency-1)) :
    (((busRelationalCompleteDrawing r p).run ins T)[0]?.bind (·[t]?)).getD none=
      busPackOptional ((List.range r.components).map fun q=>busRelationalCompareSample r.relation
        (busRelationalOperandA r ins q (n q)) (busRelationalOperandB r ins q (n q))) := by
  rw [busRelational_complete_data r p ins T t ht]
  unfold busRelationalDataSample
  congr 1
  apply List.map_congr_left
  intro q hq
  have hq':=List.mem_range.mp hq
  exact busRelational_enabled_delivery r p ins q (n q) t hen hL (hnt q hq') (he q hq') (hc q hq')

/-- Ordinary exact-L identity includes the actual current-presence guard.
Operands at the delivered time may be absent and remain explicit Option values. -/
theorem busRelational_disabled_delivery (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) (hen : p.en=false) (hL : p.latency≤t)
    (ha : ∃v,busRelationalRaw ins 0 t=some v ∧ (busExpandMixedWidths (r.a.map Subtype.val)).sum≤v.ty.w)
    (hb : ∃v,busRelationalRaw ins 1 t=some v ∧ (busExpandMixedWidths (r.b.map Subtype.val)).sum≤v.ty.w) :
    busRelationalLaneSample r p ins q t=busRelationalCompareSample r.relation
      (busRelationalOperandA r ins q (t-p.latency)) (busRelationalOperandB r ins q (t-p.latency)) := by
  obtain ⟨a,ha,haw⟩:=ha
  obtain ⟨b,hb,hbw⟩:=hb
  obtain ⟨x,hx,_⟩:=busRelational_operand_present r.a r.aKept (q%r.a.length) (Nat.mod_lt _ r.aNonempty) a haw
  obtain ⟨y,hy,_⟩:=busRelational_operand_present r.b r.bKept (q%r.b.length) (Nat.mod_lt _ r.bNonempty) b hbw
  have hA : busRelationalOperandA r ins q t=some x := by simpa [busRelationalOperandA,ha] using hx
  have hB : busRelationalOperandB r ins q t=some y := by simpa [busRelationalOperandB,hb] using hy
  by_cases hz : p.latency=0
  · simp [busRelationalLaneSample,hen,busRelationalDisabledSample,busRelationalCompareSample,hA,hB,hz]
  · simp [busRelationalLaneSample,hen,busRelationalDisabledSample,busRelationalCompareSample,hA,hB,hz,hL]

/-- The actual public ordinary bus returns every lane's exact L-cycle-old
comparison in source order; source input current presence discharges its guard. -/
theorem busRelational_public_disabled_delivery (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (T t : ℕ) (ht : t≤T) (hen : p.en=false) (hL : p.latency≤t)
    (ha : ∃v,busRelationalRaw ins 0 t=some v ∧ (busExpandMixedWidths (r.a.map Subtype.val)).sum≤v.ty.w)
    (hb : ∃v,busRelationalRaw ins 1 t=some v ∧ (busExpandMixedWidths (r.b.map Subtype.val)).sum≤v.ty.w) :
    (((busRelationalCompleteDrawing r p).run ins T)[0]?.bind (·[t]?)).getD none=
      busPackOptional ((List.range r.components).map fun q=>busRelationalCompareSample r.relation
        (busRelationalOperandA r ins q (t-p.latency)) (busRelationalOperandB r ins q (t-p.latency))) := by
  rw [busRelational_complete_data r p ins T t ht]
  unfold busRelationalDataSample
  congr 1
  apply List.map_congr_left
  intro q hq
  exact busRelational_disabled_delivery r p ins q t hen hL ha hb
end Casper.Blocks
