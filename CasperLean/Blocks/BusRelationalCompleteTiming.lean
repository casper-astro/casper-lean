import CasperLean.Blocks.BusRelationalCompleteRun
namespace Casper.Blocks
open Casper.HW

/-- Latency0 is combinational for both enabled/disabled source configurations;
CE does not gate this canonical primitive case. The vendor bridge is separate. -/
theorem busRelational_latency_zero (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) (hL : p.latency=0) :
    busRelationalLaneSample r p ins q t=busRelationalCompareSample r.relation
      (busRelationalOperandA r ins q t) (busRelationalOperandB r ins q t) := by
  unfold busRelationalLaneSample
  cases he : p.en <;> simp [hL,servicedOutput,busRelationalDisabledSample]

/-- Exact enabled state transition, including admitted absent values. A service
event advances one queue cell and disabled clocks retain the current value. -/
theorem busRelational_enabled_event_step (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) (hen : p.en=true) (hL : 0<p.latency) :
    busRelationalLaneSample r p ins q (t+1)=
      if busRelationalEnableEvent ins q t then
        servicedOutput (p.latency-1) (some ⟨{w:=1,bool:=true},0⟩)
          (fun s=>busRelationalCompareSample r.relation
            (busRelationalOperandA r ins q s) (busRelationalOperandB r ins q s))
          (busRelationalEnableEvent ins q) t
      else busRelationalLaneSample r p ins q t := by
  obtain ⟨L,h⟩ : ∃L,p.latency=L+1 := ⟨p.latency-1,by omega⟩
  simp only [busRelationalLaneSample,hen,ite_true,h,servicedOutput_succ_time,Nat.add_sub_cancel]

/-- Independent lane CE hold law for every data/missing/type history. -/
theorem busRelational_enabled_hold (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) (hen : p.en=true) (hL : 0<p.latency)
    (he : busRelationalEnableEvent ins q t=false) :
    busRelationalLaneSample r p ins q (t+1)=busRelationalLaneSample r p ins q t := by
  rw [busRelational_enabled_event_step r p ins q t hen hL,he]
  rfl

private theorem relationalHistoryLength {α : Type} (data : ℕ→α) (en : ℕ→Bool) (t : ℕ) :
    (admittedHistory data en t).length=enabledCount en t := by
  induction t with
  | zero => rfl
  | succ t ih => cases he : en t <;> simp [admittedHistory,enabledCount,he,ih]

/-- Startup count is exact even with missing operands/CE: unfilled positive
latency registers expose Boolean0 until L actual service events have occurred. -/
theorem busRelational_enabled_startup (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) (hen : p.en=true)
    (hc : enabledCount (busRelationalEnableEvent ins q) t<p.latency) :
    busRelationalLaneSample r p ins q t=some ⟨{w:=1,bool:=true},0⟩ := by
  have hL : p.latency≠0 := by omega
  simp only [busRelationalLaneSample,hen,ite_true,servicedOutput,hL,ite_false]
  rw [List.getElem?_eq_none (by rw [relationalHistoryLength];omega)]
  rfl

/-- Disabled startup retains the actual current-presence guard. -/
theorem busRelational_disabled_startup (r : BusRelationalChecked) (p : BusRelationalP)
    (ins : RelStreams) (q t : ℕ) (hen : p.en=false) (hc : t<p.latency)
    (a b : TV) (ha : busRelationalOperandA r ins q t=some a)
    (hb : busRelationalOperandB r ins q t=some b) :
    busRelationalLaneSample r p ins q t=some ⟨{w:=1,bool:=true},0⟩ := by
  have hL : p.latency≠0 := by omega
  simp [busRelationalLaneSample,hen,busRelationalDisabledSample,busRelationalCompareSample,
    ha,hb,hL,show ¬p.latency≤t by omega]
end Casper.Blocks
