/- Fixed present Boolean streams through the source reorder sync chain. -/
import CasperLean.Blocks.ReorderRunSyncOuter
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

theorem rsoInput_sample (ins : Array (Array (Option TV))) (T k t : ℕ) (ht : t≤T) :
    (rsoInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [rsoInput,reorderO1First,runBlockStreams,show t<T+1 by omega]

theorem rsoDelay_bool (ins : Array (Array (Option TV))) (T L : ℕ)
    (src : Array (Option TV)) (s : ℕ → Bool)
    (hs : ∀ u≤T, src[u]?.getD none = some (syncTV (s u)))
    (t : ℕ) (ht : t≤T) :
    (rsoDelay ins T L src)[t]?.getD none =
      some (syncTV (Reorder.HW.dly L false s t)) := by
  by_cases hL : L≤t
  · simp [rsoDelay,reorderO1First,runBlockStreams,show t<T+1 by omega,
      hs t ht,hs (t-L) (by omega),Reorder.HW.dly,hL]
  · simp [rsoDelay,reorderO1First,runBlockStreams,show t<T+1 by omega,
      hs t ht,Reorder.HW.dly,hL,syncTV]

theorem rsoOr_bool (ins : Array (Array (Option TV))) (T : ℕ)
    (x en : Array (Option TV)) (s e : ℕ → Bool)
    (hs : ∀ u≤T, x[u]?.getD none = some (syncTV (s u)))
    (he : ∀ u≤T, en[u]?.getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rsoOr ins T x en)[t]?.getD none = some (syncTV (s t || e t)) := by
  have hc (a b : Bool) : (Prim.logical .or 2 0).evalComb [syncTV a,syncTV b] =
      some (syncTV (a || b)) := by
    cases a <;> cases b <;> simp [Prim.evalComb,syncTV,List.range_succ]
  have h := run_comb_delayed ins T (.logical .or 2 0) [x,en] rfl rfl
    (by intro n h; cases h)
    (fun u => [syncTV (s u),syncTV (e u)]) {w:=1,bool:=true}
    (fun u => if s u || e u then 1 else 0)
    (by intro u hu; simp [hs u hu,he u hu])
    (by intro u hu; simpa [syncTV] using hc (s u) (e u)) t ht
  simpa [rsoOr,reorderO1First,run_sample_default,delayed,Prim.latency,syncTV]
    using h

theorem rsoChild_bool (T N : ℕ) (x en : Array (Option TV)) (s e : ℕ → Bool)
    (hs : ∀ u≤T, x[u]?.getD none = some (syncTV (s u)))
    (he : ∀ u≤T, en[u]?.getD none = some (syncTV (e u)))
    (t : ℕ) (ht : t≤T) :
    (rsoChild T N x en)[t]?.getD none =
      some (syncTV (syncOutputEn N s e t)) := by
  simpa [rsoChild,reorderO1First,run_sample_default] using
    syncDelayEn_sem_value N 64 T t #[x,en] s e ht
      (by intro u hu; simpa using hs u hu)
      (by intro u hu; simpa using he u hu)

end Casper.Blocks
