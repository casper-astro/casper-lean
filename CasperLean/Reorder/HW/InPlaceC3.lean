/-
  Contract C3 for the cycle-accurate in-place drawing, and the hazard counterexample family.
-/
import CasperLean.Reorder.HW.InPlaceProof

namespace Reorder
namespace HW
namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

/-- **C3 (patched, in-place, cycle-accurate).** For every input stream, every lane, every
  `rep, bl, fl`, both RAM drawings, every `current_map` collision behaviour and every
  `current_map` power-up content `cm0`: if the contract
  defines the output of input cycle `t` as `v`, then `valid` is high `D = 2+ml+rep+bl+fl`
  cycles later and every `dout<l>` carries lane `l` of `v`.  Hypothesis: `N ≥ 2·ml + 3`. -/
theorem ip_C3_patched (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hK : 2 * c.ml + 3 ≤ N) (hv : c.v = .patched)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.ipValid (t + c.ipD) = true ∧ ∀ l, c.ipDout l (t + c.ipD) = w l := by
  intro t w hw
  have h := inplace_correct_from_reset hN map c.inp hb hspec
    ({ IP.init (fun a _ => c.ram0 a) with cm := c.cm0 } : IP N (Fin ni → β)) (CS.init cur0)
    rfl rfl rfl rfl rfl t w hw
  rw [← hv] at h
  have hr := c.ip_refines hN map hmap hK t
  change (c.absIP map t).out (c.inp t) = some w at h
  unfold IP.out at h
  split_ifs at h with he
  cases h
  exact ⟨by rw [hr.1]; exact he, hr.2⟩

/-- **C3 (stock, in-place, cycle-accurate) on stock-legal inputs** (Memo #25 cadence,
  `map ^ r = 1`). -/
theorem ip_C3_stock (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (hmap : c.map = map)
    (hK : 2 * c.ml + 3 ≤ N) (hv : c.v = .stock) (r : ℕ) (hr : map ^ r = 1)
    (hL : StockLegal N r c.inp)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.ipValid (t + c.ipD) = true ∧ ∀ l, c.ipDout l (t + c.ipD) = w l := by
  intro t w hw
  have h : (run (IP.step .stock map) ({ IP.init (fun a _ => c.ram0 a) with cm := c.cm0 } :
      IP N (Fin ni → β)) c.inp t).out (c.inp t) = some w := by
    rw [stock_eq_patched_inplace map r hr c.inp hL _ rfl rfl rfl t]
    exact inplace_correct_from_reset hN map c.inp hb hspec _ (CS.init cur0)
      rfl rfl rfl rfl rfl t w hw
  rw [← hv] at h
  have hr' := c.ip_refines hN map hmap hK t
  change (c.absIP map t).out (c.inp t) = some w at h
  unfold IP.out at h
  split_ifs at h with he
  cases h
  exact ⟨by rw [hr'.1]; exact he, hr'.2⟩

/-- T1 for `valid`: the `valid` path does not depend on the variant. -/
theorem ipValid_variant (v' : Variant) : ({ c with v := v' } : Cfg N ni β).ipValid = c.ipValid :=
  rfl

end Cfg
end HW
end Reorder
