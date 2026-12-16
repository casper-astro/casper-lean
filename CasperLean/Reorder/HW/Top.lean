/-
  The whole block: which drawing `reorder_init.m` emits, its outputs, and the top-level
  cycle-accurate theorems.
-/
import CasperLean.Reorder.HW.Marker
import CasperLean.Reorder.HW.Hazard

namespace Reorder
namespace HW

/-- The four drawings of `reorder_init.m` (lines 111-112, 311, 325, 369, 405, 504):
  `double_buffer = 1` (forced by `software_controlled = on`) -> `dbl`; otherwise by
  `order = compute_order(map)`: 1 -> `order1`, 2 -> `order2`, > 2 -> `inPlace`. -/
inductive Drawing
  | order1
  | order2
  | inPlace
  | dbl
  deriving DecidableEq, Repr

def drawingOf (doubleBuffer : Bool) (order : ℕ) : Drawing :=
  if doubleBuffer then .dbl else if order = 1 then .order1 else if order = 2 then .order2
  else .inPlace

namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

/-- End-to-end latency `D` (C3.2). -/
def D : Drawing → ℕ
  | .order1 => c.o1D
  | .order2 => c.o2D
  | .inPlace => c.ipD
  | .dbl => c.dbD

/-- Port `valid`. -/
def valid : Drawing → ℕ → Bool
  | .order1 => c.o1Valid
  | .order2 => c.o2Valid
  | .inPlace => c.ipValid
  | .dbl => c.dbValid

/-- Ports `dout0 .. dout(ni-1)`; `mrd` is the map memory read stream (only the
  double-buffered drawing has a writable map memory; the ROM case is `fun _ => c.map`). -/
def dout (mrd : ℕ → Fin N → Fin N) : Drawing → Fin ni → ℕ → β
  | .order1 => c.o1Dout
  | .order2 => c.o2Dout
  | .inPlace => c.ipDout
  | .dbl => c.dbDout mrd

/-- Port `sync_out`. -/
def syncOutPort : Drawing → ℕ → Bool
  | .order1 => c.o1SyncOut
  | .order2 => c.o2SyncOut
  | .inPlace => c.ipSyncOut
  | .dbl => c.dbSyncOut

/-- The hypothesis each drawing needs for C3: the map's order for the drawing the generator
  picks (order 1: identity; order 2: involution), and the in-place hazard bound. -/
def C3Hyp (map : Equiv.Perm (Fin N)) : Drawing → Prop
  | .order1 => map = 1
  | .order2 => map * map = 1
  | .inPlace => 2 * c.ml + 3 ≤ N
  | .dbl => True

/-- **C3, whole block, patched, cycle-accurate.** For every drawing under its hypothesis,
  every input stream, every lane: a contract-defined output `w` of input cycle `t` appears
  on `dout` with `valid` high exactly `D` cycles later. -/
theorem reorder_C3_patched (d : Drawing) (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (hmap : c.map = map) (hv : c.v = .patched) (hyp : c.C3Hyp map d)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.valid d (t + c.D d) = true ∧ ∀ l, c.dout (fun _ => c.map) d l (t + c.D d) = w l := by
  cases d with
  | order1 =>
    simp only [C3Hyp] at hyp; subst hyp
    exact c.o1_C3 hb cur0
  | order2 => exact c.o2_C3_patched hN map hmap hyp hv hb hspec cur0
  | inPlace => exact c.ip_C3_patched hN map hmap hyp hv hb hspec cur0
  | dbl => exact c.db_C3_patched hN map hmap hv hb hspec cur0

/-- **C3, whole block, stock, on stock-legal inputs** (Memo #25 cadence `r·N`; `r` even for
  the order-2 and double-buffered drawings, whose annotated order is 2). -/
theorem reorder_C3_stock (d : Drawing) (hN : 2 ≤ N) (map : Equiv.Perm (Fin N))
    (hmap : c.map = map) (hv : c.v = .stock) (hyp : c.C3Hyp map d) (r : ℕ)
    (hr : map ^ r = 1) (h2r : d = .order2 ∨ d = .dbl → 2 ∣ r) (hL : StockLegal N r c.inp)
    (hb : ℕ → Bool) (hspec : HbSpec c.inp hb) (cur0 : Fin N → Fin ni → β) :
    ∀ t w, (crun hb (CS.init cur0) c.inp t).expected map (c.inp t) (hb t) = some w →
      c.valid d (t + c.D d) = true ∧ ∀ l, c.dout (fun _ => c.map) d l (t + c.D d) = w l := by
  cases d with
  | order1 =>
    simp only [C3Hyp] at hyp; subst hyp
    exact c.o1_C3 hb cur0
  | order2 => exact c.o2_C3_stock hN map hmap hyp hv r (h2r (Or.inl rfl)) hL hb hspec cur0
  | inPlace => exact c.ip_C3_stock hN map hmap hyp hv r hr hL hb hspec cur0
  | dbl => exact c.db_C3_stock hN map hmap hv r (h2r (Or.inr rfl)) hL hb hspec cur0

/-- **T1 (E1 in Lean): stock and patched have identical `valid` and `sync_out`**, every
  drawing, every input. -/
theorem T1 (d : Drawing) :
    ({ c with v := .stock } : Cfg N ni β).valid d = ({ c with v := .patched } : Cfg N ni β).valid d ∧
    ({ c with v := .stock } : Cfg N ni β).syncOutPort d =
      ({ c with v := .patched } : Cfg N ni β).syncOutPort d := by
  constructor
  · cases d <;> rfl
  · cases d <;> simp only [syncOutPort, ipSyncOut, o2SyncOut, dbSyncOut, o1SyncOut] <;>
      rw [Cfg.syncOut_variant c .stock, Cfg.syncOut_variant c .patched] <;> rfl

/-- C3.2: `valid` is `en` delayed by `D`, for every drawing (and low during fill). -/
theorem valid_eq (d : Drawing) (s : ℕ) :
    c.valid d s = (decide (c.D d ≤ s) && c.en (s - c.D d)) := by
  have key : ∀ (a b : ℕ), dly a false (dly b false c.en) s =
      (decide (b + a ≤ s) && c.en (s - (b + a))) := by
    intro a b
    rw [dly_dly]
    by_cases h : a + b ≤ s
    · rw [dly_of_le _ _ h]; simp [show b + a ≤ s by omega]; congr 1; omega
    · rw [dly_of_lt _ _ (by omega)]; simp; omega
  cases d
  · exact key _ _
  · exact key _ _
  · exact key _ _
  · show dly _ false (dly _ false c.en) s = _
    rw [key]; unfold D dbD csp
    rw [show c.dbP + (c.bl + 2 + c.fl) = c.dbP + (c.bl + c.fl) + 2 by omega]

/-- **The exact latency domain of the in-place drawing** (single lane of naturals; old-data
  collisions as UG573 READ_FIRST specifies): C3 holds for every input stream iff
  `N ≥ 2·map_latency + 3`, whenever the `current_map` power-up contents differ from `map`
  (true for the generator's contents `genCm0`, which are not a permutation when `N ≥ 4`, and
  for the identity whenever `map ≠ 1`).  Sufficiency holds for every collision behaviour,
  power-up content, lane count and data type: `ip_C3_patched`. -/
theorem inplace_domain (hN : 2 ≤ N) (map : Equiv.Perm (Fin N)) (c : Cfg N 1 ℕ)
    (hcm : ∃ j, c.cm0 j ≠ map j) (hmap : c.map = map) (hv : c.v = .patched)
    (hcr : ∀ t o, c.cr t o = o) :
    (∀ inp : ℕ → Inp (Fin 1 → ℕ), ∀ hb, HbSpec inp hb → ∀ cur0 t w,
      (crun hb (CS.init cur0) inp t).expected map (inp t) (hb t) = some w →
        ({ c with inp := inp } : Cfg N 1 ℕ).ipValid (t + c.ipD) = true ∧
          ∀ l, ({ c with inp := inp } : Cfg N 1 ℕ).ipDout l (t + c.ipD) = w l) ↔
      2 * c.ml + 3 ≤ N := by
  constructor
  · intro hall
    by_contra hK
    obtain ⟨j, hj⟩ := hcm
    have hz := ({ c with inp := hzInp } : Cfg N 1 ℕ).hazard hN rfl map (by simp; omega)
      (fun _ => hcr) j hj (fun _ _ => 0)
    have hspec : HbSpec hzInp (fun _ => false) := by
      intro t hs; simp [hzInp] at hs
    have := hall hzInp (fun _ => false) hspec (fun _ _ => 0) (N + j) _ hz.1
    have h2 := this.2 0
    rw [show ({ c with inp := hzInp } : Cfg N 1 ℕ).ipD = c.ipD from rfl] at hz
    exact hz.2.2 h2
  · intro hK inp hb hspec cur0 t w hw
    exact ({ c with inp := inp } : Cfg N 1 ℕ).ip_C3_patched hN map hmap hK hv hb hspec cur0 t w hw

/-- The generator's `current_map` power-up contents are never a permutation for `N ≥ 4`, so
  `inplace_domain` applies to every map the in-place drawing is generated for. -/
theorem genCm0_ne (hN : 4 ≤ N) (map : Equiv.Perm (Fin N)) : ∃ j, genCm0 N j ≠ map j := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h1 := h ⟨N - 1, by omega⟩
  have h2 := h ⟨N - 2, by omega⟩
  have : genCm0 N ⟨N - 1, by omega⟩ = genCm0 N ⟨N - 2, by omega⟩ := by
    unfold genCm0; ext; simp only; omega
  rw [h1, h2] at this
  have := congrArg Fin.val (map.injective this)
  simp at this; omega

end Cfg
end HW
end Reorder
