import CasperLean.Blocks.DelayTreeProofs

namespace Casper.Blocks.DelayTree
open Casper.HW

/-- Complete exact-name specialization: independent initialization classification plus
generated-graph, cleanup, and whole-interface execution contracts on success.
The only inputs are the resolved parameter values; there is no child contract
or implementation/specification equality among the hypotheses. -/
theorem full_partition (p : Params) :
    Resolution p (resolve p) ∧
      ∀ s, resolve p = .ok s →
        s.Valid ∧ generate p = .ok (drawing s true) ∧
          (drawing s true).clean = drawing s true ∧
          ∀ x T, execute s true x T = contract s x T := by
  exact ⟨resolve_partition p, fun s h => generate_complete p s h⟩

theorem presence (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    (sample s rt x T r t).isSome = true ↔ PresentWindow x s.latency t := by
  rw [sample_cascade s rt hs x T r t hr ht]
  exact cascade_isSome_iff zeroTV zeroTV_idempotent s.latency x t

theorem missing (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    sample s rt x T r t = none ↔
      ∃ k, t-s.latency ≤ k ∧ k ≤ t ∧ x k = none := by
  rw [sample_cascade s rt hs x T r t hr ht]
  exact cascade_none_iff zeroTV zeroTV_idempotent s.latency x t

/-- Every input is delivered after the exact latency when the next latency
clocks supply present data. No output existence or downstream fairness is assumed. -/
theorem delivery (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r k : ℕ) (hr : r < s.fanout)
    (ht : k+s.latency ≤ T) (service : ∀ j, k ≤ j → j ≤ k+s.latency → (x j).isSome = true) :
    sample s rt x T r (k+s.latency) = x k := by
  rw [sample_cascade s rt hs x T r (k+s.latency) hr ht]
  apply cascade_delivery zeroTV zeroTV_idempotent
  intro j hj hj'
  apply service j (by omega) hj'

theorem progress (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r k : ℕ) (v : TV) (hr : r < s.fanout)
    (ht : k+s.latency ≤ T) (hx : x k = some v)
    (service : ∀ j, k ≤ j → j ≤ k+s.latency → (x j).isSome = true) :
    ∃ t ≤ T, t = k+s.latency ∧ sample s rt x T r t = some v := by
  exact ⟨k+s.latency, ht, rfl, (delivery s rt hs x T r k hr ht service).trans hx⟩

theorem total_value (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    sample s rt (fun k => some (x k)) T r t =
      some (if s.latency ≤ t then x (t-s.latency) else zeroTV (x 0)) := by
  rw [sample_cascade s rt hs (fun k => some (x k)) T r t hr ht]
  exact cascade_total zeroTV zeroTV_idempotent s.latency x t

/-- Both numerical payload and every metadata field travel unchanged. The
decoded signed/fixed-point value therefore has exactly zero arithmetic error. -/
theorem numerical (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → TV) (T r k : ℕ) (hr : r < s.fanout) (ht : k+s.latency ≤ T) :
    (sample s rt (fun j => some (x j)) T r (k+s.latency)).map (fun v => (v.ty, v.bits, v.val)) =
      some ((x k).ty, (x k).bits, (x k).val) := by
  rw [total_value s rt hs x T r (k+s.latency) hr ht]
  simp

theorem canonical_bits (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → TV) (fit : ∀ k, (x k).bits < 2^(x k).ty.w)
    (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    ∃ v, sample s rt (fun k => some (x k)) T r t = some v ∧ v.bits < 2^v.ty.w := by
  rw [total_value s rt hs x T r t hr ht]
  split_ifs
  · exact ⟨_,rfl,fit _⟩
  · exact ⟨_,rfl,by simp [zeroTV]⟩

theorem output_value_cases (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (v : TV) (hr : r < s.fanout)
    (ht : t ≤ T) (hv : sample s rt x T r t = some v) :
    (s.latency ≤ t ∧ x (t-s.latency) = some v) ∨
      (t < s.latency ∧ ∃ a, x 0 = some a ∧ v = zeroTV a) := by
  classical
  rw [sample_contract s rt hs x T r t hr ht] at hv
  unfold historySpec at hv
  split_ifs at hv with hw hd
  · exact Or.inl ⟨hd,hv⟩
  · apply Or.inr
    refine ⟨by omega,?_⟩
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨a,ha,he.symm⟩

/-- Canonical words stay canonical even for arbitrary missing-data histories,
changing metadata and width zero. No saturation/wrap operation is inserted. -/
theorem optional_canonical_bits (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (fit : ∀ k v, x k = some v → v.bits < 2^v.ty.w)
    (T r t : ℕ) (v : TV) (hr : r < s.fanout) (ht : t ≤ T)
    (hv : sample s rt x T r t = some v) : v.bits < 2^v.ty.w := by
  rcases output_value_cases s rt hs x T r t v hr ht hv with ⟨_,hx⟩ | ⟨_,a,ha,rfl⟩
  · exact fit _ _ hx
  · simp [zeroTV]

/-- A shadow input carries each source clock as a canonical tag. It is run by
the SAME generated netlist/evaluator. Presence tracks the real data, so equal
payloads cannot hide event identity. Tags are proof instrumentation, not ports. -/
def tagInput (x : ℕ → Option TV) (k : ℕ) : Option TV :=
  (x k).map fun _ => ⟨{ w := k+1 }, k⟩

@[simp] theorem tagInput_presence (x : ℕ → Option TV) (k : ℕ) :
    (tagInput x k).isSome = (x k).isSome := by simp [tagInput]

theorem tagInput_window (x : ℕ → Option TV) (d t : ℕ) :
    PresentWindow (tagInput x) d t ↔ PresentWindow x d t := by simp [PresentWindow]

theorem tagInput_fits (x : ℕ → Option TV) (k : ℕ) (v : TV)
    (h : tagInput x k = some v) : v.bits < 2^v.ty.w := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (Nat.lt_succ_self k).trans (Nat.lt_two_pow_self (n := k+1))

theorem tagged_refinement (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T) :
    (sample s rt (tagInput x) T r t).isSome = (sample s rt x T r t).isSome := by
  have h := (presence s rt hs (tagInput x) T r t hr ht).trans
    ((tagInput_window x s.latency t).trans (presence s rt hs x T r t hr ht).symm)
  cases ha : (sample s rt (tagInput x) T r t).isSome <;>
    cases hb : (sample s rt x T r t).isSome <;> simp_all

/-- A mature output has exactly source clock t-latency, independently of its
payload; both equations are for actual finite executions of the generated netlist. -/
theorem tagged_origin (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → Option TV) (T r t : ℕ) (hr : r < s.fanout) (ht : t ≤ T)
    (hm : s.latency ≤ t) (service : PresentWindow x s.latency t) :
    sample s rt x T r t = x (t-s.latency) ∧
      sample s rt (tagInput x) T r t = some ⟨{ w := t-s.latency+1 }, t-s.latency⟩ := by
  have hs' : PresentWindow (tagInput x) s.latency t := (tagInput_window _ _ _).mpr service
  constructor
  · rw [sample_contract s rt hs x T r t hr ht]
    simp [historySpec, service, hm]
  · rw [sample_contract s rt hs (tagInput x) T r t hr ht]
    simp only [historySpec, hs', hm, ↓reduceIte]
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp
      (service (t-s.latency) (by omega) (by omega))
    simp [tagInput,hv]

theorem tagged_delivery_iff (s : Shape) (rt : Bool) (hs : s.Valid)
    (x : ℕ → TV) (T r t k : ℕ) (hr : r < s.fanout) (ht : t ≤ T) (hm : s.latency ≤ t) :
    (sample s rt (tagInput (fun j => some (x j))) T r t).map TV.bits = some k ↔
      t = k+s.latency := by
  rw [(tagged_origin s rt hs (fun j => some (x j)) T r t hr ht hm (by intro j _ _; rfl)).2]
  simp only [Option.map_some, Option.some.injEq]
  omega

theorem identity_order (s : Shape) (i j : ℕ) :
    (i+s.latency = j+s.latency ↔ i=j) ∧
      (i+s.latency < j+s.latency ↔ i<j) := by omega

/-- Every successful configuration has productive nonzero operation at every
positive width and on every lane, with startup distinguishable from delivery. -/
theorem useful_operation (p : Params) (s : Shape) (h : resolve p = .ok s)
    (rt : Bool) (w : ℕ) (hw : 0 < w) :
    ∃ x : ℕ → TV,
      (∀ k, (x k).bits < 2^(x k).ty.w) ∧
      (∀ r < s.fanout, sample s rt (fun k => some (x k)) s.latency r 0 = some ⟨{w:=w},0⟩) ∧
      (∀ k r, r < s.fanout → sample s rt (fun j => some (x j)) (k+s.latency) r
        (k+s.latency) = some ⟨{w:=w},1⟩) := by
  let x : ℕ → TV := fun _ => ⟨{w:=w},1⟩
  have hs := resolve_valid h
  refine ⟨x,?_,?_,?_⟩
  · intro k
    change 1 < 2^w
    exact Nat.one_lt_two_pow (by omega)
  · intro r hr
    rw [total_value s rt hs x s.latency r 0 hr (by omega)]
    have hp : 0 < s.latency := by simp [Shape.latency]
    simp [show ¬s.latency ≤ 0 by omega, x, zeroTV]
  · intro k r hr
    rw [total_value s rt hs x (k+s.latency) r (k+s.latency) hr le_rfl]
    simp [x]

/-- Width-zero is also a legal formal payload domain, with productive present
zero words; the block neither rejects it nor invents a nonzero canonical word. -/
theorem zero_width_productive (s : Shape) (rt : Bool) (hs : s.Valid) (T r t : ℕ)
    (hr : r < s.fanout) (ht : t ≤ T) :
    sample s rt (fun _ => some ⟨{w:=0},0⟩) T r t = some ⟨{w:=0},0⟩ := by
  rw [total_value s rt hs (fun _ => ⟨{w:=0},0⟩) T r t hr ht]
  split_ifs <;> rfl

/-- A finite input that ends before the current clock cannot be drained by
inventing absent service samples. This is the repository's optional convention. -/
theorem short_array_absent (s : Shape) (rt : Bool) (hs : s.Valid)
    (ins : Array (Array (Option TV))) (T r t : ℕ)
    (hr : r < s.fanout) (ht : t ≤ T) (hmissing : fromArray ins t = none) :
    sample s rt (fromArray ins) T r t = none := by
  apply (missing s rt hs (fromArray ins) T r t hr ht).mpr
  exact ⟨t,by omega,le_rfl,hmissing⟩

/-- Actual default execution distinguishes the root-register latency from a
one-register fanout. This is kernel reduction of the generated circuit. -/
theorem default_latency_witness :
    sample ⟨2,2,1⟩ true (fun _ => some ⟨{w:=1},1⟩) 2 0 1 = some ⟨{w:=1},0⟩ ∧
    sample ⟨2,2,1⟩ true (fun _ => some ⟨{w:=1},1⟩) 2 0 2 = some ⟨{w:=1},1⟩ := by decide

/-- A hole at clock 2 suppresses clocks 2,3,4. At clock 5 the exact finite
window is present again. A simple unguarded shift would disagree at clock 2. -/
theorem missing_window_witness :
    let x : ℕ → Option TV := fun t => if t=2 then none else some ⟨{w:=1},1⟩
    sample ⟨2,2,1⟩ true x 5 0 2 = none ∧
    sample ⟨2,2,1⟩ true x 5 0 3 = none ∧
    sample ⟨2,2,1⟩ true x 5 0 4 = none ∧
    sample ⟨2,2,1⟩ true x 5 0 5 = some ⟨{w:=1},1⟩ := by decide

/-- Equal payloads have different contributing identities at consecutive mature
clocks, and both public lanes reproduce the same intended source event. -/
theorem equal_payload_identity_witness :
    let x : ℕ → Option TV := fun _ => some ⟨{w:=1},1⟩
    (sample ⟨2,2,1⟩ true (tagInput x) 3 0 2).map TV.bits = some 0 ∧
    (sample ⟨2,2,1⟩ true (tagInput x) 3 0 3).map TV.bits = some 1 ∧
    (sample ⟨2,2,1⟩ true (tagInput x) 3 1 3).map TV.bits = some 1 := by decide

end Casper.Blocks.DelayTree
