/- The exact, scoped bridge to the repository's existing optimized runner.
   The full-family contract itself is about Circuit.run, not recursive eval. -/
import CasperLean.Blocks.MungeProperties
import CasperLean.Blocks.MungeRunProofs
import CasperLean.Blocks.MungeOneRunProofs

namespace Casper.Munge
open Casper.HW Source

def positiveParams (widths order : List Nat) (a : Arithmetic) (bp : Int) : Params :=
  ⟨widths.length, widths.map Int.ofNat, order.map Int.ofNat, a, bp⟩

def positiveLayout (widths order : List Nat) : Layout :=
  ⟨widths, order, order.length, ((order.map fun q => widths.getD q 0).sum : Int), false⟩

theorem positive_generate (widths order : List Nat) (a : Arithmetic) (bp : Int)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length) (hne : order ≠ [])
    (hb : bp ≤ ((order.map fun q => widths.getD q 0).sum : Int))
    (hs : widths.length ≤ 1024) (hj : order.length ≤ 1024)
    (hi : widths.sum ≤ 9007199254740992)
    (hu : (order.map fun q => widths.getD q 0).sum ≤ 9007199254740992) :
    full (positiveParams widths order a bp) =
      .ok ⟨.split (positiveLayout widths order), a, bp⟩ := by
  have h := Source.positive_productive widths order a bp hn hw ho hne hb hs hj hi hu
  simpa [full, positiveParams, positiveLayout, Except.map] using congrArg
    (fun result => result.map (fun plan => (⟨plan, a, bp⟩ : Circuit))) h

theorem fieldValue_eq_field (widths : List Nat) (q : Nat) (v : TV)
    (hw : v.ty.w = widths.sum) :
    (fieldValue widths q v).bits = Casper.field widths v.bits q := by
  change v.bits / 2^(v.ty.w-offset widths q-widths.getD q 0) % 2^(widths.getD q 0) = _
  rw [hw]
  exact Casper.sliceMSB_eq_field widths v.bits q

theorem selectedWord_eq_mungeOutput (widths order : List Nat) (a : Arithmetic) (bp : Int)
    (v : TV) (hw : v.ty.w = widths.sum) :
    selectedWord (positiveLayout widths order) a bp v =
      tag a bp (Casper.Blocks.mungeOutput widths order a.carrier bp v.bits) := by
  simp only [selectedWord, positiveLayout, fieldValue_eq_field widths _ v hw]
  rfl

/-- Agreement with the EXISTING Netlist.sem/Netlist.run model on every positive
    explicit vector, valid nonempty selection, adequate bp, and width-matching
    current input. Other clocks and all input metadata/raw bits are unrestricted.
    For floating mode only the unsigned carrier bits are compared; the full API
    retains the floating format label separately. -/
theorem positive_netlist_bridge (widths order : List Nat) (a : Arithmetic) (bp : Int)
    (hn : 1 < widths.length) (hw : ∀ w ∈ widths, 0 < w)
    (ho : ∀ q ∈ order, q < widths.length) (hne : order ≠ [])
    (hb : bp ≤ ((order.map fun q => widths.getD q 0).sum : Int))
    (fuel T t : Nat) (ht : t ≤ T) (ins : Array (Array (Option TV)))
    (v : TV) (hwidth : v.ty.w = widths.sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (Circuit.mk (.split (positiveLayout widths order)) a bp).step (some v) =
      (((Netlist.sem fuel
        (Casper.Blocks.munge (Casper.Blocks.mungeParams widths order a.carrier bp)) ins T)[0]?.bind
          (·[t]?)).getD none).map (tag a bp) := by
  rw [step_contract ⟨.split (positiveLayout widths order), a, bp⟩ ho]
  change sampleSpec (.split (positiveLayout widths order)) a bp (some v) = _
  rw [split_presence_formula]
  have he := enough_total_width (positiveLayout widths order) v hwidth
  simp only [positiveLayout] at he ⊢
  rw [ite_eq_left (And.intro True.intro (And.intro hne he))]
  have hr := Casper.Blocks.munge_positive_sem_value widths order a.carrier bp hn hw ho
    hb (List.length_pos_iff.mpr hne) fuel T t ins v hwidth hx ht
  rw [hr]
  exact congrArg some
    (selectedWord_eq_mungeOutput widths order a bp v hwidth)

/-- The legacy one-division runner agrees with full-family bypass execution on
    its positive-width successful domain, including missing samples. No claim
    identifies recursive eval with run outside a proved bridge. -/
theorem bypass_netlist_bridge (w : Nat) (a : Arithmetic) (bp : Int)
    (hw : 0 < w) (hb : bp ≤ w) (fuel T t : Nat) (ht : t ≤ T)
    (ins : Array (Array (Option TV))) :
    (Circuit.mk (.bypass w) a bp).step ((ins[0]?.bind (·[t]?)).getD none) =
      (((Netlist.sem fuel (Casper.Blocks.munge ⟨1, [(w : Int)], [0], a.carrier, bp⟩) ins T)[0]?.bind
        (·[t]?)).getD none).map (tag a bp) := by
  rw [Casper.Blocks.munge_one_sem_sample w a.carrier bp hw hb fuel ins T t ht]
  cases (ins[0]?.bind (·[t]?)).getD none <;>
    simp [Circuit.step, output_primitive_contract, Casper.Blocks.mungeOneValue, tag]

end Casper.Munge
