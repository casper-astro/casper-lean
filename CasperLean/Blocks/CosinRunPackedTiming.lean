/- ROM-faithful startup and settled lookup timing for the packed full-cycle cosin. -/
import CasperLean.Blocks.CosinRunPackedValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csp_d2u_lt (n bp : ℕ) (x : Float) : d2u n bp x<2^n := by
  exact toBits_lt _ _

/-- Selecting a packed ROM component returns the actual generated, rounded/saturated Float word. -/
theorem cosinRunPackedComponent_rom (p : CosinP) (q a : ℕ) (hq : q<2) :
    cosinRunPackedComponent p q (cosinRomWord p p.tableBits a) =
      d2u p.nBits p.binPt (genVal (if q=0 then p.output0 else p.output1) p.phase p.tableBits a) := by
  have hr := csp_d2u_lt p.nBits p.binPt (genVal p.output0 p.phase p.tableBits a)
  have hi := csp_d2u_lt p.nBits p.binPt (genVal p.output1 p.phase p.tableBits a)
  interval_cases q
  · simp only [cosinRunPackedComponent,ite_true,cosinRomWord]
    rw [Nat.mul_comm (d2u p.nBits p.binPt (genVal p.output0 p.phase p.tableBits a)) (2^p.nBits),
      Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hi,add_zero,Nat.mod_eq_of_lt hr]
  · simp [cosinRunPackedComponent,cosinRomWord,Nat.add_mod,Nat.mod_eq_of_lt hi]

/-- After total latency, lookup uses precisely the earlier masked theta address. -/
theorem cosinRunPackedData_after (p : CosinP) (theta : ℕ → ℕ) (q t : ℕ)
    (hq : q<2) (ht : cosinLatency p≤t) :
    cosinRunPackedData p theta q t = d2u p.nBits p.binPt
      (genVal (if q=0 then p.output0 else p.output1) p.phase p.tableBits
        (theta (t-cosinLatency p) % 2^p.tableBits)) := by
  have hpost : p.negLatency+p.muxLatency≤t := by unfold cosinLatency at ht; omega
  have hbr : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by unfold cosinLatency at ht; omega
  have haddr : cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at ht; unfold cosinRunAddressLatency; omega
  have htime : t-(p.negLatency+p.muxLatency)-p.bramLatency-cosinRunAddressLatency p=t-cosinLatency p := by
    unfold cosinRunAddressLatency cosinLatency; omega
  simp only [cosinRunPackedData,delayed_of_le 0 _ hpost,cosinRunPackedWordTrace,
    delayed_of_le 0 _ hbr,delayed_of_le 0 _ haddr,htime]
  exact cosinRunPackedComponent_rom p q _ hq

/-- Initial zeros last through the ROM and output registers; address-pipeline fill is separate. -/
theorem cosinRunPackedData_startup (p : CosinP) (theta : ℕ → ℕ) (q t : ℕ)
    (ht : t<p.bramLatency+p.negLatency+p.muxLatency) : cosinRunPackedData p theta q t=0 := by
  by_cases hp : p.negLatency+p.muxLatency≤t
  · have hb : ¬p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
    simp [cosinRunPackedData,cosinRunPackedWordTrace,delayed,hp,hb,cosinRunPackedComponent]
  · simp [cosinRunPackedData,delayed,hp]

/-- Once the ROM and output registers fill but the address pipeline has not, the original
hardware/model returns table entry zero, which is generally not the zero word. -/
theorem cosinRunPackedData_entry_zero (p : CosinP) (theta : ℕ → ℕ) (q t : ℕ) (hq : q<2)
    (hlo : p.bramLatency+p.negLatency+p.muxLatency≤t) (hhi : t<cosinLatency p) :
    cosinRunPackedData p theta q t = d2u p.nBits p.binPt
      (genVal (if q=0 then p.output0 else p.output1) p.phase p.tableBits 0) := by
  have hp : p.negLatency+p.muxLatency≤t := by omega
  have hb : p.bramLatency≤t-(p.negLatency+p.muxLatency) := by omega
  have ha : ¬cosinRunAddressLatency p≤t-(p.negLatency+p.muxLatency)-p.bramLatency := by
    unfold cosinLatency at hhi; unfold cosinRunAddressLatency; omega
  simp only [cosinRunPackedData,delayed_of_le 0 _ hp,cosinRunPackedWordTrace,delayed_of_le 0 _ hb]
  rw [show delayed (cosinRunAddressLatency p) 0 (fun s => theta s%2^p.tableBits)
    (t-(p.negLatency+p.muxLatency)-p.bramLatency)=0 by simp [delayed,ha]]
  exact cosinRunPackedComponent_rom p q 0 hq

theorem cosinRunPackedData_fitted (p : CosinP) (theta : ℕ → ℕ) (q t : ℕ) :
    cosinRunPackedData p theta q t<2^p.nBits := by
  unfold cosinRunPackedData delayed
  split_ifs
  · unfold cosinRunPackedComponent
    split_ifs <;> exact Nat.mod_lt _ (by positivity)
  · positivity

end Casper.Blocks
