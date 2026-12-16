/- Reassemble actual represented AO bits and connect all three public output
words to retained-source data/side functions, on every startup/settled clock. -/
import CasperLean.Migration.M2025a.TwiddleSourceEquality

namespace Casper.Migration.M2025a.TwiddleSource
open Casper.Fixed Casper.Blocks Casper.FFT Casper.HW
open Casper.Migration.M2025a SignedProduct ProductComposition TwiddleArithmetic
open TwiddleSourceAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem sum_bits (word width : Nat) :
    ((List.range width).map fun bit => bitAt word bit*2^bit).sum=word%2^width := by
  induction width with
  | zero => simp only [List.range_zero,List.map_nil,List.sum_nil,Nat.pow_zero]; exact (Nat.mod_one word).symm
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,ih,pow_succ]
    have hd := Nat.mod_add_div (word%(2^n*2)) (2^n)
    rw [Nat.mod_mod_of_dvd word (show 2^n ∣ 2^n*2 from ⟨2,rfl⟩),
      Nat.mod_mul_right_div_self] at hd
    simpa [bitAt,Nat.mul_comm] using hd

/-- This word is reconstructed from the actual represented public AO bit runs;
it is not an input or an assumed delayed source word. -/
def publicAo (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool) (t : Nat) : Nat :=
  ((List.range 36).map fun bit => if h : bit<36 then
    PublicSideband.run a sync rise t ⟨bit,by omega⟩*2^bit else 0).sum

theorem ao_after (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : 10≤t) : publicAo a sync rise t=(a (t-10)).val := by
  have he : ((List.range 36).map fun bit => if h : bit<36 then
      PublicSideband.run a sync rise t ⟨bit,by omega⟩*2^bit else 0) =
      (List.range 36).map (fun bit => bitAt (a (t-10)).val bit*2^bit) := by
    apply List.map_congr_left
    intro bit hb
    have hi : bit<36 := List.mem_range.mp hb
    simp only [dite_eq_left hi,PublicSideband.ao_after a sync rise clock0 t ht ⟨bit,hi⟩]
  unfold publicAo
  rw [he,sum_bits,Nat.mod_eq_of_lt (a (t-10)).isLt]

theorem ao_startup (a : Nat → Fin (2^36)) (sync : Nat → Bool) (rise : Nat → Nat → Bool)
    (clock0 : ∀ t, rise 0 t=true) (t : Nat) (ht : t<10) : publicAo a sync rise t=0 := by
  simp [publicAo,PublicSideband.startup a sync rise clock0 t ht]

def sourceSide (a : Nat → Fin (2^36)) (sync : Nat → Bool) (t : Nat) : Nat :=
  delayed (tgTableLatency fftBiplexEightResolvedTwiddleP) 0
    (fftBiplexEightResolvedSide (typed a) sync) t

theorem source_latency : tgTableLatency fftBiplexEightResolvedTwiddleP=10 := by decide +kernel

theorem side_payload (a : Nat → Fin (2^36)) (sync : Nat → Bool) (t : Nat) :
    fftBiplexEightResolvedSide (typed a) sync t=(PublicSideband.payload (a t) (sync t)).val := by
  change Casper.concat [((syncTV (sync t)).bits,1),((a t).val,36)]=_
  cases sync t <;> rfl

theorem payload_fields (a : Fin (2^36)) (sync : Bool) :
    Casper.field [1,36] (PublicSideband.payload a sync).val 0=sync.toNat ∧
    Casper.field [1,36] (PublicSideband.payload a sync).val 1=a.val := by
  have hf : Casper.Fits [(sync.toNat,1),(a.val,36)] := by
    intro pair hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · cases sync <;> decide +kernel
    · exact a.isLt
  constructor
  · simpa [PublicSideband.payload] using Casper.field_concat _ hf 0 (by simp)
  · simpa [PublicSideband.payload] using Casper.field_concat _ hf 1 (by simp)

theorem side_fields (a : Nat → Fin (2^36)) (sync : Nat → Bool) (t : Nat) :
    Casper.field [1,36] (sourceSide a sync t) 0=(if 10≤t then (sync (t-10)).toNat else 0) ∧
    Casper.field [1,36] (sourceSide a sync t) 1=(if 10≤t then (a (t-10)).val else 0) := by
  unfold sourceSide
  rw [source_latency]
  by_cases ht : 10≤t
  · rw [delayed_of_le _ _ ht,side_payload]
    simpa only [ite_eq_left ht] using payload_fields (a (t-10)) (sync (t-10))
  · simp [delayed,ht,Casper.field]

/-- Complete selected represented public word interface directly against the
retained resolved source functions, for arbitrary typed A/B and sync histories.
All startup clocks are included; continuous clock/global CE high stay explicit.
HDL/frontend/extractor and primitive/vendor interpretations remain external. -/
theorem all_ports_source (sync ce : Nat → Bool) (a b : Nat → Fin (2^36))
    (rise : Nat → Nat → Bool) (clock0 : ∀ t, rise 0 t=true) (ceHigh : ∀ t, ce t=true) (t : Nat) :
    TwiddleCounter.publicBwo sync ce b rise clock0 t =
      (fftBiplexEightResolvedTwiddleOutput (typed b) sync t).bits ∧
    publicAo a sync rise t=Casper.field [1,36] (sourceSide a sync t) 1 ∧
    PublicSideband.run a sync rise t ⟨36,by decide⟩=Casper.field [1,36] (sourceSide a sync t) 0 := by
  refine ⟨bwo_source sync ce b rise clock0 ceHigh t,?_,?_⟩
  · rw [(side_fields a sync t).2]
    split
    · rename_i ht; exact ao_after a sync rise clock0 t ht
    · rename_i ht; exact ao_startup a sync rise clock0 t (by omega)
  · rw [(side_fields a sync t).1]
    split
    · rename_i ht; exact PublicSideband.sync_after a sync rise clock0 t ht
    · rename_i ht
      rw [PublicSideband.startup a sync rise clock0 t (by omega)]

-- Finite semantic controls distinguish source packing, quantization, saturation,
-- and the first output clock. They are controls, never premises of equality.
def controlCoefficient : Nat := 34359476224 -- packed(real=131071,imaginary=0)
def controlB : Nat → Fin (2^36) := fun _ => ⟨262144,by decide⟩ -- packed(real=1,imaginary=0)
def controlA : Nat → Fin (2^36) := fun _ => ⟨74565,by decide⟩
def quiet : Nat → Bool := fun _ => false

theorem rounding_packing_controls :
    (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .saturate controlCoefficient 262144).bits=524288 ∧
    (biplexTableNow fftBiplexEightResolvedTwiddleP .truncate .saturate controlCoefficient 262144).bits=0 ∧
    (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .saturate 131071 262144).bits=1 := by decide +kernel

theorem saturation_control :
    (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .saturate 34359869440 34359869440).bits=262143 ∧
    (biplexTableNow fftBiplexEightResolvedTwiddleP .roundInf .wrap 34359869440 34359869440).bits=262144 := by decide +kernel

theorem first_output_clock_control :
    (fftBiplexEightResolvedTwiddleOutput (typed controlB) quiet 9).bits=0 ∧
    (fftBiplexEightResolvedTwiddleOutput (typed controlB) quiet 10).bits=524288 := by decide +kernel

theorem side_packing_control :
    sourceSide controlA (fun _ => true) 9=0 ∧
    sourceSide controlA (fun _ => true) 10=68719551301 ∧
    Casper.field [1,36] (sourceSide controlA (fun _ => true) 10) 0=1 ∧
    Casper.field [1,36] (sourceSide controlA (fun _ => true) 10) 1=74565 := by decide +kernel

#print axioms rounding_packing_controls
#print axioms saturation_control
#print axioms first_output_clock_control
#print axioms side_packing_control
#print axioms sum_bits
#print axioms ao_after
#print axioms side_payload
#print axioms side_fields
#print axioms all_ports_source
end Casper.Migration.M2025a.TwiddleSource
