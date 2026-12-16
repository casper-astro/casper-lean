import CasperLean.Blocks.MungeNetlistBridge

namespace Casper.Munge
open Casper.HW Source

def reverseNibbles (a : Arithmetic := .unsigned) (bp : Int := 0) : Circuit :=
  ⟨.split ⟨[4,4], [1,0], 2, 8, false⟩, a, bp⟩

/-- A concrete nonidentity witness distinguishes MSB/LSB order. -/
theorem reverse_witness :
    (reverseNibbles .unsigned 0).step (some ⟨{w := 8}, 163⟩) =
      some ⟨8, 58, .unsigned, 0⟩ := by decide

/-- Signed interpretation changes the numerical value but never the bits. -/
theorem signed_witness :
    (reverseNibbles .signed 2).step (some ⟨{w := 8}, 31⟩) =
      some ⟨8, 241, .signed, 2⟩ ∧
    (Word.mk 8 241 .signed 2).fixedValue = some (-15 / 4 : Rat) := by decide +kernel

/-- The third public arithmetic label is represented without an IEEE/vendor
    execution claim; exactly the same bit permutation is performed. -/
theorem floating_tag_witness :
    (reverseNibbles .floating 5).step (some ⟨{w := 8, arith := .signed, bp := -3}, 163⟩) =
      some ⟨8, 58, .floating, 5⟩ := by decide

/-- A single live field and selects from the actual input MSB. -/
theorem scalar_msb_witness :
    (Circuit.mk (.split ⟨[8], [0], 1, 8, false⟩) .unsigned 0).step
      (some ⟨{w := 12}, 2748⟩) = some ⟨8, 171, .unsigned, 0⟩ := by decide

/-- Wider-than-layout words use their actual MSB, not the low layout-width bits. -/
theorem wider_input_witness :
    (reverseNibbles .unsigned 0).step (some ⟨{w := 12}, 2748⟩) =
      some ⟨8, 186, .unsigned, 0⟩ := by decide

/-- Short words can supply a selected leading field, but not an out-of-range
    trailing field. No unselected-field failure is spuriously imposed. -/
theorem partial_width_witness :
    (Circuit.mk (.split ⟨[4,4], [0], 1, 4, false⟩) .unsigned 0).step
      (some ⟨{w := 5}, 30⟩) = some ⟨4, 15, .unsigned, 0⟩ ∧
    (reverseNibbles .unsigned 0).step (some ⟨{w := 5}, 30⟩) = none := by decide

/-- All public timings distinguish an immediate combinational result from a
    register, hold, startup zero, or invented validity signal. -/
theorem absence_and_zero_latency_witness :
    (reverseNibbles .unsigned 0).run
      (fun t => if t = 1 then some ⟨{w := 8}, 163⟩ else none) 2 =
      #[#[none, some ⟨8,58,.unsigned,0⟩, none]] := by decide +kernel

/-- Equal payloads do not merge two distinct source events. -/
theorem equal_payload_distinct_events :
    (reverseNibbles .unsigned 0).taggedStep (some (7, (⟨{w := 8}, 163⟩ : TV))) =
      some (7, ⟨8,58,.unsigned,0⟩) ∧
    (reverseNibbles .unsigned 0).taggedStep (some (9, (⟨{w := 8}, 163⟩ : TV))) =
      some (9, ⟨8,58,.unsigned,0⟩) := by decide

/-- Filtering two zeros preserves both distinct lane events and payloads. -/
theorem zero_filter_witness :
    full ⟨4, [0,8,0,8], [0,1,2,3], .unsigned, 0⟩ =
      .ok ⟨.split ⟨[8,8], [0,1], 2, 16, false⟩, .unsigned, 0⟩ ∧
    (Circuit.mk (.split ⟨[8,8], [0,1], 2, 16, false⟩) .unsigned 0).step
      (some ⟨{w := 16}, 258⟩) = some ⟨16,258,.unsigned,0⟩ ∧
    origins ⟨[8,8], [0,1], 2, 16, false⟩ 7 = [(7,0),(7,1)] := by decide

theorem scalar_reverse_witness :
    full ⟨2,[4],[1,0],.unsigned,0⟩ = .ok (reverseNibbles .unsigned 0) ∧
    full ⟨2,[8],[1],.unsigned,0⟩ = .ok ⟨.split ⟨[8,8],[1],1,8,false⟩,.unsigned,0⟩ ∧
    full ⟨2,[8],[0,0],.unsigned,0⟩ = .ok ⟨.split ⟨[8,8],[0,0],2,16,false⟩,.unsigned,0⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem repeated_payload :
    ((full ⟨1,[4],[0,0,0],.unsigned,0⟩).toOption.bind fun c =>
      c.step (some ⟨{w := 4},10⟩)) = some ⟨12,2730,.unsigned,0⟩ := by decide

theorem empty_join_witness :
    full ⟨2, [4,4], [], .unsigned, 0⟩ = .error .noSelection ∧
    full ⟨2, [8], [], .unsigned, 0⟩ = .error .noSelection ∧
    full ⟨1, [0], [0,0], .floating, 0⟩ = .error .noPositiveWidth := ⟨rfl,rfl,rfl⟩

/-- Negative divisions win over every invalid parameter and produce no ports. -/
theorem negative_empty_priority_witness :
    full ⟨-3, [-1,0], [-2,99], .floating, 1000⟩ =
      .ok ⟨.empty, .floating, 1000⟩ ∧
    (Circuit.mk .empty .floating 1000).run (fun _ => some ⟨{w := 8}, 1⟩) 3 = #[] := by decide

end Casper.Munge
