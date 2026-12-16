import CasperLean.Candidates

namespace AdcSimPublicClient

open Casper.Blocks.AdcSim

example (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count : Nat) :
    PublicContract width pairs layout input fill thresholds count
      (execute width pairs layout input fill thresholds count) :=
  (family_contract width pairs positive widthPositive layout supported input fill thresholds count).2.2

example (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) (row : Nat) :
    FrameContract width pairs layout input thresholds row
      (executeFrame width pairs layout input thresholds row) :=
  (frame_contract width pairs positive widthPositive layout supported input thresholds row).2.2

example : Numeric.codeExec 8 .double (.finite (1 / 256)) = .finite 129 :=
  Numeric.quantized_code_witnesses.1

example :
    (executeFrame 10 1 (.allElements 1) (fun _ _ => .finite 0) (exactThresholds 10) 0).overflow 0 = some 0 :=
  configured_width_preserved

example (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload) (event : Nat) :
    ∃ lane, lane < n ∧
      ((Trace.run width n input fill (event + 1)).lanes lane).origin = some event := by
  obtain ⟨lane, bound, identity, _, _⟩ :=
    Trace.every_input_captured_once width n positive input fill event
  exact ⟨lane, bound, identity⟩

example (width : Int) (pairs rows channels : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (shape : Frame.compatible pairs rows channels layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) (first : Nat) :
    Frame.PublicContract width pairs layout input thresholds first rows channels
      (Frame.execute width pairs layout input thresholds first rows channels) :=
  (Frame.family_contract width pairs positive widthPositive rows channels layout shape input thresholds first).2.2

example :
    (Frame.execute 8 1 (.allElements 2) (fun _ _ => .finite 2) (exactThresholds 8) 0 2 1).overflow 0 = some 2 :=
  Frame.multirow_all_bad_witness.1

example (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (start count channels : Nat) (scalar : Nat → Bool)
    (shape : FrameChunks.compatible pairs channels start count layout scalar)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) :
    FrameChunks.PublicContract width pairs layout input thresholds start count channels scalar
      (FrameChunks.execute width pairs layout input thresholds start count channels scalar) :=
  (FrameChunks.family_contract width pairs positive widthPositive layout start count channels scalar shape input thresholds).2.2

example :
    (FrameChunks.execute 8 1 (.allElements 2) FrameChunks.irregularInput (exactThresholds 8)
      0 3 1 FrameChunks.irregularScalar).overflow 0 = some 1 :=
  FrameChunks.irregular_scalar_expansion_witness.1

example (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (format : Numeric.LaneFormat) (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (count lane : Nat) :
    DigitalDataContract width format (2 * pairs) input fill count lane
      ((executeSource width pairs layout input fill count).data width format lane) :=
  (digital_family_contract width pairs positive widthPositive layout supported format input fill count).2 lane

example (width : Int) (format : Numeric.LaneFormat) (raw : Number) (ordered : raw ≠ .nan) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (Numeric.adcRail width.toNat : Int) ∧
      Numeric.quantize width format raw = .finite code :=
  Numeric.code_in_adc_range width format raw ordered

example :
    ((executeFrame 8 1 (.allElements 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).data
      8 .double 0).value 0 = .finite 255 ∧
    (executeFrame 8 1 (.allElements 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).overflow 0 = some 1 :=
  raw_overflow_quantized_data_witness

example :
    (executeFrame 8 2 (.elementwise 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).overflow 0 = some 3 :=
  pair_bitmask_witness

example (raw : RawConfig) (odd : raw.nStreams % 2 = 1) (e c m : Bool) :
    Source.initializationDecision raw e c m = .streamError :=
  Source.odd_streams_rejected raw odd e c m

example (width : Int) (widthPositive : 0 < width) (laneType : FixedPoint.LaneType)
    (index : Int) (lo : laneType.lowerIndex ≤ index) (hi : index ≤ laneType.upperIndex) :
    ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
      fixedPointQuantize width laneType (.finite (FixedPoint.value laneType index)) = .finite code :=
  fixed_quantizer_integer width widthPositive laneType index lo hi

example (width : Int) (widthPositive : 0 < width) (pairs : Nat) (layout : Layout)
    (laneType : FixedPoint.LaneType) (indices fills : Nat → Nat → Int)
    (inputBounds : ∀ event position, laneType.lowerIndex ≤ indices event position ∧
      indices event position ≤ laneType.upperIndex)
    (fillBounds : ∀ lane position, laneType.lowerIndex ≤ fills lane position ∧
      fills lane position ≤ laneType.upperIndex)
    (count lane position : Nat) :
    ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
      (((executeSource width pairs layout (fixedPointInput width laneType indices)
        (fixedPointFill laneType fills) count).fixedData width laneType lane).value position) = .finite code :=
  fixed_data_integer width widthPositive pairs layout laneType indices fills inputBounds fillBounds
    (exactThresholds width) count lane position

end AdcSimPublicClient
