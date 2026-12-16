import CasperLean.Candidates

namespace CasperLean.Blocks.XauiClient
open CasperLean.Blocks.Xaui

example (c : Config) :
    (c.demux = .one ∧ dataBits c = 64 ∧ outOfBandBits c = 8) ∨
    (c.demux = .two ∧ dataBits c = 32 ∧ outOfBandBits c = 4) :=
  configuration_widths c

example (raw : Int) (h : raw ≤ 0) : decodeDemux raw = none :=
  negative_zero_demux raw h

example : modelEdges.mergeSort (fun a b => a.2 ≤ b.2) = sourceEdges :=
  graph_source_wiring

example (c : Config) (tick : Nat) (input : Inputs) :
    EventContract c tick input (runEvent c tick input) :=
  runEvent_contract c tick input

example (demux : Demux) (pathPrefix : String) :
    executeCallback demux pathPrefix sourceIncomingNames sourceOutgoingNames =
      sourceCallbackContract demux pathPrefix :=
  callback_source_complete demux pathPrefix

example (c : Config) (input : Nat → Inputs) (count : Nat) :
    ∀ result ∈ runPrefix c input count,
      result.tick < count ∧ EventContract c result.tick (input result.tick) result :=
  prefix_contract c input count

example (c : Config) (input : Nat → Inputs) (tick : Nat) :
    (runStream c input tick).publicOutput .rxValid ≠ some 1 :=
  no_receive_delivery c input tick

end CasperLean.Blocks.XauiClient
