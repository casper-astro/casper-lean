import CasperLean.Candidates

namespace Casper.BusAccumulator.Client

example : Casper.BusAccumulator.resolve Casper.BusAccumulator.libraryDefault =
    .ok (Casper.BusAccumulator.emptyConfig Casper.BusAccumulator.libraryDefault) :=
  Casper.BusAccumulator.library_default_empty

example (c : Config) : requestedEnablePort c = compactEnablePort c :=
  enable_port_agrees c

example (r : RawConfig) (c : Config) (h : resolve r = .ok c) :
    resolve {r with reset := false, enable := true} = .ok {c with reset := false, enable := true} :=
  all_control_variants r c h false true

example (r : RawConfig) (c : Config) (h : resolve r = .ok c)
    (i : Fin c.lanes.length) (he : c.enable = true) :
    Edge.mk .enableSplit (controlOwner c i.val + 1) (.accumulator i.val)
      (if c.reset then 3 else 2) ∈ generatedWires c :=
  (resolved_enable_route r c h i he).2.2

example (r : RawConfig) (c : Config) (hn : r.nBitsIn.isEmpty = false)
    (hs : resolve r = .ok c) :
    c.logicalCount = max (max r.nBitsIn.values.length r.binPtIn.values.length)
      r.typeIn.values.length ∧ c.lanes.length = sourcePhysical r :=
  ⟨(resolved_source_lanes r c hn hs).1, (resolved_source_lanes r c hn hs).2.1⟩

example (hash : Hash27) (lib : Bool) (m : TypedMask) (d : Drawings)
    (i : Nat) (w : Int) (hn : (drawingConfig m).nBitsIn.isEmpty = false)
    (hv : preflight (drawingConfig m) = .ok ())
    (hm : sameState hash d.parent (parentKey m) = false)
    (hs : resolve (drawingConfig m) = .error (.vendorWidth i w)) :
    (runInitializer hash lib m d).2.child .join = d.child .join :=
  (vendor_width_failure hash lib m d i w hn hv hm hs).2.2.2.2.2

example (hash : Hash27) (a b : TypedMask) (h : a.classes ≠ b.classes) :
    sameState hash (saved hash false (parentKey a)) (parentKey b) = false :=
  class_change_misses hash a b h

example (xs : List Int) (n : Nat) :
    expandPattern true n (.column xs) = expandPattern true n (.row xs) :=
  column_row_pattern xs n true

example (c : Casper.BusAccumulator.Config) (history : List Casper.BusAccumulator.Frame) :
    Casper.BusAccumulator.output c (Casper.BusAccumulator.run c history) =
      Casper.BusAccumulator.publicContract c history :=
  Casper.BusAccumulator.complete_contract c history

example (c : Casper.BusAccumulator.Config) (history : List Casper.BusAccumulator.Frame)
    (i : Fin c.lanes.length) :
    (Casper.BusAccumulator.run c history).cells i =
      Casper.BusAccumulator.laneContract c i history :=
  Casper.BusAccumulator.all_histories_contract c history i

example (lane : Casper.BusAccumulator.Lane) (x y : Int)
    (h : Casper.BusAccumulator.normalize lane x = some y) :
    Casper.BusAccumulator.representable lane.kind lane.outputWidth y :=
  Casper.BusAccumulator.normalization_bounds lane x y h

example (c : Casper.BusAccumulator.Config) (a b : List Casper.BusAccumulator.Frame) :
    Casper.BusAccumulator.run c (a ++ b) =
      Casper.BusAccumulator.runFrom c (Casper.BusAccumulator.run c a) b :=
  Casper.BusAccumulator.prefix_consistency c a b

example (c : Casper.BusAccumulator.Config) (i : Fin c.lanes.length)
    (history : List Casper.BusAccumulator.Frame) (start : Nat) :
    (Casper.BusAccumulator.selectedEvents c i start history).length =
      Casper.BusAccumulator.serviceCount c i.val history :=
  Casper.BusAccumulator.no_lost_or_duplicate_service c i history start

example (c : Casper.BusAccumulator.Config) (history : List Casper.BusAccumulator.Frame) :
    Casper.BusAccumulator.routedOutput c (Casper.BusAccumulator.routedRun c history) =
      Casper.BusAccumulator.publicContract c history :=
  Casper.BusAccumulator.routed_output_complete_contract c history

example (c : Casper.BusAccumulator.Config) (widths : Casper.BusAccumulator.BusWidths)
    (history : List Casper.BusAccumulator.Frame) (h : Casper.BusAccumulator.WidthsLegal c widths) :
    Casper.BusAccumulator.runInterface c widths history =
      .ok (Casper.BusAccumulator.publicContract c
        (Casper.BusAccumulator.alignHistory c widths history)) :=
  Casper.BusAccumulator.interface_complete_contract c widths history h

end Casper.BusAccumulator.Client
