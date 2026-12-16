import CasperLean.Blocks.AdcSimTrace

/-!
Execution bridge for complete multirow frames. One resolved frame contains
`rows * n` contiguous input rows and therefore `rows` selected rows per public
lane. Payload coordinates remain channels within each selected row. This
module does not collapse the frame into one event or run the overflow Sum
separately for each output row.
-/
namespace Casper.Blocks.AdcSim.FrameTrace

/-- Splitting a contiguous input interval preserves the downsampler's absolute
phase. This statement concerns row deletion; a downstream dimensional Sum is
still executed on the complete resolved output frame. -/
theorem frame_interval_append (width : Int) (n lane : Nat)
    (input : Nat → Trace.Payload) (start left right : Nat) :
    Trace.frame width n lane input start (left + right) =
      Trace.frame width n lane input start left ++
        Trace.frame width n lane input (start + left) right := by
  unfold Trace.frame
  rw [List.range_add, List.map_append, Trace.frame_composition]
  simp [List.map_map, Function.comp_def, Nat.add_assoc]

/-- Recursive deletion on an entire aligned frame equals its ordered selected
rows. The row count is arbitrary, including zero, and the first group need not
be zero. This equality retains each row's distinct source event identity. -/
theorem aligned_rows_bridge (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows lane : Nat) :
    Trace.frame width n lane input (first * n) (rows * n) =
      (List.range rows).map (fun row =>
        Trace.frameRow width n input (first + row) lane) := by
  induction rows with
  | zero => simp [Trace.frame, Trace.frameRows]
  | succ rows ih =>
      calc
        Trace.frame width n lane input (first * n) ((rows + 1) * n) =
            Trace.frame width n lane input (first * n) (rows * n) ++
              Trace.frame width n lane input ((first + rows) * n) n := by
          rw [Nat.succ_mul, frame_interval_append, Nat.add_mul]
        _ = (List.range rows).map (fun row =>
              Trace.frameRow width n input (first + row) lane) ++
            [Trace.frameRow width n input (first + rows) lane] := by
          rw [ih, Trace.aligned_frame_bridge width n positive]
        _ = (List.range (rows + 1)).map (fun row =>
              Trace.frameRow width n input (first + row) lane) := by
          rw [List.range_succ, List.map_append]
          rfl

/-- Every lane has the full resolved output-frame row count. -/
theorem aligned_rows_length (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows lane : Nat) :
    (Trace.frame width n lane input (first * n) (rows * n)).length = rows := by
  rw [aligned_rows_bridge width n positive]
  simp

/-- A valid matrix row is looked up in the recursively executed frame, not in
an independently invented payload carrying an entire frame at one event. -/
theorem aligned_rows_lookup (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows lane row : Nat) (bound : row < rows) :
    (Trace.frame width n lane input (first * n) (rows * n))[row]? =
      some (Trace.frameRow width n input (first + row) lane) := by
  rw [aligned_rows_bridge width n positive, List.getElem?_map,
    List.getElem?_range bound]
  rfl

/-- Every selected output row retains its own absolute input event. -/
theorem aligned_rows_event (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows lane row : Nat) (bound : row < rows) :
    ((Trace.frame width n lane input (first * n) (rows * n))[row]?).map
        Trace.FrameSample.event =
      some ((first + row) * n + Source.lanePhase n lane) := by
  rw [aligned_rows_lookup width n positive input first rows lane row bound]
  rfl

/-- The per-row, per-channel value is connected to the independent affine
formula at that row's source event. The channel index is unrestricted here;
the full matrix API supplies its resolved channel bound. -/
theorem aligned_rows_value (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows lane row channel : Nat)
    (bound : row < rows) :
    ((Trace.frame width n lane input (first * n) (rows * n))[row]?).map
        (fun sample => sample.value channel) =
      some (Numeric.affineSpec width
        (input ((first + row) * n + Source.lanePhase n lane) channel)) := by
  rw [aligned_rows_lookup width n positive input first rows lane row bound]
  simp [Trace.frameRow, Numeric.affine_contract]

/-- Empty resolved frames remain empty on every output lane. -/
theorem aligned_rows_empty (width : Int) (n : Nat)
    (input : Nat → Trace.Payload) (first lane : Nat) :
    Trace.frame width n lane input (first * n) (0 * n) = [] := by
  simp [Trace.frame, Trace.frameRows]

end Casper.Blocks.AdcSim.FrameTrace
