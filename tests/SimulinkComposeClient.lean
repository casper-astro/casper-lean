import CasperLean.Simulink
import CasperLean.Verification.Audit

-- Verify the core port framework and native composed pipelines use only
-- Lean's standard axioms (propext, Classical.choice, Quot.sound).
#audit_theorems [
  "Casper.Simulink.shift_add",
  "Casper.Simulink.typed",
  "Casper.Simulink.SyncContract.delivery",
  "Casper.Simulink.series_sync",
  "Casper.Simulink.series_shape",
  "Casper.Simulink.series_types",
  "Casper.Simulink.series_spec",
  "Casper.Simulink.wire_tv",
  "Casper.Simulink.wire_sync",
  "Casper.Simulink.project_sync",
  "Casper.Simulink.parallel_tv",
  "Casper.Simulink.parallel_sync",
  "Casper.Simulink.Bridge.unary_read",
  "Casper.Simulink.Bridge.sample_run",
  "Casper.Simulink.Bridge.lift_run",
  "Casper.Simulink.Bridge.unpack_exact",
  "Casper.Simulink.Bridge.data_sync",
  "Casper.Simulink.Bridge.data_exact",
  "Casper.Simulink.Spectrometer.toFft_sync",
  "Casper.Simulink.Spectrometer.selectBin_sync",
  "Casper.Simulink.Spectrometer.sync",
  "Casper.Simulink.Spectrometer.types",
  "Casper.Simulink.Spectrometer.spec",
  "Casper.Simulink.Capture.delay_has_output",
  "Casper.Simulink.Capture.conv_valid",
  "Casper.Simulink.Capture.toConvert_sync",
  "Casper.Simulink.Capture.toSnapshot_sync",
  "Casper.Simulink.Capture.sync",
  "Casper.Simulink.Capture.latency_value",
  "Casper.Simulink.Capture.types",
  "Casper.Simulink.Capture.spec"
]
