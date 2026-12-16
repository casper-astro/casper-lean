/- A concrete inhabited source parameter domain for the default eight-point biplex core. -/
import CasperLean.Blocks.BiplexCoreSyncDomain

namespace Casper.Blocks
open Casper.HW

/-- All parent-mask and child-generator conditions hold for the declared defaults. -/
theorem biplexCore_default_sync_domain : BiplexCoreSyncDomain {} := by
  constructor
  all_goals try decide
  intro k hk hN hr
  change k≤3 at hN
  interval_cases k <;>
    norm_num [biplexCoreStageParams,fftStageNUsesBram,biplexCoreStageBram] at hr

/-- The default eight-point source graph is generated with its actual children. -/
theorem biplexCore_default_success : ∃ nl, biplexCore {}=.ok nl :=
  biplexCore_sync_success {} biplexCore_default_sync_domain .roundInf .saturate rfl rfl

end Casper.Blocks
