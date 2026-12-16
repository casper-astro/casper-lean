import CasperLean.Candidates

namespace Casper.Blocks.SpeadUnpack.Client
open Casper.Blocks.SpeadUnpack

theorem complete (c : Config) (u : Nat → Input) (t : Nat) :
    observe c (run c u t) = specification c u t := complete_contract c u t

theorem delivery (c : Config) (u : Nat → Input) (t : Nat) :
    (observe c (run c u (t + 3))).data64 = (u t).data ∧
    (observe c (run c u (t + 3))).dataOrigin = some t := data_delivery c u t

theorem default_config : resolve RawConfig.default = .ok (resolvedConfig RawConfig.default) :=
  default_resolves

theorem default_ids_literal :
    fixtureConfig.expectedIds =
      [0x800001, 0x800002, 0x800003, 0x800004, 0x801600, 0x801234, 0x1800] :=
  fixture_expected_ids_literal

theorem admitted_ids_are_exact (r : RawConfig) (h : SourceLegal r) :
    (resolvedConfig r).expectedIds = (itemIds r).map Int.toNat :=
  legal_resolved_ids_exact r h

theorem retained_ids_are_current (r : RawConfig) (old : CacheState)
    (h : cachePlan r old = .reuse) :
    old.retained.expectedIds = (resolvedConfig r).expectedIds :=
  retained_ids_exact r old h

theorem split_cache_reused : cachePlan splitModeRaw splitModeCache = .reuse :=
  split_reinitialization_reuses

theorem complete_generated_redraw (r : RawConfig) (c : Config)
    (h : resolve r = .ok c) : Netlist.Complete c (Netlist.generated c) :=
  Netlist.resolved_generated_netlist_complete r c h

theorem widened_byte_count (bits wordCount : Nat) (h : wordCount < 2 ^ bits) :
    payloadBytes wordCount < 2 ^ (bits + 3) :=
  payload_bytes_fit_widened_counter bits wordCount h

theorem byte_length_at_eof_gate (c : Config) (u : Nat → Input) (t : Nat)
    (hh : 3 < c.itemCount) (he : delayed false 1 (pipelineEof u) t = true) :
    (observe c (run c u t)).lengthError = true ↔
      ((ledger c u t).payloadServices % 2 ^ c.dataBits) * 8 ≠
        (specFields c u t ⟨3, hh⟩).value :=
  length_error_at_gate_iff c u t hh he

theorem length_error_reaches_combined_port (c : Config) (u : Nat → Input) (t : Nat)
    (hc : c.combineErrors = true)
    (hl : (observe c (run c u t)).lengthError = true) :
    (publicPorts c (observe c (run c u (t + 1))))[4]? = some (.bit true) :=
  serialized_length_error_reaches_combined c u t hc hl

theorem progress_with_arbitrary_values (c : Config) (u : Nat → Input)
    (h : ∀ t, (u t).valid = (serviceFixture c t).valid ∧
      (u t).eof = (serviceFixture c t).eof) :
    (observe c (run c u (c.headerLimit + 4))).valid64 = true ∧
    (observe c (run c u (c.headerLimit + 4))).data64 = (u (c.headerLimit + 1)).data ∧
    (observe c (run c u (c.headerLimit + 4))).dataOrigin = some (c.headerLimit + 1) :=
  payload_progress_for_arbitrary_values c u h

theorem combined_value_port (c : Config) (o : Output c)
    (h : c.combineErrors = true) (j : Fin c.itemCount) :
    (publicPorts c o)[c.valuePort j.val - 1]? =
      some (.unsigned c.lowBits (o.fields j).value) :=
  serialized_combined_item_value_port c o h j

theorem split_value_port (c : Config) (o : Output c)
    (h : c.combineErrors = false) (j : Fin c.itemCount) :
    (publicPorts c o)[c.valuePort j.val - 1]? =
      some (.unsigned c.lowBits (o.fields j).value) :=
  serialized_split_item_value_port c o h j

theorem split_identifier_error_port (c : Config) (o : Output c)
    (h : c.combineErrors = false) (j : Fin c.itemCount) :
    (publicPorts c o)[(c.itemErrorPort j.val).getD 0 - 1]? =
      some (.bit (o.itemErrors j)) :=
  serialized_split_item_error_port c o h j

end Casper.Blocks.SpeadUnpack.Client
