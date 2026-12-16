import CasperLean.Candidates

namespace Casper.Rcs.Client

example (c : Casper.Rcs.RegisterValues) (legal : Casper.Rcs.RegisterLegal c)
    (latency : Casper.Rcs.ProcessorLatency) (horizon : Nat) :
    Casper.Rcs.sourceRun c latency horizon = Casper.Rcs.specifiedRun c latency horizon :=
  (Casper.Rcs.complete_contract c legal latency horizon).1

example (c : Casper.Rcs.RegisterValues) (latency : Casper.Rcs.ProcessorLatency)
    (channel : Casper.Rcs.Channel) (event : Nat) :
    (Casper.Rcs.observe c latency (event + latency channel)).processor channel =
      some (Casper.Rcs.specifiedSample c channel event) :=
  Casper.Rcs.unbounded_delivery c latency channel event

example (env : Casper.Rcs.RawEnvironment) (values : Casper.Rcs.RegisterValues) :
    Casper.Rcs.compile env = .ok values ↔
      Casper.Rcs.resolve env = .ok values ∧ Casper.Rcs.RegisterLegal values :=
  Casper.Rcs.compile_success_iff env values

example : Casper.Rcs.prepareTimestamp 4294967296 = 2147483647 := by decide

example (env : Casper.Rcs.RawEnvironment) (latency : Casper.Rcs.ProcessorLatency) (horizon : Nat) :
    Casper.Rcs.ExecutionContract env latency horizon (Casper.Rcs.execute env latency horizon) :=
  Casper.Rcs.execution_complete env latency horizon

example (env : Casper.Rcs.RawEnvironment) :
    Casper.Rcs.ResolutionContract env (Casper.Rcs.resolve env) :=
  Casper.Rcs.resolution_refines env

example (path : String) :
    Casper.Rcs.ShellWordContract path.toList (Casper.Rcs.shellQuote path).toList :=
  Casper.Rcs.shell_word_contract path

example (hash : String) (valid : Casper.Rcs.validGitHash hash = true) :
    Casper.Rcs.gitHashRevision hash < 268435456 :=
  Casper.Rcs.git_hash_revision_bound hash valid

end Casper.Rcs.Client
