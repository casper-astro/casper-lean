# casper-slx

Deterministic Rust CLI that parses Simulink `.slx` archives directly (without
MATLAB) and emits Lean 4 modules targeting `CasperLean`.

## Quick start

Run from `tools/casper-slx` with a Rust 2024 toolchain. Set `MLIB` to an
`mlib_devel` checkout.

```sh
cargo build --release --locked
slx=target/release/casper-slx
misc="$MLIB/casper_library/casper_library_misc.slx"
model="$MLIB/jasper_library/test_models/test_snap_adc.slx"

"$slx" catalog --json
"$slx" inspect "$model" --json
"$slx" pipeline "$model" -o target/Board.lean
"$slx" netlist "$misc" --subsystem edge_detect -o target/Edge.lean
```

Both `pipeline` and `netlist` write to stdout unless `-o` is given, using
namespace `SlxGenerated`. Check generated files with Lean 4.35.0 and
`CasperLean` on `LEAN_PATH`. Inspect each namespace’s `unresolved` list alongside its
`inputPins` and `outputPins`. The Lean checks cover the generated declarations
with their explicit assumptions and open input streams.

## Workspace parameters and inspection

`inspect`, `pipeline`, and `netlist` accept repeatable `--param KEY=VAL` flags
and `--params-json FILE` to bind MATLAB workspace variables. Later flags
override earlier flags and JSON entries; enclosing subsystem masks shadow
workspace bindings.

```sh
printf '%s\n' '{"n": 8, "width": "2^(n-1)", "mode": "''Signed''"}' > target/vars.json
"$slx" inspect "$model" --params-json target/vars.json --param n=9 --json
"$slx" pipeline "$model" --param "local_ip=hex2dec('c0a8290a')" --param fab_ip=local_ip
```

The built-in MATLAB expression evaluator supports decimal/scientific literals,
vectors, colon ranges, exact bounded rational arithmetic, element-wise
operators, booleans, radix conversions, rounding, logarithms, reductions, bit
operations, array constructors, and string comparisons. Unknown identifiers
remain explicit as `UnresolvedVar(name)` rather than falling back to defaults.
Use `--subsystem` with a relative or model-qualified path to target a nested
subsystem (escape literal `/` in block names as `//`). Ports are one-based.

## Block coverage and generated Lean

All **195** `CasperLean` CASPER/XPS block families have native mask decoders
and Lean emitters organized by library under `src/stages/`:

| Module | Families |
|---|---:|
| `ffts.rs` | 21 |
| `pfbs_correlator.rs` | 23 |
| `accum_bus.rs` | 22 |
| `delays_reorder.rs` | 25 |
| `downconv_mult.rs` | 26 |
| `flow_comms_scopes_sources.rs` | 23 |
| `misc.rs` | 26 |
| `xps.rs` | 29 |
| **Total** | **195** |

- **Streaming blocks** emit a `stageN` `SimulinkBlock`, `specN` (imported
  family specification theorem), `shapeN`, and `syncN` when the configuration
  has a fixed sync latency.
- **Platform / board blocks** emit a `platformN` configuration and its imported
  `contract` theorem, preserving all hypotheses.
- **Inline SysGen (`xbsIndex_r4/*`) primitives** and Simulink constants lower
  through `CasperLean.Core.NetlistPorts` so mixed pipelines compose cleanly.
- **Pipeline composition** emits a typed `diagram` and `diagram_shape` in each
  system. Each unmasked subsystem with children has its own `subN` namespace.
  Its parent instantiates the exported `subsystem.block` as `stageN`. Independent
  `chainN` lemmas remain available for compatible paths.
- **`netlist` mode** flattens saved subsystem boundaries into
  `Casper.HW.Netlist` primitives.

## Reading a pipeline diagram

`extIn` and `extOut` use zero-based Lean indices in the order shown by
`inputPins` and `outputPins`. The labels retain one-based Simulink pin numbers.
Numbered Inports and Outports come first, followed by visible `From` or `Goto`
tags crossing the boundary. A scoped tag can cross siblings inside its
visibility region. Explicitly local tags stay within their system.

The router evaluates a stage once and shares its output streams across
consumers. It specializes inherited types from drivers, uses checked
reinterpretation or zero-extension where needed, and reports narrowing.
Every concrete Concat has a `concatWidthN` proof. A compatible back edge
reads a zero-initialized register containing the previous tick’s sample.
`diagram_causal` certifies the resulting loop. When fixed path delays align,
`diagram_sync` certifies the shared output marker at that delay.

An unsupported leaf stays in its own system’s `unresolved` list. Its incoming
signals become observations and its outgoing signals become open inputs
shared by all consumers. A full-precision mux with agreeing known inputs
uses their format as the explicit input contract for an opaque data source.
`DiagramEnv`, when needed, supplies hardware traces, initial states, policies
and unconstrained formats. Platform contracts and standalone library
templates without a pin mapping keep their native declarations.

## Verification

```sh
cargo test --locked
cargo clippy --all-targets --locked -- -D warnings
cargo fmt --check
# Optional: also typecheck generated Lean fixtures via a Lean 4.35.0 wrapper script
CASPER_SLX_LEAN_CHECK=/path/to/lean_check.sh cargo test --locked
```
