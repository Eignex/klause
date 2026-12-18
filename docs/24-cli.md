# 24. Command line

The CLI parses sources, binds shared [source setup](23-api.md#source-setup) and
renders their results. Common controls reach every mode; format frontends retain
parsing and output semantics. The CLI adds no solving policy.

## CLI module

`klause-cli` is multiplatform: dispatch, protocols and `Platform.kt` live in
`commonMain`, with platform services from `com.eignex:util`. The JVM distribution requires JDK 25
or newer; native executables need no JVM. Build the JVM distribution with
`./gradlew :klause-cli:installJvmDist`. Runtime numerical options are described in
[numerical dependencies](22-exact-arithmetic.md#runtime-support).

The JVM launcher stops compilation at the fast compiler tier (`-XX:TieredStopAtLevel=1`): a solve of
seconds ends before optimized code repays its compilation, which shares the solver's processors.
`JAVA_OPTS` or `KLAUSE_CLI_OPTS` follow the launcher defaults, so `-XX:TieredStopAtLevel=4` there restores
the optimizing tier for long runs.

### JVM startup cache

On HotSpot JDK 25, train an ahead-of-time cache with `--help` to reuse startup classes across
short JVM invocations. These POSIX shell commands use the installed launcher on `PATH`.

```sh
aot_options="-XX:-AOTClassLinking"
KLAUSE_CLI_OPTS="$aot_options -XX:AOTCacheOutput=klause.aot" klause-cli --help > /dev/null
KLAUSE_CLI_OPTS="$aot_options -XX:AOTCache=klause.aot -Xlog:aot*=off:stdout -Xlog:aot*=warning:stderr" \
  klause-cli input.cnf
```

HotSpot builds the cache when the help command exits. Keep the cache outside the installation and
use the same installed distribution, JDK build, platform and JVM runtime settings for training
and reuse. Rebuild the cache when any of those change.

The reuse command sends AOT diagnostics to stderr. HotSpot can fall back to a normal run if the
cache is missing or incompatible. For troubleshooting, add `-XX:AOTMode=on` to fail if the JVM
cannot load the cache.
See the [Java launcher reference](https://docs.oracle.com/en/java/javase/25/docs/specs/man/java.html#ahead-of-time-cache).

## Commands, formats and dispatch

The root command exposes six subcommands:

- `solve [options] <file>` (also the direct shorthand `klause [options] <file>`): solves one model
  with strict unknown-flag rejection and extension-based format detection.
- `fzn [options] <file>`: MiniZinc/FlatZinc solver protocol entry point. Always selects MiniZinc
  mode and ignores unknown flags with a stderr note so standard MiniZinc flags Klause does not
  implement do not abort a run.
- `minizinc install|uninstall [--dir DIR] [--executable PATH]`: installs or removes `klause.msc`
  and the embedded MiniZinc predicate library in `~/.minizinc` so `minizinc --solver klause` works
  from a standalone binary without wrappers or `MZN_SOLVER_PATH`.
- `params [filter]`: lists available `--param key=value` solver parameters and environment knobs.
- `formats`: lists supported input formats, extensions, aliases and compression suffixes.
- `completions bash|zsh|fish`: emits a shell completion script.

| Format name | Extensions | Output |
|---|---|---|
| `minizinc` | `.fzn` | FlatZinc solution separators and verdicts; `%%%mzn-stat` statistics |
| `xcsp3` | `.xml`, `.xcsp`, `.xcsp3` | XCSP3 status, objective and named instantiation |
| `smtlib` | `.smt2`, `.smt` | Command responses, queried model values and `;` statistics |
| `dimacs` | `.cnf` | SAT status and Boolean assignment |
| `opb` | `.opb`, `.wbo` | Pseudo-Boolean status, objective and assignment |
| `wcnf` | `.wcnf` | Weighted MaxSAT status, objective and assignment |
| `mps` | `.mps` | Linear/mixed-integer status, objective and named values |
| `lp` | `.lp` | Linear/mixed-integer status, objective and named values |
| `nl` | `.nl` | AMPL `.nl` status, objective and named values |

`--format <name>` (alias `--mode`) takes priority over the input extension. Under `solve` (and
direct shorthand), an unrecognized extension exits with status 2 and asks for `--format`; under
`fzn`, MiniZinc mode is always selected. Passing `-` as the input path reads a text format from
stdin when `--format` is given (or under `fzn`); binary `.nl` rejects stdin. A trailing `.zst`,
`.xz`, `.gz` or `.bz2` suffix is set aside before the extension is matched, and reading it can
require the matching decompressor (`zstd`, `xz`, `gzip`, `bzip2`) on `PATH`. MiniZinc source
models go through the
[MiniZinc integration](../klause-mzn-lib/README.md), which compiles them to FlatZinc
first. The command definitions in
[KlauseCommand.kt](../klause-cli/src/commonMain/kotlin/com/eignex/klause/cli/command/KlauseCommand.kt),
dispatch in [Main.kt](../klause-cli/src/commonMain/kotlin/com/eignex/klause/cli/Main.kt) and
mode registry in [CliMode.kt](../klause-cli/src/commonMain/kotlin/com/eignex/klause/cli/mode/CliMode.kt)
define supported names, aliases and help text.

Usage, configuration, file I/O and format errors exit with status 2 without stack traces. Status 3
reports an `UnsoundnessException` that reached the CLI: an independent check refuted an engine
verdict. It marks a solver defect, never a property of the input.

Each loader closes its input source when parsing returns or fails, including when
the parser stops before end of file. Compressed sources release their readers and
decompressor processes with the same lifetime.

SMT-LIB scripts execute commands in order. Every `check-sat` or
`check-sat-assuming` receives an independent active assertion snapshot through
the shared solve driver. Status responses belong to the check command; enabled
`get-model` and `get-value` requests inspect its retained interpretation. Stack
operations, resets, model-production options and optional capability responses
belong to the [SMT session](05-arithmetic-formats.md#command-sessions). Regular and
diagnostic output channels can append to files; the session closes its owned
destinations when switching, resetting or exiting. A script without a check
command emits no solver result.

Exact objective and unattained-limit rendering follow the
[arithmetic format contracts](05-arithmetic-formats.md#results-and-objectives);
[FlatZinc](04-finite-formats.md#minizinc-output-rendering) defines its completion markers.

## Finite Boolean publication

WCNF and OPB/WBO optimization publish each accepted improving exact objective on an
`o` line followed by its original-variable assignment on a `v` line. The pair is
flushed before the callback returns, so interruption preserves the incumbent.
`BufferedBestOutput` emits terminal status separately and does not repeat a streamed
witness at completion. Satisfaction assignments without an objective remain buffered
until the terminal status.

## Arithmetic publication adapter

`OutputProtocol.onArithmeticIncumbent` accepts an already checked source witness and
its value in original objective units and direction; it carries no terminal claim.
SMT retains the checked final interpretation for explicit model queries, and
MiniZinc keeps its solution separators.
Its renderer supplies objective metadata under the published coordinate policy.
`optimizationStatus` and checked bounds arrive separately at completion, so a
terminal never repeats an emitted model and an incomplete result's incumbent keeps
`best-found` status.

`ArithmeticPublication` belongs to one invocation. It suppresses repeated witnesses
and flushes each one before returning. Source refinement runs before duplicate
handling, so a source veto cannot be bypassed and a vetoed rendering emits nothing.
MPS witnesses use original units, exact decimals and their exact-source or tolerance
qualification. The adapter performs no solver work or admission:
[portfolio admission](14-portfolio.md) owns acceptance.

With statistics enabled, finite linear-source portfolios emit worker attribution only
after a checked source witness is accepted for rendering. Its objective is the exact
rational value in original source units and direction. The worker timestamp starts
at portfolio minimization; subprocess observation time also includes preparation.
Attribution grants no additional witness or proof authority.

Every prepared MPS invocation emits `c numericalSemantics=` with a versioned JSON
declaration of the captured declared and effective policy: rational feasibility
tolerance components, numeric authority, default bounds and exact integrality and
objective evaluation. Each policy object carries exactly those keys, so a reader can
refuse a declaration it does not know. `c optimalityTolerance=` follows with the
declared and effective optimality gap. Both lines are emitted even without overrides
or statistics. They identify the source contract and grant no witness or proof
authority.

Frontend solve paths keep a `PreparedSourceInvocation` and consume
`SourceExecutionResult` from `SourceSetup.execute` without selecting another solver
or reinterpreting a native refutation. Linear sources such as MPS render through
`OutputProtocol.onLinearSourceResult`, which pairs the native result with its
original-unit qualification.

An incomplete verdict reports its recorded stop cause before proof-pool admission
diagnostics: wall timeout, fixed work exhaustion, cancellation, unsupported feature
or operation, required representation decline, or search exhaustion without a global
proof. A representation decline does not mean that a search budget was exhausted.

## Flags

Solver-control flags are common to `solve` and `fzn`; `--help` lists root subcommands and
`solve --help` / `fzn --help` list every flag. `solve` (and direct shorthand) rejects unknown
flags with exit status 2; `fzn` ignores unknown flags with a note on stderr for MiniZinc
compatibility. Verbose `-v` diagnostics on stderr use the active format's comment prefix (`%` for
MiniZinc, `;` for SMT-LIB, `c` for others).

The `source-cuts`, `source-point-cuts` and `source-aggregate-cuts` Boolean parameters
configure [source cut selection](20-linear-programming.md#cuts) in admitted numerical
companions of linear sources. `source-cuts` also enables checked tableau trials in
[open integer feasibility](18-linear-arithmetic.md#linear-integer-arithmetic).
Finite worker recipes have their own cut controls.

`--param luby=N` requires a strictly positive integer. Zero and negative units
produce a configuration error before worker execution, including when an adaptive
restart schedule takes precedence.

`--param inprocessing-warmup-work=N` withholds optional inprocessing until that much
non-inprocessing work follows the first eligible complete root. Zero disables the
warmup; see [root scheduling](11-search-policies.md#restarts-phases-and-inprocessing).

`--param arithmetic-learning-work=N` (262,144 word-priced work units) and
`--param arithmetic-learning-allocation-bytes=N` (8 MiB of cumulative modeled
allocation) bound each optional cutting-planes analysis inside propagation work and
cancellation. Both accept nonnegative values. Zero keeps clause fallback; neither
control enables integer-row or pseudo-Boolean learning. See [learning](10-learning.md).

`--param integer-row-admission=false` keeps enabled integer-row derivation and integer
decision naming while attaching only each mapped row's first-UIP clause. It defaults
to `true` and does not enable learning. Mandatory arithmetic remains enforced.

`--param integer-row-reuse=false` keeps retained rows and their clausal explanations
active while excluding those rows as arithmetic sources for later cuts.

`--param learned-memory-bytes=N` enables the optional learned-store modeled-byte
soft limit. `learned-memory-work` (65,536 visits) and `learned-memory-scratch-bytes`
(1 MiB) bound each attempt. All accept nonnegative values; zero work or scratch
defers reclamation. Protected state can exceed the soft limit. The policy uses
identity-deduplicated primitive ownership plus eight bytes per modeled live reference;
this is separate from heap measurements and diagnostic payload-category sums.

- `-a` / `--all-solutions`, `-n <count>`: enumeration (satisfy). `-i` is accepted as a
  no-op, since optimization always streams improvements. Finite enumeration uses a
  single complete backtrack traversal for every engine; only an exhausted traversal
  earns the completeness marker. Reaching `-n` retains the requested witnesses
  without that marker.
- `-t <duration>` time limit in bare milliseconds or duration syntax (`500ms`, `30s`, `2m`, `1h`,
  `1m30s`), `-r <seed>`, `-s` statistics, `-v` verbose.
- `--debug`: enable statistics and lightweight runtime instrumentation. The same
  setting is available as `klause.debug=true` / `KLAUSE_DEBUG=true`.
- `-p <n>`: parallelism. Portfolio engines run sequentially at `n=1` and use up to
  `n` lanes otherwise; `fixed` rejects `n>1`. Pool size auto-tunes from `n`,
  overridable with `--param arms=N`.
- `-e <engine>` (also `klause.engine`):
  - `fixed`: one backtrack run following a FlatZinc `int_search` annotation, or the
    conflict-driven default heuristic when there is none.
  - `backtrack` (aliases `bt`, `cp`; `-f` / `--free-search`): backtrack-only
    portfolio ignoring search annotations. Selector `--param`s edit the whole pool;
    `bt-arm=label,…` pins named arms.
  - `mixed` (default; aliases `portfolio`, `pf`): backtrack plus local search.
  - `localsearch` (aliases `ls`, `local-search`): local-search portfolio. Strategy
    `--param`s and the recipe axes `sources`, `scoring` and `acceptance` edit the pool; `arm=label`
    pins one catalog arm, which the axes still edit.
  - `alns` (aliases `lns`, `hybrid-lns`): adaptive large-neighbourhood search.
- `--presolve <strength>`: `off`, `conservative`, `default` or `aggressive`, with
  `+/-<pass>` deltas; applies to canonical factor preparation, including polynomial
  routes. `off` is accepted for native formulas without a factor view.
- `--lp <ceiling>`: relaxation ceiling with the same levels and `+/-<technique>`
  deltas. `preparation=disabled|object|index|admitted` selects source-template retention
  across finite presolve and consuming LP engines independently of that intensity.
  Earned selective reuse is the default; `preparation=index` selects complete-index reuse.
  `-scheduling-completion` disables scheduling energy cuts within cut rounds.
  Arms choose intensity below it. `--lp-pricing` selects zero-objective
  entering policy. `-e fixed` accepts only `off`, and native arithmetic routes reject
  explicit LP flags.
- `--exact`: continuous float interpretation and zero source feasibility and optimality
  tolerances for the format's declared policies. MPS and FlatZinc declare a positive tolerance, so their
  finite LP deductions are [numerical](21-lp-engine.md#numerical-and-exact-deductions)
  and their real completions are accepted within it; zero tolerance certifies both
  exactly. Formats without a declared tolerance are exact either way.
  Unsupported exact lowering declines explicitly.
- `--reproducible` (also `--param reproducible=true`): single-core work-scheduled execution in
  which presolve ceilings, portfolio coverage floors, segment slices, incumbent checks,
  core-guided limits and companion admission read charged work instead of elapsed time; `-t`
  remains an emergency stop and does not scale automatic presolve or LP allowances.
- `--param <key>=<value>`: repeatable engine parameters. Unknown keys exit with
  status 2. The families are CP and LS strategy settings, portfolio slice policy
  (`slice-work`, `slice-max-work`, `slice-growth`), opt-in portfolio phase controls (`portfolio-progress`,
  `companion-active-ms`, see
  [phase accounting](15-portfolio-scheduling.md#phase-progress-and-cost)), weighted objective controls
  (`core-early`, `core-refinement`, see [core search](15-portfolio-scheduling.md#boolean-objective-core-search)), resource work
  (`node-limit`, `presolve-work-limit`, see [resource allowances](06-sessions.md#resource-allowances)),
  `boolean-proof-tasks=false|true` to disable or explicitly request disjoint Boolean tasks
  (eligible single-core native first-fail satisfaction portfolios admit them automatically;
  see [Boolean task coverage](15-portfolio-scheduling.md#boolean-task-sharing)),
  `dry-run-presolve=true` for a preparation summary without solving, and presolve
  effort ([presolve](07-presolve.md)).
- `--ozn FILE` (MiniZinc/FlatZinc mode only): render output with the native `.ozn` applier
  instead of `solns2out`. Rejected on non-MiniZinc formats.
- `--output-complete-assignment` (MiniZinc/FlatZinc mode only): include bounded original integer
  and Boolean coordinates as diagnostic comments, including hidden FlatZinc variables. Rejected on
  non-MiniZinc formats. The [output contract](04-finite-formats.md#minizinc-output-rendering)
  defines limits and unavailable markers. This capture does not validate the assignment.

### Arithmetic routes

Native arithmetic routes compose the selected engine with exact completion: complete
engines run the theory's traversal, `-e ls` and `-e alns` search exact-coordinate
neighborhoods with witness-only authority, and `-e mixed` combines them. Each route
has its own work currency, separate from `node-limit`:

| Route | Parameters | Contract |
|---|---|---|
| Open linear | `open-work-limit`, `open-branching`, `open-linear-incremental`, `source-cuts`, `open-hint-flips`, `open-hint-min-splits` | [Linear arithmetic](18-linear-arithmetic.md) |
| Polynomial real | `nra-work-limit`, `nra-dense-coefficients`, `nra-matrix-cells` | [Polynomial completion](19-nonlinear-arithmetic.md#polynomial-real-arithmetic) |
| Nonlinear integer | `nia-candidates`, `nia-moves`, `nia-cell-refinement`, `nia-cell-reuse`, `nia-cell-steering`, `nia-integer-roots`, plus the polynomial limits | [Integer candidates](19-nonlinear-arithmetic.md#nonlinear-integer-arithmetic) |
| Quadratic optimization | the polynomial limits; open integers also use `nia-*` | [Quadratic execution](19-nonlinear-arithmetic.md#quadratic-strategy-execution) |
| Transcendental | `nra-*` limits and shared traversal controls | [Function checks and objective descent](19-nonlinear-arithmetic.md#transcendental-real-arithmetic) |

`open-linear-incremental` defaults to true for complete open-linear traversal and
is inactive when source preparation selects a finite route.

Omitted limits use each route's defaults: linear and polynomial work are unlimited,
nonlinear integer search caps candidates at 1,024 and heuristic moves at 256, and
transcendental work defaults to 100,000 units. Polynomial representation caps still
apply. An exhausted invocation reports UNKNOWN until it has a checked incumbent.
An unfinished transcendental objective query with a checked incumbent reports
`best-found`. Neighborhood exhaustion supplies no global claim.

### Statistics

Verbose portfolio diagnostics stream to stderr separately from the solution
protocol. The subprocess caller owns retention, persistence and stream-completion
tracking; a retained diagnostic prefix alone cannot establish a completed trace.

`sharing-memory-bytes` optionally limits each shared learned-clause pool's modeled
payload and index bytes, including private ALNS repair pools. It accepts zero
and declines shares when bounded reclamation cannot make room. Each worker's
duplicate filter has a separate allowance of the same size. It has no default
byte threshold. See [portfolios](14-portfolio.md#memory-observation) for
ownership and aliasing.

The finite backtrack controls `propagation-attribution=true` and
`historical-table-reasons=true` independently enable bounded family diagnostics
and the historical Table retry. Both default to false. Attribution exports sparse
`nativeFactor<Family><Metric>` counters with the existing learning statistics; see
[attribution ownership](10-learning.md#propagation-and-explanation-attribution).

`cost-aware-propagation=true` independently enables the bounded finite worklist
policy described in [finite propagation](09-search.md#finite-propagation). Fixed
integer optimization enables it for mandatory cumulative tasks with constant
durations, demands and capacities and no placement constraints. Explicit `false`
retains FIFO. Other routes default to false. The policy requires neither attribution
nor historical refinement.

`reason-preflight=true` independently checks recorded redundancy failures before
historical sibling reconstruction. It defaults to false; see
[conflict analysis](10-learning.md#conflict-analysis).

Learned-object counters use the `nativeLearning{Kind}{Stage}` and
`sharedLearning{Kind}{Stage}` names for native and shared stores. Source refutation
stages use `learningSourceRefutation{Stage}` in complete-search observations.
Only observed nonzero counters are emitted. The
[learning lifecycle](10-learning.md#learned-object-authority-and-lifetime) defines
construction, admission, assertion, consumption and retirement.

For controlled nonlinear integer comparisons, `nia-cell-refinement=true` enables
checked univariate production and `nia-cell-reuse=true` filters fixed tuples with
source-scoped cells. Both default to false; reuse requires the producer. With the
producer enabled, statistics include `niaCellProducer`, `niaCellReuse`,
`niaCellObserved`, `niaCellRetained`, `niaCellDeclined`, `niaExcludedTuples`,
`niaRepeatedSupports` and `niaCompletionChecks`. Excluded tuples were unvisited and
inside the current numeric window; each avoids one fixed completion. Completion
checks also include initial relaxations and real repair queries. Counts sum across
private cursors and do not establish cross-cursor support identity.

`nia-cell-steering=true` additionally alternates ordinary proposals with nearest
unvisited tuples in the exact retained-cell complement. It requires reuse and
defaults to false. `niaCellSteering`, `niaCellSelections`, `niaSteeredTuples`,
`niaAllowedTuples` and `niaDuplicateTuples` distinguish policy entry, selection
work, changed proposals, distinct tuples reaching completion per cursor and
already-visited candidate attempts. Empty complements retain ordinary traversal
and supply no refutation.

`nia-integer-roots=true` admits the complete integer roots of mandatory unary
polynomial equalities and defaults to false. Statistics then include
`niaRootEquations`, `niaRootDeclines`, `niaRootReuses`, `niaRootRefutedScopes`,
`niaRootExcludedTuples` and `niaRootCompletionChecks`. A refuted scope is a cursor
whose admitted roots miss its integer window; skipped tuples avoid fixed completions.

Complete-search value guidance reports `valueSupportOrders`, `valueProbeOrders`,
`valueProbes`, `valueProbeRefutations`, `valueProbeWork` and `valueProbeCappedOrders`
when used. Hypothetical probe refutations are separate from search failures;
probe work is included in total native propagation work. Bounded orderings also
charge each variable visited by residual scoring.

`--debug` adds `runtimeDebug=true` and `jvmCompilationSupported` to the statistics.
On a JVM with compilation-time monitoring, `jvmCompilationStartupMs` is the
accumulated compilation time at the first snapshot, before input loading, and
`jvmCompilationMs` is the increase through loading and solving to the final
statistics snapshot. Their sum is the accumulated time at that snapshot. These
are approximate compiler-thread elapsed milliseconds, summed across compiler
threads, rather than solver CPU time or a fraction of wall time. Unsupported
runtimes, including native executables, omit the numeric counters. The collector
is initialized only for debug runs; `-s` alone does not enable it. Debug mode does
not start JFR, compilation logs or heap sampling.

`-s` adds statistics to every format's output. `solvePipeline` names the selected
entry point or terminal admission outcome (`finite-cp`, `open-theory`,
`polynomial-theory`, `quadratic-polynomial`, `interrupted`, `refuted` and so on).
`declaredTheoryRoute` is the request's classification before preparation and
`reportedBackend` the final backend; these labels describe stages and do not prove
that a theory check executed. Arithmetic routes report their work under their own
prefix (`open*`, `nra*`, `quadratic*`, `transcendental*`) and, on a resource stop,
the limit that stopped them. The [search statistics](11-search-policies.md#statistics)
define the conflict counters.

`lsIncumbentObjective` preserves the full binary64 objective, including on quadratic
routes whose exact algebraic objective is narrowed for publication.

`frontendLoadMs` covers parsing, lowering, routing and solvable construction; the
nested `frontendRoutingMs` must not be added to it. An omitted native work block is
not a zero. `armFailure.<label>` reports a caught arm exception as one-line JSON; a
sibling's accepted result can still be the verdict. See
[portfolio failures](15-portfolio-scheduling.md#reseeding-and-arm-failures).

Source routes use the same `presolvePreparationMs`, work, allowance, round-entry and
pass-call fields as finite execution. Empty and stopped preparations retain these
observations even when no reduction fired. `presolveWork` uses phase units;
construction entries and root propagation work are native counters whose converted
cost is already included. The preparation duration excludes theory search.

The [effort snapshot](07-presolve.md#observations) is summarized under
`presolveInvocation_<LANE>_<pass>_<OUTCOME>_` and
`presolveStage_<LANE>_<STAGE>_<OUTCOME>_`. Each observed group reports calls,
exclusive nanoseconds (`Ns`), phase `Work`, separate `NativeWork` and summed
input/output dimensions. Pass groups also report `RebuildWork` (included in
`Work`), narrowed and fixed columns. Occurrences cover only the accompanying
`OccurrenceCalls`; absent occurrence totals mean unobserved. Eligibility skips,
empty analyses and interruptions retain their own groups, ordered by key. Output
size depends on the pass/stage catalogue and outcomes, not the number of calls.

`--param presolve-preserve-structure=true` retains structured factors and binary
partitions in affine and structural reductions. `--param presolve-structural-impact=N`
sets a nonnegative visit cap per productive rewrite observation; zero disables it.
Both are request-local and survive local-search plan adaptation. The
[presolve contract](07-presolve.md#rewrite-representation-controls) defines their
scope and the limits of their representation proxies.
Invocation groups add `ImpactCalls`, `ImpactComplete`, `ImpactVisits` and the
observed representation counts. An absent impact group is unobserved. Within a
complete group, absent counters are zero; partial groups cannot establish zero.
Completed observations count in `ImpactComplete`; it must equal `ImpactCalls` before treating
aggregate deltas as complete. Width and depth maxima take the maximum across the
group; other fields sum. Diagnostic work is included in `Work`.

`presolveInvocationWork + presolveStageWork + presolveUnattributedWork` equals
`presolveWork`. Native totals remain separate and must not be added to that sum.
`presolvedModelSignature`, `presolveOutcomesSignature`, `presolveChargesSignature`,
`presolvePassSignature_<pass>` and `presolveStageSignature_<stage>` emit deterministic SHA-256
digests of the prepared model, outcomes and charges, excluding wall durations.
`dry-run-presolve` prints the same keys on stderr alongside its model summary.

Observed retained ILS board restarts report `lsBoardRestartChanges` and
`lsBoardRestartDeclines`. They count completed post-preparation and post-repair
input-change outcomes, including explicit declines for unchanged boards; a pending
sliced repair contributes neither count. Changed inputs do not establish a new
feasible basin. The counters merge across workers and require no debug mode.

### Source interpretation controls

Source controls resolve against the selected format's declared semantics before
lowering; a control the format does not declare is a usage error. Each endpoint
replaces its default independently, and explicit source bounds stay authoritative.

| Control | Interpretation |
|---|---|
| `--unbounded-int-lo N` / `--unbounded-int-hi N` | Default integer declaration endpoints; `open` removes an endpoint |
| `--unbounded-real-lo N` / `--unbounded-real-hi N` | Default real declaration endpoints; `open` removes an endpoint |
| `--float-semantics continuous` | Continuous source real coordinates |
| `--source-absolute-tolerance N` / `--source-relative-tolerance N` | Source feasibility slack components |
| `--source-absolute-optimality-tolerance N` / `--source-relative-optimality-tolerance N` | Source optimality gap components |
| `--pin-absent-optional-values` / `--no-pin-absent-optional-values` | Canonical value of absent optional coordinates (also accepts legacy `true\|false` values) |
| `--source-infinite-bound N` | Least bound or row-side magnitude read as infinite |
| `--source-small-coefficient N` / `--source-large-coefficient N` | Greatest constraint coefficient magnitude read as zero; least magnitude that is rejected, or `none` |

`--source-tolerance-envelope` / `--no-source-tolerance-envelope` (also accepting legacy
`true|false` values) opts an MPS source into exact LP separation and
completion over its absolute-tolerance accepted set. It requires zero relative
feasibility tolerance. Binary64 MPS with only integer columns widens its rows the
same way without the option when relative tolerance is zero and nominal equivalence
cannot be established, but solves them in the numerical mode; only the option selects
exact solving. The source's declared optimality gap still applies.
Statistics publish original-unit bounds over a requested envelope as
`nativeAcceptedObjectiveBound`, with scope `absolute-tolerance-envelope`.

Values accept exact decimals, scientific notation and rationals; a value that cannot
be represented is rejected rather than rounded. Tolerance uses
`max(absolute, relative * scale)` with exact integrality, as defined in
[typed source semantics](02-model.md#typed-source-semantics). MPS and FlatZinc declare
an absolute slack of `1/10000000` and a zero relative component, so the slack does not
depend on the magnitude of a row; `--source-relative-tolerance` adds a slack that
grows with it, and setting both components to zero checks exactly. The MPS optimality
gap `max(absolute, relative * scale)` ends optimization once a proved bound lies within
it of the incumbent, `scale` being the incumbent's magnitude, and decides whether two
evaluations of the native optimal point's objective agree, `scale` being its objective
term magnitudes. MPS declares `1/10000000` absolute and `1/10000` relative, the
relative component must stay below one, zero in both requires a closed bound and equal
values, and a zero feasibility tolerance makes the gap zero. An optimum within the gap
prints `s OPTIMUM FOUND` with `c optimizationStatus=gap-optimum` and its proved bound
on `c objectiveBoundDirection=`, `c objectiveBound=` and `c objectiveBoundStrict=`
lines, the comments SMT-LIB and MiniZinc results use for objective bounds. A nondefault effective
interpretation is printed as a protocol comment before results; it adds no proof
authority. [FlatZinc floats](04-finite-formats.md#flatzinc-floats) define source-real execution and publication.

## Environment knobs

The CLI captures parsed flags in an immutable `CliOptions` and per-run configuration in
`RunContext` before loading the input, without mutating `KlauseConfig.current`. Process-wide
defaults are read as a JVM system property or as the uppercased environment variable
(`klause.bitset.threshold` → `KLAUSE_BITSET_THRESHOLD`); a flag overrides either.
They cover the default engine, arm-pool size, LP ceiling, LP and domain resource
limits, and the preparation budget (`klause.presolve.budget.ms`,
`klause.presolve.budget.fraction`; see
[resource allowances](06-sessions.md#configuration-and-lifetime)). Source
interpretation is never an environment setting: it belongs to the format's typed
`SemanticOverrides`.

---

Previous: [23. Library API](23-api.md) · [Contents](README.md)
