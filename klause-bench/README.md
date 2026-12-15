# klause-bench

JVM problem catalog and single-case runner for
[eignex-lab](https://github.com/Eignex/eignex-lab). Use the lab for experiments,
revision comparisons, reference solvers, witness checks, schedules and profiling.

Use the authenticated HTTP client at `https://lab.eignex.com`; see the lab's
[run guide](https://github.com/Eignex/eignex-lab/blob/main/docs/runs.md).
SSH access, host discovery and server administration belong to agents explicitly
working on eignex-lab operations. Report operational dependencies to that owner.

A normal A/B case row contains one workload, seed and repetition across all arms.
The lab runs every arm of that row on the same machine in one worker attempt.
Other rows, preparation and replacement attempts may use different compatible
machines; keep automatic placement without pinning the whole job. Worker loss
replaces the complete unfinished row rather than mixing arms from different
machines or attempts. Accepted rows remain valid; retain failed and preparation
costs and report repeated infrastructure losses separately.

Each requested selection must match at least one source. A selection with no matches
fails preparation instead of publishing a reduced comparison plan.

Planning stages every selected source before sealing include-directory identities.
Execution verifies the planned file and directory identities before each solve.

Solver records retain reported numerical LP authority, objective tolerance and original-unit
bound/gap metadata. Independent source validation remains separate from those reported claims.
`param.source-absolute-tolerance` and `param.source-relative-tolerance` forward the CLI's
source feasibility tolerance flags.
`param.source-absolute-optimality-tolerance`, `param.source-relative-optimality-tolerance`,
`param.source-infinite-bound`, `param.source-small-coefficient` and
`param.source-large-coefficient` forward the matching CLI source policy flags.
`param.source-tolerance-envelope=true` forwards the CLI's opt-in absolute MPS tolerance
envelope control; its accepted-set bounds retain a separate scope from nominal bounds.

Declared-input planning uses the complete corpus-pack index even when only a subset
of its members is materialized locally. Each solve verifies its planned input bytes.

The JVM lab manifests request source snapshots: the lab stages the selected revision as a compact
Git pack with its original commit identity. Builds and tools use the current revision without requiring ancestors or tags.
Use `lab/bench-mps.json` for MPS-only selections; it uses the same adapter and runtime without staging
the MiniZinc compiler. `lab/bench.json` includes that compiler for MiniZinc workloads.

These manifests build `:klause-bench:installCliHarness` and run `LabAdapterKt` from
`klause-bench/build/install/klause-bench-cli/lib/*`. That distribution contains the
CLI driver and its shared recording helpers, without standalone profiling programs.
Strict comparison identities cover every shipped bench class and dependency.
Standalone profiles use `:klause-bench:installDist`.

`ObjectiveSymmetryCapture` accepts exact `suite/problem` selections in a lab profile
and records original-source identity, bounded default/protected preparation, and
generators that move objective columns. It does not solve or establish performance.

Corpus input indexes are committed under `klause-bench/corpus-index/<collection>.tsv.gz`
(`path<TAB>sha256<TAB>bytes`), so portable inputs with decoded entries can be planned offline
without source files. Regenerate them from complete collection trees with
`CommittedCorpusIndexes CORPUS_CACHE WORKSPACE [COLLECTION...]` on the bench classpath.
The generator records decoded bytes under plain names for compressed members. Plans use those
entries, and materialization verifies their hash and size and retains packed siblings. Committed
entries take precedence over cached mirror indexes. Index regeneration retains stored-form entries
for surviving sources with matching decoded identities, so frozen descriptors can still pin packed
bytes. A collection without a committed index falls back to the mirror's index. An entry with only a
packed hash requires materialization to obtain its decoded hash.
Concurrent planners atomically publish complete listing skeletons and reuse the winning view.

The SMT catalog uses the [2025 non-incremental SMT-LIB release](https://zenodo.org/records/15493090).
Select a logic with `suite=smtlib-qfbv`. `set=smt-ground-v2` selects 51 cases across
17 ground logics without datatypes. `set=smt-ground-sweep-v2` selects 36 of those
cases. With the arithmetic themes, `set=sweep-v2` contains 68 SMT and 68 MiniZinc/XCSP3
cases. Plans derive logic and theme labels from the pinned collection's declared
theories. The `reference`, `reference-cvc5` and `klause-reference*` recipes select
the v2 logics. The bounded `klause-reference*` recipes cap SMT suites at eight cases
each.

`sweep`, `smt-ground-v1` and `smt-ground-sweep-v1` retain historical datatype
selections and their catalog identities. The historical vendored controls are available
with [their original cohort](https://github.com/Eignex/klause/blob/06ec98c9fd5cc790525f50051678e3ae9fec22c9/klause-bench/sets/smt-qf-witness-v1.txt).
Both sweep cohorts enumerate their cases so redrawing the thematic sets leaves
their membership fixed.

`lab/source-identity.json` accepts `cases` containing at most eight selected
single-model corpus inputs and their packed hashes. It verifies each lab-fetched
input and records its decoded SHA-256 and byte count without parsing or solving it.

`MpsLpAdmission` inspects hash-pinned sources without search. Its optional
`input-mib=1..64` sets the decoded input cap (default 16 MiB). The 20-second deadline
starts after decoding and MPS parsing; the 1.65-billion work allowance covers finite
pipeline preparation. Retained preparation metadata identifies incomplete models
before optional recipe and shape inspection. Containing lab wall and memory limits
cover the complete diagnostic.

`FinitePortfolioLpCapture` records bounded queries from an ordinary finite portfolio.
Its lab profile build requires both `:klause-cli:installJvmDist` and `:klause-bench:installDist`
because provenance includes the installed CLI distribution.
Select `portfolio-policy=ordinary|retained|complete`; omitted policy retains the companion preset.
The ordinary preset requires `handoff=false` and leaves algorithm controls at source defaults.
`portfolio-progress=false` disables progress logging; its default is `true`.
Its `capture-route=SESSION|SCOPED_FLOAT|SCOPED_CONTINUATION|any` filter selects the
query boundary to retain; `capture-worker=bt/lp-default|any` selects its worker.
The worker filter applies before the bounded metadata and owner budgets.
Reports separate all callbacks, selected-worker callbacks, unselected callbacks and dropped selected metadata.
The containing timeout includes setup, observation and retirement.
`capture-mode=joint-before` runs the standalone joint owner with a four-second producer
grant and at most four snapshots. A retained rejected ray does not stop capture after
another ray passes the complete kernel check. `missingBoundSideObserved` records the
rejection history; `stoppedOnUnresolvedMissingSide` identifies an unresolved matching
rejection that stopped the producer. Snapshot and source-journal limits remain separate.
`capture-mode=joint-ordinary handoff=true` observes the actual finite portfolio's
ordinary pre-incumbent companion with complete proof-worker coverage and progress
logging disabled. It records bounded exact proposals, selected refutation roots,
cited support and query/publication dispositions in `joint-repair.jsonl`; it retains
no LP snapshots. Observation spends the existing four-second companion lifetime
and source funding. `result.json` retains capture counters and callback time, which
is included in containing execution and core capture time. This diagnostic grants
no production performance or source-verdict authority.
`capture-mode=joint-handoff handoff=true` retains the same bounded proposal journal
with ordinary binary-only admission and the after-incumbent gate enabled. It uses
fixed repair, complete proof-worker coverage at share 0.5, and quiet logging.
`source-refutation-center-step=true|false` is accepted in `joint-ordinary` and `joint-handoff` modes
and forwards the source option to that producer. Omission leaves its default false.
The existing observation and companion limits apply.
`capture-guidance=true captures=0` records bounded native guide adoption and branch
observations without retaining LP queries. The preference flag describes configured
precedence; it does not compare a counterfactual value order. Last-read scalar cutoffs
are separate from exact cutoff context, which this observer does not capture.

`satcomp-xor-v1` selects 17 hash-pinned graph-parity CNFs from the SAT Competition,
including original and camouflaged encodings.

`scripts/capture-corpus-index.sh` accepts `select` filters in a lab profile job. It writes complete
input indexes, selected source hashes and provenance under `$OUT` without running a solver.
The installed index generator reads the selection JSONL and verifies each copied source; no JSON shell tool is required.

The JVM lab manifests declare the installed distributions, compiler assets, scripts, frozen problem sets, fixtures and Git metadata
needed in private workspaces. The lab computes planner identities against the complete verified build before
copying those paths. Compiler verification receipts live beside private worktrees, use fresh inode/change-time
and directory membership checks, and expire with the worker session. Unsupported filesystems hash the bytes.

A standalone `cp` control sets both `param.bt-arm=LABEL` and `param.arms=1`.
Named recipes repeat across the configured worker slots otherwise. Check the
emitted `arm.*` entries to verify the actual worker count before comparing controls.

Set the bench request's `verbose=false` to suppress CLI progress logging while
retaining companion parameters. `verbose=true` requests logging; omission infers it
from those parameters. Quiet comparisons also use `debug=false`,
`param.portfolio-progress=false` and `harness-jfr=false`. CLI statistics remain enabled.

## Private rebuild qualification capture

Enable `param.root-simplification=true` and
`param.root-rebuild-capture-visits=8192` with explicit containing
`param.inprocessing-work` and `param.inprocessing-root-work` grants. The opt-in scan
runs after stable-ID simplification at eligible scheduled roots and shares I2's work,
cooldown and debt controls. Keep capture disabled as an equal-total-allowance control.
`nativeInprocessRootRebuildComplete` counts full views; `Partial` and `Unsupported`
withhold conclusions. `ProgressPins` excludes the original baked-root facts.
`StableRemoved`/`StableShortened` count changes already handled without elimination;
`NewCandidates` counts unfixed columns newly meeting the non-growing resolvent-pair
proxy described in [the contract](../docs/07-presolve.md#private-worker-qualification).
It does not build resolvents or qualify objectives, arithmetic passes or learned imports.
Aggregated views can revisit the same facts. `ScratchBytes` is cumulative modeled
array allocation, not a peak; a view uses at most `18 * floor(visits / 10)` primitive
bytes and retains no capture buffers. `CaptureWork` is included in root `Work` and
worker work, not additional work to sum. Tiny grants may leave every scan partial.

Qualification compares the same hashed source, seed, runtime, physical allocation
and containing allowances with stable-ID work alone. Production activation requires
the [private generation contract](../docs/07-presolve.md#private-worker-qualification),
bounded ownership/reclamation, compatible consuming workers and a benefit after
all lifecycle costs. A lack of new candidates describes only that complete
propositional control. Unsupported/partial views need an applicability or grant
diagnosis; these observations do not retire the rebuilding objective.

`lab/integer-authority-cuts.json` pairs fixed-node numerical frontier runs on
seeded OPB cycle packing and matching cardinality sources. It records the root
bound, cut work, checked frontier outcome and source bytes. Select `shapes`,
`seeds` and `node-limit`. `aggregate=false` admits ordinary row cuts only.
`incumbent=false` starts without the matching or stable-set witness.

## Build and run

Lab workers seed the wrapper-pinned Gradle distribution through the JDK release-asset transport
described in the lab's [run guide](https://github.com/Eignex/eignex-lab/blob/main/docs/runs.md).
JVM CI exercises the pinned Gradle and SDK release assets with
`bash klause-bench/scripts/run-verified-gradle.sh GRADLE_ARGUMENTS...`. This CI/manual entry point
requires Linux, `gh`, `sha256sum` and the JDK archive tool. It checks the Gradle asset against the wrapper
version and SHA-256, verifies every SDK artifact, and extracts only verified bytes into a private
temporary directory removed after Gradle exits, with daemon reuse disabled for that distribution.
It keeps the caller's Gradle dependency cache. The JVM coverage step opts into one refreshed Gradle
retry when the `buildSrc` plugin classpath reports missing Kotlin POMs before any task starts and
each reported Plugin Portal POM responds with HTTP 200.
Lab workers use their JDK transport and do not invoke this shell entry point.

Gradle stages the checksum-pinned Lab Bench SDK `0.1.1` through the public GitHub release-asset API using the JDK.
The SDK supplies the shared workspace checksum cache used for input and build provenance.
Verified artifacts are cached under `GRADLE_USER_HOME/caches/eignex/lab-bench-sdk`, shared across fresh
checkouts and protected by a file lock. Checksums are verified before reuse. Transient download failures
allow three attempts with one- and two-second backoffs, 10-second connection and 30-second read timeouts.
Rate limits and server retry directives stop automatic retries. CI supplies `GITHUB_TOKEN` to authenticate
release API requests; credentials are omitted from requests to redirected asset hosts.
This dependency resolution needs no external HTTP tool. Offline builds require verified cached artifacts.
An explicit `-PlabBenchRepository=URL` selects another repository. To prepare a local repository with
the command-line client, run `bash klause-bench/scripts/stage-lab-sdk.sh DIRECTORY` and pass
`-PlabBenchRepository=file://ABSOLUTE_DIRECTORY` to Gradle.

Ordinary single-core mixed clausal satisfaction admits a bounded automatic private
parity trial. `param.private-rebuild-work=0` disables it. Mixed private views require at least
16 free coordinates for automatic admission; complete affine views use the ordinary
rank and coverage requirements. `AutomaticDeclinedSmallMixed` reports a funded
discovery followed by canonical fallback, without preparing or opening a consumer.
`param.private-rebuild-bytes` bounds private modeled storage independently of canonical
learned-memory scratch; an explicit shared scratch limit also bounds private storage
unless a private limit is supplied.

`param.private-rebuild-work=-1` requests automatic parity admission within a
4,194,304-work grant and the configured scratch grant. It makes one initial-root
attempt on the structurally admitted Boolean cohort; see the
[admission contract](../docs/07-presolve.md#private-worker-qualification).
Use explicit zero as the canonical control; ordinary default admission follows the
source policy above.

`param.private-rebuild-work=65536` selects a bounded private Boolean satisfaction
trial after new global root pins or an owned learned equivalence, with source reduction and a fresh consuming
worker. Direct backtrack parameters default to zero. `ProgressPins` excludes baked-root facts;
`RootScanWork` and `RootScanNanos` retain the eligibility cost. An unchanged
baked root without a captured equivalence keeps its canonical traversal.
`BinaryScanWork` and `BinaryScanNanos` retain bounded discovery costs;
`BinaryRelations` counts captured reciprocal implications and `EquivalentColumns`
counts actual signed source substitutions. Discovery accepts only owned global
binary learning and checks at most 128 binaries within 32,768 work per observation.
`BinaryHistoryWork` and `BinaryHistoryBytes` retain the fixed history's initialization
and primitive storage. At most 32 relations are attempted in one worker. Its history
and the 16 KiB discovery scratch model spend the existing byte grant.
`TrialWork` retains retired trial decision and propagation work; `ChargedWork`
reports the cumulative private allowance spent. These work
counters are subsets of worker work, not additional totals to sum. Missing relations
after a bounded scan do not establish an absence of opportunities.
Private discovery and preparation debit the containing worker separately from
canonical propagation counters.
Use the same source, engine, presolve, seeds, processors, heap, containing allowance
and deadline in the zero/trial arms. `nativePrivateRebuildAttempts`, `Consumers`,
`Eliminated`, `SourceAccepted`, `RefutationDeferred`, `Declined` and `Retired`
separate preparation from consumption, canonical publication and fallback.
`PassStopped` identifies usable generations that retain completed pivots after
the local BVE cap; later preparation and checks still obey the containing cap.
`DeclinedUnsupported*` and `DeclinedMemory` identify integration refusals.
`DeclinedPassStoppedEmpty` and `DeclinedPassCompleteEmpty` distinguish a local
cap from a completed bounded pass with no elimination; neither excludes other
structural opportunities. `DeclinedGrowthProxy` records a completed cheap
count/literal-volume admission refusal; tautology or duplicate savings can
still make other eliminations useful.
`AdmittedColumns` counts the initial pivot set for successful generations;
the private BVE pass protects other columns rather than analyzing their pivots.
`BveIndexedFactors` and `BveSourceFactors` compare the indexed neighborhood with
the pinned source; an equivalence-only trial reports zero BVE factors. A single admitted pivot indexes only its incident rows;
multiple pivots use the full database. `ReusedSourceClauses` counts unchanged
immutable inputs retained during pinning; later elimination can remove them.
All scan and source-index transport work remains in preparation.
Preparation, opening, trial, reconstruction, check and retirement timings have
separate counters. The private coordinator ledger includes charged preparation,
reconstruction and checks; do not add those work subsets again. `ModeledPrivateBytes` excludes the canonical
worker, headers and allocator overhead; it is not RSS or a simultaneous heap peak.
The canonical worker retains its warm state during the trial. A private refutation
resumes it and supplies no independently checked source proof. This control alone
does not qualify automatic production activation or complete source-cost benefit.
`WarmClausesRetained` counts canonical learned-store slots, including logically retired
entries awaiting compaction; it is not an active-clause count.
`WarmClausesCopied` and `WarmClauseLiterals` count bounded copies of owned global
learning over retained columns. `WarmClauseWork` and `WarmClauseNanos` are subsets
of preparation, not additional totals. Copies spend unused local BVE allowance
and the remaining modeled scratch grant; canonical learning and exchange state
remain owned by canonical.
`BakeConstructionEntries` and `BakePropagationWork` expose the private root bake;
both debit the containing allowance and are preparation subsets.
`OpeningConstructionWork` reserves the fresh consumer's setup visits in the same
allowance. Reconstruction retains its source-entry charge and raises it when the
actual replay descriptors and composed sample copies require more work.
`MappingPreparationWork` includes descriptor ownership copies in preparation;
their modeled storage also joins `ModeledPrivateBytes`.
`WarmClausesTranslated` counts copied consequences transported through eliminated
columns. Translation follows the captured BVE parents with one bounded resolvent
per input and pivot, or a pure-value substitution. `WarmProjectionScratchBytes`
records its conservative 16 KiB scratch reservation inside the existing byte grant;
it joins `ModeledPrivateBytes` and is not additional live retained storage or RSS.
Projection work remains inside `WarmClauseWork` and preparation. Tautological,
wide or unsupported selected translations contribute no copied consequence.
`WarmClauseNormalizationWork` records the final input-normalization reservation;
it is a subset of transfer and preparation work, rather than another total to add.


Private parity discovery reports `ParityDiscoveryWork`, `ParityDiscoveryNanos`,
`ParityRows` and `ParityPins`. Rows count encodings after global pin substitution;
Satisfied clauses and false fixed literals are resolved against the captured root snapshot.
A dimension-only memory refusal can precede table allocation and discovery work.
Discovery work is a subset of `ChargedWork`,
separate from canonical root propagation and later `PreparationWork`.
`ParitySourceRows` and `ParitySourceLiterals` count short source equations posted
beside the reduced basis in mixed consumers. Their storage and propagation spend
the existing private grants.
`ParityGenerationPins` counts proved pins in a prepared private model;
`Consumers` confirms that its worker opened.
`ParityAffineColumns` and `ParityAffineFreeColumns` describe a fully covered
captured affine basis. `AffineGenerationColumns` and `AffineGenerationFreeColumns`
count its coordinates in a prepared model. These private pivot slots require
affine reconstruction and cannot receive unprojected canonical learned clauses.
`ParityBasisColumns` reports the captured linear rank. `ParityCoveredSourceClauses`
includes complete encodings and clauses justified by captured global root facts. `ParityReducedRows`, `ParityReducedLiterals` and
`ParityCoveredClauses` identify a prepared mixed Clause/Xor view with original
coordinate meanings; they do not count eliminated columns.
`ParityTriangularRows` counts forward-eliminated rows selected per pivot in that
reduced basis; the remaining rows use free-coordinate expansion. Both
representations and their selection spend the existing private grants.
`ParityJointFactors` identifies funded joint affine kernels. `ParityJointModeledBytes`
is included in `ModeledPrivateBytes`; `ParityJointInitializationWork` counts completed
cache initialization inside trial propagation work. `OpeningPropagationWork` is also
a trial-work subset, including a consumer whose opening stops before publication. Joint `Fires`, `Resets`,
`InsertedRows`, `Reductions`, `Pins`, `Conflicts` and `WideReasons` retain primitive
per-consumer observations through retirement. `ExpressionRowsUpdated` counts completed
residual-expression reductions; `ExpressionRowsSkipped` counts expressions without the
new fact's pivot. A wide pin reason withholds that deduction.
`ParityPreferredFreeColumns` reports the admitted free-coordinate selection list. Coverage declines name
incomplete or extra binary/ternary groups and unsupported clause widths (8 includes
larger widths). Such a miss can retain proved global pins or a mixed view.
`ParityWorkspaceBytes` is the maximum modeled table/matrix/snapshot workspace
within one private coordinator, rather than RSS or cumulative allocation.
`ParityDeclinedPartial`, `Memory`, `NoRows`, `NoPins` and
`RefutationDeferred` retain unsupported or incomplete outcomes. A derived
contradiction supplies no checked source proof. Consumer witnesses still require
reconstruction and complete canonical source checks.

Run from the repository root with JDK 25 or newer:

```sh
./gradlew :klause-cli:installJvmDist :klause-bench:installDist
cd klause-bench
./build/install/klause-bench/bin/klause-bench list
./build/install/klause-bench/bin/klause-bench select suite=dimacs-core files=true features=true
./build/install/klause-bench/bin/klause-bench solve-one suite=dimacs-core problem=php4 timeout=1000 out=/tmp/php4
```

Rebuild `:klause-cli:installJvmDist` after CLI or solver changes: `solve-one` runs
that installed CLI as a subprocess. `:klause-cli:installDist` does not refresh it.
The installed bench launcher uses `klause-bench` as its working directory.
For source-tree commands, use
`./gradlew :klause-bench:bench --args="select suite=dimacs-core"` from the repository
root; `-Dklause.*` properties are forwarded to the bench JVM.

## Select and solve

`list [suite]` lists suites or their problems. `select` emits JSON lines containing
the `suite` and `problem` identities accepted by `solve-one`.
`files=true` adds resolved model/data/include paths; `features=true` adds structural
classification. Fetched suites download their corpus during resolution, with progress
on stderr so stdout retains selection JSON lines.

MPS subprocess resolution scans objective declarations and direction with bounded
retained memory. Full parsing and lowering are deferred until an in-process consumer
requests the model or objective. Classification counts a declared constant objective
as optimization, matching the CLI source operation.

The installed CLI reads LP and AMPL NL from the original files and reports
their objective direction. Planning uses catalog objective metadata. AMPL NL
includes both ASCII and IEEE binary inputs. Records retain declaration-order
coordinates and the CLI's reported symbolic objective text when applicable.
Select the producer fixtures with `suite=lp-producer-v1,ampl-nl-producer-v1`.

MiniZinc subprocess resolution compiles to FlatZinc and scans its solve directive.
Model construction, objective lowering and search-annotation conversion belong to
lazy in-process access. Comments, strings and nested annotations do not supply
objective directives.

| Selection filter | Purpose |
|---|---|
| `suite=a,b` | Restrict suites; `core` expands to the in-process core |
| `set=a,b` | Select named sets from [sets/](sets/); `suite=` intersects membership |
| `kind=cop\|csp`, `category=SAT,UNSAT,CSP,OPTIMIZATION,…` | Filter objective kind or category |
| `tag=a,b`, `name=<glob>[,…]` | Filter tags or names; name patterns are ORed |
| `per-family=N`, `max=N`, `seed=N` | Cap and deterministically sample selection |
| `balance=format` | Distribute the overall cap across formats |

Named sets contain one `<suite>/<problem>` per line; `@name` includes another set
and `#` starts a comment. They bypass default suite family caps.

`suite=maxsat-maxcut` selects the [MaxSAT LIB weighted MaxCut family](https://www.cs.toronto.edu/maxsat-lib/maxsat-instances/master-set/weighted/maxcut/)
from its compact archive. Names include `dimacs_mod/MANN_a9.clq` and
`random/max_cut_60_500_9.asc`; model hashes identify the fetched bytes in lab records.

`suite=maxsat-haplotyping` resolves the original MSE 2024
`haplotyping-pedigrees_wt-ped2.B.recomb1-0.01-3` source through selected ZIP ranges.
It requires a uniquely named member and a pinned SHA-256 of the decompressed source.
HTTP ranges require matching coordinates, length and a stable strong ETag; a full
response is rejected. Acquisition admits 32 MiB of requested range bytes, eight
64 KiB cached blocks, a 16 MiB packed member and 64 MiB of original bytes. XZ
decoding has a 64 MiB memory limit. Selection reads the central directory and the
chosen local header; unrelated members stay packed at the source. Range transport
does not retry internally. Retain failed acquisition and checking within the lab's
containing allowance. These limits do not change solver grants or source semantics.

For retained JFR captures, submit `lab/jfr-summary.json` through `lab run` with
`bench.request.parameters` containing `source` (the job/artifact label), `sha256`
and exactly one of `gzip-base64` or `zstd-base64` (at most 2 MiB encoded). Decoding
streams at most 16 MiB and checks the raw capture hash; Zstandard windows are limited
to 8 MiB. The SDK transports the payload in the frozen case file. The JDK recording reader verifies the capture hash and streams sampled stacks
on the lab worker, limiting method aggregation to 32 frames per sample and 100,000
distinct methods. Capture truncation and the analysis depth limit are reported
separately. Large captures must not be passed through profile arguments:
the generated shell command is subject to the operating system's argument-size limit.
Optional `events=true` also extracts the selected phase, IO, GC, CPU, compilation,
contention and sampled-stack events into `harness-events.jsonl` on the worker,
retaining the original recording scope in its header. Event timestamps establish
order; file order need not be chronological. Recording thresholds and retention
settings still apply. Event-type IDs, active settings and recording-loss/shutdown
events are retained when present, so missing events need not be mistaken for disabled capture.
Unrepresentable temporal values are `null`, with their field paths listed in
`unavailableTemporalFields`; finite durations retain signed nanosecond precision.
The raw hash-checked capture and sampled summary survive
event-extraction failure, with an error artifact and failed analysis result.
Decoding and both analysis passes spend the containing case/job allowance; no solver runs.

`param.ls-phase-times=true` also reports `lsObjectiveScoring.*`. `plain` and
`functional` count the selected objective views; `maintained` counts index-preparation
bypasses for functional views using maintained linear terms. `declined` and `prepared` count terminal Boolean
index preparation outcomes. `indexed` and `generic` count completed candidate scores
through the Boolean index and generic functional evaluator. Paused preparation and
cancelled scoring do not count as completed outcomes. Counts accumulate across live
states and workers; they establish execution, not a checked point or performance gain.

`solve-one suite=ID problem=NAME out=DIR` accepts these controls:

| Option | Purpose |
|---|---|
| `timeout=MS`, `solver-seed=N`, `processors=N` | Solver deadline, seed and processor count |
| `engine=fixed\|cp\|mixed\|ls\|alns` | CLI engine; omitted uses the CLI default |
| `lp=off\|conservative\|default\|aggressive[±id…]` | LP ceiling and technique overrides |
| `presolve=off\|conservative\|default\|aggressive[,±pass…]` | Presolve emphasis and pass overrides |
| `exact=true\|false`, `param=key=value` | Exact mode and repeatable CLI parameters |
| `complete-assignment=true\|false` | Opt-in bounded complete integer/Boolean FlatZinc coordinates as witness comments |

Each run writes `<problem>.json` and the solver stdout under `out`, including failed
loads and solves. Stdout goes to `<problem>.out`, or to `diagnostics/cli.stdout` when a
diagnostic capture parameter is set. Records retain solver reports, statistics, source hashes,
installed-build identity and available witnesses. Inspect the JSON record even
when the bench process exits successfully. Independent source validation runs in
the lab; the bench records `validationPolicy=reported-result-v1`.

Solver stdout is written to disk as the bench reads it. The record takes its
MiniZinc objective and witness from the last complete solution frame. An unfinished
frame stays in the output artifact for diagnosis.
For a floating-point MiniZinc solution, `finalWitness` retains the native FlatZinc
decimals and coordinate comments. `objective` carries the native numerical value
and `exactObjective` carries the rational exact-coordinate report when available.
The `finalModelOutputArtifact` statistic names the rendered `<problem>.model.dzn`
with model names and aliases. The rendering may round numbers.

Failed MiniZinc identity queries retain `compilerDiscovery` evidence separately
from an accepted `compilerIdentity`. `solve.log` retains query lifecycle receipts,
including the option, executable hash, startup/wait/cleanup times, exit and cancellation.
Process CPU time is best effort and stays null when unavailable. Startup spends the
existing ten-second query allowance; the containing case/job deadline still applies.

Subprocess stderr is drained in fixed-size chunks. Records retain at most 16 Ki
characters of normalized stderr, with `stderrComplete` true only for an untruncated
stream that reached EOF without a forced kill or drain failure. Refusal and crash
classification scans the whole stream incrementally; diagnostic summaries have a
separate 2,000-character bound and report `diagnosticsTruncated` when exceeded.

When capture is configured, `cli.stderr` preserves raw bytes independently of the
record prefix. `stderrCapture` in the record and `cli.stderr.json` beside the artifact
report `bytesRead`, `eof`, `recordTruncated`, `diagnosticsTruncated`, `processKilled`,
`drainTimedOut`, `artifactRequested`, `artifactComplete` and any `readFailure`,
`artifactFailure` or `metadataFailure`. Artifact write failures preserve draining and
classification. Cleanup waits at most two seconds for the stderr reader; a timed-out
reader gets asynchronous close and incomplete metadata. Failed invocations retain
their exit status, partial output and capture metadata in error records. Trace
comparisons require `artifactComplete=true` in the completion marker, rather than
the record prefix; killed or failed captures cannot establish full-trace equality.
Complete artifact capture certifies emitted bytes, not successful solving or logical
termination. Check the recorded process exit and producer termination events too.

`complete-assignment=true` also works in lab request parameters and stays off by
default. The final witness preserves its framed comments. Retain
`report/model.fzn`, `model.ozn`, the native output and compiler identity with the
witness. Hidden coordinates require a complete block and an independent check.

## Run through eignex-lab

The [lab repository](https://github.com/Eignex/eignex-lab) owns submission, execution
and artifact collection. The adapter manifest is [lab/bench.json](lab/bench.json).
Its build tasks install the CLI, CLI benchmark driver and pinned MiniZinc runtime:

```sh
./gradlew :klause-cli:installJvmDist :klause-bench:installCliHarness :klause-bench:prepareLabRuntime
```

The adapter supports macOS ARM64/x86_64 and Linux x86_64 with JDK 25.
Preparation stages the checksum-pinned MiniZinc 2.10.1 compiler for its host;
prepared cases retain that host's platform and architecture requirements.
Resource recordings require GNU time (`gtime` from Homebrew's `gnu-time` package on macOS).
Lab source builds disable JVM incremental-compilation indexes because each build
starts from a fresh source tree and the lab reuses complete verified distributions.
Developer and CI builds retain their incremental-compilation settings.
The status sweep carries no placement tags. The `klause-reference*` recipes keep `tags: ["local"]`.
Compiler tree identity is shared within one plan; each case execution verifies its pinned tree again.
Include trees are scanned when each workload is planned.

Corpus files with names outside the lab's portable path contract are staged in
`klause-bench/build/lab-inputs` under their decoded content hash. Plans declare the
plain staged file, with a packed sibling when the source is compressed. Selection
identities stay fixed. Private workspace cleanup removes these staged files.
Report filenames escape nonportable characters; records retain original problem identities.
Each case keeps its solve record once, as `details` in `result.json`, and the solver stdout once,
as `report/cli.stdout`.
A minimal lab request is:

```json
{
  "repository": "Eignex/klause",
  "base": {"ref": "COMMIT_SHA"},
  "bench": {
    "manifest": "klause-bench/lab/bench.json",
    "request": {"parameters": {
      "suite": "dimacs-core", "name": "php4", "timeout-ms": "1000"
    }}
  }
}
```

Lab parameters use `timeout-ms`; direct `solve-one` uses `timeout`.
`engines`, `solver-seeds` and `repeats` expand cases. Use `param.NAME` for CLI
parameters, `bench.sourceValidation` for independent source checks and
`bench.runTimeoutSec` for the whole job's active-time limit.
Use `param.root-simplification=true`, `param.root-simplify-batch=N`,
`param.root-probe-batch=N` and `param.root-probe-work=N` with the existing
`param.inprocessing-cadence=N` for opt-in stable-ID root controls. Zero probe
batch disables probing. Keep the unchanged SAT preset and general backtrack controls
in comparisons.

`param.inprocessing-work=N` contains each scheduled slice; the `inprocessing-root-work`,
`inprocessing-probe-work`, `inprocessing-subsume-work` and `inprocessing-vivify-work`
parameters separately cap its classes in propagation-work units. Zero withholds work.
`param.inprocessing-interval=N` and `param.inprocessing-growth=N` request work at
natural roots; `param.inprocessing-cooldown=N` requires non-inprocessing work after
an attempt, including restart requests. These triggers default to zero/off and
the additional ceilings default to unlimited. Record class diagnostics alongside
the containing propagation work and learned lifecycle; their work subsets and S4
family credits must not be summed as independent benefit.

Inside `bench.request.parameters`, a CLI setting is `param.NAME`. A lab `configs`
override targets an adapter parameter with its own `param.` prefix, so overriding
that setting uses `param.param.NAME`. Retain the actual CLI command as the consumed
configuration; a problem-level case identity can be shared by several arms.

Ordinary JVM CLI cases accept `jvm-tier=1|4`. Use `param.jvm-tier` in a lab
configuration to compare tiers on the same installed distribution. The adapter
appends the override to the solver JVM's launcher options and retains it in the
case record. The preflight keeps the installation's launcher default. An omitted
tier uses the installed launcher options.

Profile mains live in [bench/profile/](src/main/kotlin/com/eignex/klause/bench/profile/)
and run as lab profile jobs; consult the selected main for its arguments and
retain its output through `$OUT`.

Suite measurements `jfr`, `compilation` and `compilation+log` retain the CLI recording
and write CPU, allocation and runtime-event summaries to `cases/N/out/solve.log`.
Recordings capture up to 128 stack frames. Clock-conversion summaries retain up to
32 frames per sampled caller chain and mark capture truncation.
Class-loading events retain triggering callers for cold class-footprint diagnosis.
Summary generation runs in the bench process after CLI exit, outside the subprocess
`elapsedMs` and GNU time metrics and inside the containing case and job allowances.
These instrumented captures support attribution; use separate uninstrumented controls
for performance comparisons.

Runtime comparison identity canonicalizes the managed `out/report/cli.jfr` output
destination in the CLI arguments. Recording settings and other JVM arguments remain
part of that identity; raw provenance retains the complete destination.

Profile reflection reads the session's nullable retained propagation owner through
`LivePropagationState`; live-only probes fail explicitly after release. Captures retain bounded diagnostic traces
and lifetime totals without retaining the propagation owner after retirement.

For repeatable finite portfolio diagnostics, use one processor, a fixed solver seed,
`param.portfolio-work=N` and explicit `param.slice-work`, `param.slice-max-work` and
`param.slice-growth` settings. The containing timeout is an emergency stop. Keep it
large enough for the work limit to finish, then compare the `portfolio ` event lines
in retained CLI stderr across repeats. The bench enables verbose output for this
option. Use `presolve=off` or freeze prepared inputs separately: this scheduler
control does not replace source preparation policy. Retain source hashes, effective parameters and installed build/runtime
provenance with the traces. Compare logical events separately from physical timing,
and report an emergency-interrupted last segment as partial. Default scheduling,
parallel deterministic batches and throughput qualification remain separate controls.

This repository owns catalog selection, runtime configuration and build/launch recipes.

`lab/native-lp.json` selects original MPS or SMT-LIB inputs through the same planner and runs
the Linux x86_64 Native CLI with one processor. Its solve records use the ordinary
independent source-check protocol, with the output dialect selected from the source
format. Native executable and ELF dependency hashes
identify that runtime; the executing JVM harness has a separate byte identity.
`heap-mib` and JVM GC flags do not describe the Native process. Comparison controls
record the Native compiled GC policy, the containing memory grant and the harness's
512-MiB heap separately. `nativeAdapterElapsedNs` includes input verification,
source decoding, identity capture, CLI execution and witness decoding. Keep that
containing observation separate from CLI elapsed time and lab preparation/checking
receipts. Only `none` and `resources` measurement modes are supported. Independent
point checks do not certify Native optimality or infeasibility claims.

`lab/library-lp-jvm.json` and `lab/library-lp-native.json` qualify the public baked
`BacktrackSolver` library consumer separately from CLI source routing. The caller
parses original MPS bytes with `toProblem` under zero feasibility tolerance, uses
production LP dependencies and the `satOptimized` preset with 1000 instructions, and
checks the returned point with `checkMpsWitness` in original named coordinates before
rendering it for the independent lab checker. It reports feasible points without
upgrading solver statuses to source proofs.
The subprocess includes parsing, exact lowering, baking, solving and source checking;
the adapter also records source verification, runtime hashing and output decoding.
Platform series, executable/library identities and runtime controls remain separate.
Comparison fingerprints reuse `ComparisonProvenance` for the executing adapter and
dependencies. JVM library callers also retain their compiled caller classes and an
explicitly ordered classpath. Native caller source hashes identify the harness
compiled into the separately hashed executable; its machine code remains part of
that executable. Retained source and runtime identities accompany both series.
Compressed corpus storage is decoded through the ordinary source-invocation path,
which charges decoding to the remaining source budget and preserves the packed input.
JVM staged-file identities live in `report/jvm-profile-files.json`; the record binds
that full manifest by digest instead of repeating thousands of class entries.
Combined Linux LP preparation finishes Native linking before compiling the JVM library
and harness. The ordering keeps the Native compiler ahead of retained JVM compiler
state without changing compiler flags or preparation resource caps.
`lp-lifecycle-reuse-v1` selects the original mixed-integer `egout` MPS at the same
pinned HiGHS revision, separately from the frozen overflow and held-out cohorts.

`lab/recipes/` contains the lab recipes.

Profiles use `scripts/lab-profile.sh` with a main class as their first argument.
The recipe declares build tasks; the script owns CLI paths, corpus properties and
recording options. After installing the bench, `scripts/draw-sets.sh <features-dir>
<references.csv> <sets-dir> [set,...]` runs the seeded named-set generator.

`bench.profile.CorpusStagingProfile` accepts `suite=ID problem=NAME sha256=HEX
budget-ms=N repeats=2`. It compares packed reads, decoding with hashing, temporary
staging and plain reads in separate fresh JVMs, with repeated operations in each.
Additional `stage-uninstrumented` and `stage-prehashed` children omit JFR. The latter
hashes the source before staging, matching the ordinary bench's identity preparation;
`prehashNanos` and `iterationTotalNanos` retain that cost separately from the source
span. `order=forward|reverse` counterbalances control order across lab configurations.
The parent verifies the original plain-byte hash and records materialization,
filesystem and build identities. OS cache state is uncontrolled and preceded by
identity reads/materialization. Each first operation uses a fresh JVM; JFR can
precondition runtime facilities in instrumented controls. Per-operation
wall/thread CPU, staging, verification and cleanup timings, failed attempts and
child JFR captures diagnose source costs. The profile runs no solver and makes no
throughput or useful-solve-time claim. Use ordinary same-machine paired lab rows
at the same whole-source allowance for qualification, retaining setup, failures
and cleanup along with declared cache conditions.
`lab/staging.json` uses the same diagnostic with frozen lab-published inputs.
Submit `timeout-ms` (at most 10,000) and `inputs`, a JSON array of `suite`, `problem`,
`format`, `path`, `packedSha256` and `plainSha256` objects copied from retained source
records. The planner declares those exact corpus paths and hashes; it performs no
catalog discovery. Each accepted row retains all modes on its one worker attempt.
An optional `order` request selects `forward` or `reverse`; both retain the same
source comparison identity. Child samples and JVM launcher output use separate
files.
`staging-target=cache|temporary` selects the corpus cache or JVM temporary directory
for diagnostic staging. Cross this control with both mode orders in paired rows.
Parent identity preparation uses the cache for either target; its cost and filesystem
remain separate from the trial destination. Trial samples retain the selected path,
and filesystem identities describe the actual source, control and staging stores.
`staging-buffer-kib=8|64` varies the diagnostic IO chunk size while keeping parent
identity preparation and hash verification unchanged. The default is 8 KiB.
Both sizes check the containing deadline between bounded reads and writes and
retain partial-output cleanup; every sample records the actual byte count.
This manifest omits MiniZinc provisioning and supports compressed file-backed
sources only.
IO event extracts are written after all trials on the lab worker. They retain
recording-threshold omissions and overlapping event scopes explicitly; absent
events do not establish zero IO cost.

Catalog plans deliver plain corpus files. On frozen packed inputs, JVM CLI solves accept
`source-staging=cache|temporary` for compressed input copies. The default is `cache`.
Decoding, staging and cleanup spend the same source allowance
for either choice. The comparison record retains the policy, actual staging root
and CLI arguments. Identity preparation, checking and reporting remain in case/job
costs outside the source invocation; comparing invocation times alone omits them.
WCNF subprocess operation metadata selects minimization without building a second
weighted model in the harness. In-process consumers build the model and its exact
penalty objective together on first access. The CLI parses and validates its original
source; original-source hashing and the containing source allowance still apply.
SMT subprocess metadata scans top-level objective commands with bounded storage,
without lowering a second model in the harness. Comments, strings and quoted symbols
do not declare objectives. In-process consumers parse the model and exact objective
on first access; CLI parsing and lowering spend the source invocation's allowance.
`lab/frozen.json` executes the ordinary adapter over `cases`, a JSON array of retained
single-model `BenchCase` templates for DIMACS, WCNF, MPS, OPB or SMT-LIB. Each template retains its
packed corpus path/hash and declares `sourcePlainSha256` in its attributes. Planning
expands ordinary engine/seed/repeat controls from at most eight templates into at
most 128 cases without catalog discovery; execution
verifies both identities and retains failed results. Use cache or temporary staging
for automatic SMT-LIB model requests. Request source validation with
`bench.sourceValidation`, and retain full-cost same-machine paired rows for staging
qualification. The diagnostic prehash uses 8 KiB reads; ordinary identity hashing
uses 64 KiB reads. Both read the full plain source before the invocation timer, but
they do not have identical IO call sizes.

`lab/frozen-mps.json` runs declared MPS benchmarks with the same
CLI-only harness as `lab/bench-mps.json`. Use it to compare frozen MPS sources
without including standalone profiling classes in the adapter build identity.

`scripts/source-eligibility.sh check DESCRIPTOR` applies the same descriptor rules before submission
and checks each stored hash against the committed corpus index. `DESCRIPTOR` is a `cases` array, a bench
request, an experiment or a stored job. Every violation names its case and the record that supplies the
missing identity. With `--manifest`, it reports each case as exposed, eligible or unresolved against an
explicit `source-exposure-v1` manifest kept outside the repository. Sources match only through identical stored or
decoded bytes and recorded relations. Eligibility requires a verified decoded hash and declared
complete coverage of every collection those identities touch. `exposures --use USE --label LABEL
lab-cases.jsonl...` records every retained row as exposure, including failed, unsuitable and no-witness
outcomes. Rows without hashed inputs are recorded as gaps.
Successful `source-identity-v1` receipts contribute verified decoded identities instead of
exposure after their path and stored hash match the declared input; incomplete or mismatched
receipts remain gaps. Hash-only jobs run no solver and establish no applicability or quality.

Roadmap lanes reconcile `sets/roadmap-exposed.txt` and `sets/roadmap-reserved.txt` with an external
versioned exposure manifest before qualification. A reservation names prospective work and supplies
no untouched claim. Record verified stored/decoded identities, known related encodings, provenance,
coverage and gaps; link the manifest and its digest from the owning issue. Unknown history stays unresolved.

Concurrent lanes check current main and open reservation PRs, then merge an issue-identified claim
covering the source and its known related encodings before execution. Move the source to the exposed
set before its first solver run or applicability screen, retaining failed, unsuitable and no-witness
uses in the manifest. Identity-only hashing does not expose a source. Release an unused claim explicitly;
never return an executed source to the reserve.

`lab/frozen-minizinc.json` also accepts plain `.mzn` models and an optional
plain `.dzn` data input with role `data` and attribute `sourceDataPlainSha256`.
Both inputs use declared corpus paths and hashes; planning reads neither source.
Compilation uses the pinned runtime during execution. Models may use its standard
library; external include trees require the ordinary catalog adapter. Execution
verifies the model and data identities and retains compilation and failed-route costs.
Native CLI and public-library adapters require cache staging.

`source-staging=cli` passes the original compressed path to the JVM CLI's existing
streaming decoder. Use `lab/compressed.json` for frozen-source comparisons; it declares
the required `zstd` executable without adding a tool dependency to ordinary frozen runs.
The decoder executable path and SHA-256 are retained; capturing that identity spends
the source preparation allowance. Source hashing before invocation remains unchanged.
`sourcePreparationMs` measures harness preparation for every delivery policy. In CLI
delivery, decompression and decoder retirement belong to `sourceCliMs` and
`sourceInvocationMs`; `sourceDecodeMs` is unavailable, rather than zero, and
`sourceDecodeLocation=cli-frontend` identifies the scope. `sourceCleanupMs` measures
only harness temporary-file cleanup. Frontend loading includes decompression and
parsing and is not an additional disjoint cost. The CLI deadline starts before loading;
its existing subprocess watchdog and descendant cleanup still apply. This control
does not establish cooperative cancellation within a blocked CLI input read.
Compare full invocation and case/job costs at the same allowance and retain the
original-source checks, runtime/decoder identities and declared cache conditions.

Solve records retain monotonic `harness*Ms` phase observations in `stats`, including
model resolution, provenance, invocation and witness handling. Nested phases are
inclusive; do not sum them. Missing phases are unobserved. `harnessCaseMs` covers
the JVM child adapter through comparison-record assembly, excluding JVM startup,
parent verification, final record encoding/write and lab staging/publication.
The existing source and subprocess timing boundaries remain separate. Harness
instrumentation changes its retained byte fingerprint.

Ordinary installed-CLI cases with `debug=true` also sample the harness calling
thread's CPU time and the harness JVM's GC counters around the source invocation.
`sourceHarnessThreadCpuMs` excludes child solver CPU; `sourceHarnessGcCount` and
`sourceHarnessGcTimeMs` cover the parent JVM, including its other threads. These
also have `sourcePreparation*` and `sourceCleanup*` counterparts. Preparation ends
before invoking the solver, and cleanup starts when retiring the staged directory,
including failed preparation. Plain and CLI-delivered inputs omit cleanup counters.
Counter windows start after probe setup and end during phase/final sampling. The
sequential counter reads do not assign pauses to an individual IO call or establish
device waiting. Collector times can overlap and are not pause durations.
Unsupported, failed or regressing counters are omitted. Observation
setup and preparation sampling spend source preparation time; cleanup sampling
spends cleanup time, and final sampling spends whole-source time.
`sourceObservationSetupMs` and `sourceObservationFinishMs` are included subsets,
not costs to add again. `debug=false` skips these observations.

`harness-jfr=true` records the ordinary JVM CLI adapter's separate 512 MiB harness
JVM into `report/harness.jfr`; the default is false. CLI `measurement` remains a
separate control. The retained harness command and comparison controls identify
the choice. Phase events cover input verification, preflight, model resolution,
objective loading, source hashing, build provenance, source preparation, the CLI
callback and cleanup. Pre-invocation phases stay outside the source allowance and
inside the case/job ceilings. Recording work inside an invocation spends its
unchanged allowance. An aborted preparation phase can include cleanup; nested
phases and JVM events overlap and must not be added as disjoint costs.
After harness exit, the outer adapter extracts selected phase, IO, GC, CPU,
compilation, contention and sampled-stack events into `harness-events.jsonl` on
the lab worker. Raw capture survives extraction failure with an error artifact.
Profile thresholds, sampling, 32-frame extracts and the 128 MiB rolling recording
limit can omit observations. IO call durations include scheduling and GC and do
not identify device wait. Extraction and recording startup/dump costs remain in
the containing case/job cost. Pair with `harness-jfr=false` at the same source,
resource and allowance controls; an instrumented timing does not qualify a speedup.
Native and public-library adapters reject this capture option.

The planner accepts `selections`, a JSON-encoded list of independent selector maps,
merged without duplicate catalog identities. Paired experiments use lab `configs`,
`grid` and `repeats`: `ref` selects a revision and `param.<key>` overrides an adapter
request key. Single-engine requests publish comparison identities independent of
engine; multi-engine requests retain engine in that identity. Reference-only recipes
use `lab/reference.json`, a portable input-only planner that requires only the bench
installation and JDK 25. It omits the Linux CLI and MiniZinc compiler requirements;
the lab reference backend owns execution and its local toolchain.

These workflows require the agnostic lab coordinator and workers (manifest schema 3).
Reference filtering runs after planning. This planner owns selection caps; the lab
does not refill them after filtering. Independent checkers remain in Eignex Lab.
Bench schedules preserve the explicit `bench.sourceValidation` policy.

The adapter accepts `LAB_CORPUS_MIRROR`, `LAB_CORPUS_MIRROR_WRITE`,
`LAB_CORPUS_KEEP_PACKED` and the preparation-only `LAB_INPUT_SIGNER`, with existing
local corpus settings as fallbacks. No lab-specific dependency is added to the core.

## Rewrite impact controls

Use `param.presolve-structural-impact=65536` for bounded rewrite delta counts and
`param.presolve-preserve-structure=true` for the affine/structural control. Keep
both arms on the same revision, source hashes, preparation work allowance and
containing solve allowance. Pair the representation counts with root propagation,
search work, learned literals, admitted LP nonzeros, local-search consumption and
independent source checks. The counts describe representation rather than benefit;
partial impact observations cannot establish full deltas. Disable the impact scan
in timing controls to separate diagnostic cost.

The existing `xcsp3-core/table-substitution-interior`, `-hole` and
`-outside-reader` controls exercise `presolve=default,+table-substitution`
against the default. They qualify exact optimization-scoped value exclusion,
separately from affine Table-column substitution and structural Table reduction.
Use `portfolio-work` only for compatible mixed/LS worker comparisons, retain its
logical trace, and distinguish emergency interruption from completed work.

## Corpus and build identity

Compressed file inputs are staged with the corpus decoder by default.
`sourcePreparationMs` is deducted from the CLI deadline, and
`sourceInvocationMs` includes preparation, invocation and staged-file retirement.
CLI delivery streams compressed input during the invocation instead.
For SMT input, `complete-assignment=true` stages a single-query protocol wrapper
requesting model production and one model immediately after `check-sat`. Original
commands and source hashes remain unchanged. For augmented inputs,
`compiledInputHashes.smtOriginal` and
`smtEffective` identify the decoded original and invoked bytes. Augmentation reads
at most 16 MiB under the source allowance. Conflicting options, incremental or
ambiguous streams and CLI-decoded compressed inputs run unchanged with an explicit
`smtModelRequest=unsupported` reason and no validation witness. Multiple-query
results retain the last response but supply no single-source validation witness.
The lab checks retained models against original inputs; model requests do not
constitute independent validation. `smtModelRetirementMs` records wrapper cleanup.
`elapsedMs` and process witness times retain their subprocess scope. A spent
preparation allowance supplies no solver verdict. Plain source digests and frozen
compressed input identities remain available for independent checking.

`corpus status` lists cached collections, `corpus gc` applies the cache cap and
`corpus compress [path]` compresses supported plain inputs with `zstd` on `PATH`.
The cache defaults to `~/.cache/klause-bench/corpus/`, respecting `XDG_CACHE_HOME`
or `-Dklause.bench.corpusCache`. Set `KLAUSE_BENCH_CORPUS_MAX_GB=N` or
`-Dklause.bench.corpus.maxGb=N` to change its 60 GB cap; `0`/`off` disables eviction.
Prefetch or disable eviction when parallel processes share a cache.
See [MiniZinc setup](../klause-mzn-lib/README.md) for direct MiniZinc runs and the
[smoke corpus](smoke-corpus/README.md) for fixture provenance and licenses.

To reuse installed-build hashes across repeated bench processes, run
`provenance out=/absolute/path/provenance.json` with the installed launcher and set
`KLAUSE_BENCH_PROVENANCE` to that path. Regenerate it after rebuilding or restoring
an installation. Ordinary lab processes also reuse per-file hashes in the existing
private `LAB_WORKSPACE_CACHE`. Every use traverses its current input/provenance
inventory and checks filesystem identity, inode, change time, modification time
and size. Unsupported filesystems and unavailable receipts fall back to reading
the bytes. The checksum cache uses at most 64 MiB including bounded replacement
files; it adds no corpus, solver-result or MiniZinc identity-query cache.

## Weighted objective qualification

`set=weighted-search-qualification-v1` fixes an easy WCNF control, the scheduling
WBO and haplotyping MaxSAT tails, and the weighted `mprime` incumbent control.

The scoped automatic weighted-core source policy is described in
[portfolios](../docs/15-portfolio-scheduling.md#boolean-objective-core-search). Compare the
default run against `param.core-early=false` and `param.core-refinement=none` at
the same source revision, seeds, resources and containing allowance. That control
retains delayed, unrefined core search. Keep actual admission/refinement consumption,
checked outcomes and full preparation/checking/disposal costs; configured policy
alone does not qualify production benefit.

An adapter run requests `sourceValidation=true` and complete assignments; qualification
requires an actual `VALID` receipt bound to the original source, witness, exact
objective, checker and policy. Unsupported or missing checks establish no validation.
Point checks do not certify native lower bounds, optimality or infeasibility.

## Clause sharing accounting

The single-lane work schedule also samples retained clause-sharing memory. CLI arm
records distinguish logical payload, primitive arena/metadata/seen capacity, reference
slots, transient drains, import work and sampling work. Pool samples name one shared
owner; worker samples include native/general learned stores, atom registries and
historical reasons. Individual sampled peaks are not process RSS or concurrent totals.

The lifecycle regressions cover repeated pool compaction with a slow consumer,
retained-session assumption reseeding, fresh-session backing release, suspension,
protected reasons through native/general compaction, and actual satisfaction and
optimization workers consuming peer imports. They preserve the existing use-based
reward drain. Sizing, retention age and targeted delivery are separate experiments.

## Propagation and explanation value

`set=propagation-value-v1` retains scheduling, Table and mixed finite arithmetic
sources plus a native SAT control. The lab request parameter
`propagation-controls=true` with `engines=cp` expands each source/seed/repeat into
ordinary, attributed and historical-Table cases in one repository-owned plan. Case
IDs retain the control suffix, and `pairKey` retains their common source identity.
Explicit attribution/refinement overrides conflict with this paired control.

Queue ordering is a separate control: compare `param.cost-aware-propagation=false|true`
with `param.historical-table-reasons=false` in both arms. Match attribution settings
within that pair, and compare refinement at fixed ordering in a separate pair.
The candidate charges its bounded prefix inspection and stable queue shifts to
propagation work; its fixed family estimates add no timers. Retain the same source,
compiled input, compiler/runtime bytes, seed, recipe and containing allowances.
`nativePropagationSchedule{Dispatches,Bypasses,Forced,Work}` distinguishes
actual ordering opportunities and charged queue cost from later search changes.
They are subsets and events, without a causal-benefit claim.

Compare `param.reason-preflight=false|true` at fixed queue ordering and with
historical Table refinement disabled. Preflight visits belong to total propagation
work; avoided reason attempts do not establish downstream or whole-source benefit.

Use `param.propagation-attribution=true` with
ordinary `engine=cp` or fixed-work single-lane portfolio runs. Compare
`param.historical-table-reasons=false|true` at the same source/revision, preparation,
seed, worker recipe and containing allowance. This exposes the existing historical
Table retry; it changes neither priorities nor its disabled default.

Retain CLI `nativeFactor<Family><Metric>` counters alongside total propagation work, nodes, outcomes,
witnesses and independent source-check receipts. `Work` and `ReasonWork` charge
attempts including interruption; `Support`, `UipReasons`, `Learned`, `Consumed`
and `LaterUseEvents` separate construction from downstream consumption. Eager
reason construction is inside factor cost, and shared family credits overlap.
`Unattributed` and tracking occupancy expose bounded metadata coverage. An admitted
or consumed object alone establishes no whole-source benefit. Include preparation,
checking, unsuccessful work and retirement in the containing comparison; preserve
native verdicts separately from independent checks. A priority trial additionally
needs periodic opportunities preventing starvation and lower total cost or improved
checked outcomes before activation.

## LP capture and replay

Ordinary open-linear controls use `param.open-linear-incremental=true|false` with
the same original sources, seeds, LP ceilings and containing solve allowance.
An arm override uses `param.param.open-linear-incremental`: the outer prefix
selects the adapter parameter.
This combines touched source rows, exact-input decline reuse and explained
interval delivery, including existing affine slack bounds, before the numerical
query. Traversal stage counters expose
source visits and invalidations, interval visits, retained declines and deductions;
LP work and certification counters and whole-process measurements retain the cost
of numerical repair and final completion. The incremental route is the ordinary
default; explicit false selects the comparison control.

`lp-component-split` supplies separable MPS and MiniZinc sources plus
`mzn-linked-8x24` as a connected control. `param.lp-component-split=true|false`
controls component splitting for continuous leaf completion.
`param.lp-component-reuse=true|false` isolates cost-admitted numerical node reuse
from component guidance and private rounding. Its admission observations retain
the child count, modeled child-model storage and shared basis-storage reservation
in `lpPhase_COMPONENT_ADMISSION_*`; sums of reservations are not live memory peaks.
`lpPhase_COMPONENT_LIFECYCLE_*` records child `SOLVED` and `REUSED` counts through
the existing route ledger; numerical work, pivots and factors count actual solves.
`SOLVED` counts invocations, including attempts that stop without a result.
`set=lp-component-lifecycle-v1` selects two binary covering MPS sources with direct
additive objectives. Each block needs two selected columns but has a fractional
LP optimum. There is no objective-definition row connecting the blocks. Pin
`param.bt-arm=lp-aggressive` and `param.arms=1` to isolate an LP worker.

Cut lifecycle controls retain `lpPhase_CUT_ROOT_*` and `lpPhase_CUT_NODE_*` phases
alongside the ordinary LP totals. Family tags distinguish construction, mapping,
admission recipe (`ORDINARY`, `STRUCTURAL` or `COMPONENT`),
admission, selection, aging, retraction, checked support and actual deduction use.
`*_SOLVE`, `*_OWNER_EDIT` and certificate phases are shared containing costs;
families participating in one query overlap and must not be summed. `*_FILL`
reports the sum of completed-query maximum fill ratios in millionths, divided
by its call count for an average. `*_BASIS_BUILD` reports actual backend build
work, declined builds, missing reports and successfully installed factor entries,
including work from failed solves. These units overlap the numerical cost model;
retain ordinary numerical failure and work counters too.

For finite controls compare `param.lp-root-cuts=false|true` under the same pinned
LP arm. For numerical source traversal retain a no-cut arm
(`param.source-cuts=false`), current cuts (`param.source-cuts=true`) and the
existing point selection trial (`param.source-point-cuts=true`). Keep aggregation
off unless it is the hypothesis under test. `numericalCutLifecycle*` separates
installed rows, checked bound/conflict proposals and actual frontier closures;
family work and allocation include failed containing operations and overlap the
ordinary source ledger. `numericalCutLifecycleRECIPE_*` retains each complete
no-cut, current-cut or point-selection query cost once. Family preparation and
allocation are shared among attempted families; numerical and certificate phases
name families actually installed in the query. Proof-verification work includes
declined and unselected rows. Identical source hashes, invocation allowances, numerical
policy, presolve, seed and runtime are required before interpreting a difference.
Point selection also checks complementary continuous bound choices within the
existing mixed-rounding family and shared limits. `numericalCutMixedEligibleRows`
counts source rows once; `MixedCandidates`, `MixedComplementaryAttempts` and
`MixedComplementaryRetained` distinguish candidate work and retained alternatives.
Bound-side alternatives and selected rows establish no useful bound or cost gain
without subsequent checked support and actual frontier consumption.
`numericalCutSelectionRetiredInstalled` counts installed rows expired after four
usable slack observations; `POINT_INSTALLED_RETIRED` attributes them by family.
Installed-row aging continues after candidate discovery retires.
These scans omit objective projection and candidate comparison vectors; their
activity work and modeled storage remain in the selection and containing totals.
Retained tight rows still require current-source checks. Keep subsequent row-layout
replacement, proof-mode changes and factor work in the containing cost comparison.
Adopted current families suspend retired rows while retaining their numerical
definitions. `InactiveRowMappingWork` and `InactiveRowMappingAllocation` record
mapping through any packed source equalities; these costs also debit the containing
preparation/funding totals. A partial equality deactivation declines retained
guidance. Keep failed mapping and fallback costs. Owner reuse alone establishes no
net source gain, and an inactive retained definition is not an installed cut.
When every checked candidate is installed, completed points age that family without
the discovery cooldown and retain its numerical definitions for later suspension.
`numericalCutSelectionManagedInstalled` counts rows entering this layout management.
Ordinary-recipe compatibility remains separate from selected-layout ownership.
Point selection starts from the current checked recipe. `CurrentFallback` and
`CurrentFallbackQueries` report retaining that recipe after an unproductive trial;
`BaseQueries` counts base relaxation attempts. A point-selection arm can therefore
contain both CURRENT and POINT_SELECTION recipe work; retain the ordinary source
totals and both disjoint recipe costs.
Optional source-pair discovery waits for a completed nonterminal point and uses
65,536 work and 1 MiB modeled allocation. Ordinary aggregate-only preparation keeps
its 500,000-work and 8 MiB limits. Current checked incumbents and terminals bypass
this discovery; no extra numerical query is needed in that case.
`numericalCutSelectionAdoptedInstalled` counts already-installed cuts entering
the bounded mask from an integer-only current recipe or an aggregate-only cut
family. Adoption adds no LP query or root miss; later completed points supply aging
observations. These rows are not newly separated cuts. Keep their generation,
adoption, subsequent scoring, proof and retirement costs.
`numericalCutSelectionPointPrepared` counts one successful point-directed candidate
preparation per immutable source template. It chooses each available continuous
endpoint independently from the point. Its generation shares the original
65,536-work allowance; point projection, failed preparation, fresh verification
and any resulting owner replacement retain their containing source/recipe costs.
`PointPreparationUnavailable` does not establish complete ineligibility.

The generated-aggregate replay includes the ordinary opt-in producer's bounded
source-pair indexing and discovery. Keep this cost separate from replaying supplied
diagnostic proposals. `AggregatePair*` reports coverage, attempts and limiting
stages; a partial generation establishes no general absence of useful cuts.
With both aggregate and point selection enabled, an empty individual-cut family
installs the bounded aggregate family in the initial CURRENT query. A fully checked
family of at most 64 rows enters aging while retaining that query. With individual
cuts present, discovery and fresh candidate checks follow the initial point;
selected rows enter a subsequent masked query. A fallback can retain the individual
recipe after paying discovery costs, so retain both recipe totals and report actual
selected/installed/adopted/retired rows separately.
Point-directed generation applies the ordinary normalized efficacy threshold before
retaining a proposal. `AggregatePairLowEfficacy` and `AggregatePairPointUnavailable`
retain rejected projections; `AggregatePairPointEligible` counts proposals admitted
to the bounded candidate pool. All derivation and projection costs, including those
without retained rows, remain in the existing generation work/allocation totals.
Aggregate-only generation retains its source-order proposal policy.
Point-directed aggregation selects each coordinate's nearer established source
endpoint when both distances are finite. `AggregatePointLowerBounds` and
`AggregatePointUpperBounds` count these indexed choices; endpoint projection and
map ownership debit the same containing generation grant. `AggregateCandidates`
counts completed derivations before the point filter, rather than retained rows.
Repeated `AggregatePairAttempts` or construction observations for one unchanged
point-prepared template indicate reconstruction cost, rather than additional unique
candidates. Retain these charges alongside template replacements and masked queries.

The opt-in basis tool uses the [basis corpus](../klause/src/jvmTest/resources/basis-corpus/README.md):

```sh
./gradlew :klause:basisTrace --args="list"
./gradlew :klause:basisTrace --args="verify"
./gradlew :klause:basisTrace --args="replay trace=/absolute/path/to/trace.kbtrace"
```

Run captures, timing comparisons and profiles through the lab. Harness unit tests
use `./gradlew :klause-bench:test`; they do not run benchmark campaigns.

### LP claim diagnostics

With debug statistics enabled, `lp.phases` distinguishes requested
`CLAIM_BOUND`, `CLAIM_CONTRADICTION`, `CLAIM_FEASIBLE_COMPLETION` and
`CLAIM_ATTAINED_OPTIMUM` packages from accepted `CLAIM_CONSUMPTION` events.
Each request reports its route, inclusive nanoseconds, charged work and outcome.
These metrics overlap the certification totals; do not add them together.
Source optimization exposes the corresponding `CertificationCLAIM_*` stage entries.

### LP lifecycle profiles

Submit the script below as a lab profile job using the
[eignex-lab run guide](https://github.com/Eignex/eignex-lab/blob/main/docs/runs.md).
They require Linux x86_64; the lab supplies `LAB_WORKTREE` and `OUT`.

| Script under `scripts/` | Arguments |
|---|---|
| `lp-lifecycle-profile.sh` | `mps-NAME [repeats] [jvm\|native\|both] [mode] [source-sha256 highs-revision]` |

Lifecycle repeats range from one to five and default to three. Available modes are
`lifecycle`, `claims`, `precision`, `checkpoint`, `checkpoint-feasibility` and
`consumers`; the default is `lifecycle`. Sources outside the basis manifest require
both their original SHA-256 and full HiGHS revision.

For JVM profiles, request `:klause:stageLpProfileJvm` as the lab build task.
For Native profiles, request `:klause:linkLpProfileReleaseExecutableLinuxX64`.
Prepare only the target used by a separate runtime job. Combined preparation links
Native before staging JVM profiles.

### Bounded sparse admission trials

`lp=default,+sparse-trial` selects the ordinary model-facing LP route's bounded
root trial. Compare it with `lp=default` at the identical revision, source,
preparation policy, seed and allowance. Admission emits `lpSparse*` statistics for
nonzeros, component dimensions, scalar width, row-intersection risk, reserved
storage and decline reasons. Ordinary LP work, pivots, factor fill, certification,
root bound, prunes and fixings establish progress and consumption. An admitted
trial or completed lab job alone establishes no useful deduction or source proof.
Keep physical RSS separate from modeled storage reservations. Source checking and
all preparation, failed work and retirement belong to the containing comparison.

For a bounded lifecycle diagnostic, run `FinitePortfolioLpCapture` with
`capture-root-points=true capture-worker=any portfolio-policy=ordinary handoff=false
portfolio-progress=false captures=0 lp-ceiling=default`. The separate
`automatic-sparse=true` treatment probes automatic admission within the same
portfolio allocation. Single-core root lifecycle capture allows up to 60,000 ms and limits
source input to 2 MiB and 6,000 rows and columns. It checks the decoded source
hash and journals admission,
query, handoff and consumer events. An optional `source-archive-sha256` binds the
committed corpus entry and records the worker's stored encoding separately.
Reuse receipts retain the reader's current preparation charge and the original
preparation work in separate fields. They distinguish the funded source pass
from the compact query forecast, which can still decline.
Guard masks cover evaluated operands only. Missing or interrupted events leave
the corresponding outcome unknown. The journal associates a committed integer
split with the full root target that supplied its preferred value when it can
trace the split through ordinary search. Checked continuation bounds carry their
root model identity, and an applied bound records the prior shared objective floor.
The benchmark JVM profile and observer
overhead have a separate cost scope from ordinary CLI solves.

`ROOT_ADMISSION_ROOT` distinguishes duty-cycle skips, declined relaxers and queries.
`ROOT_LAYOUT_PREPARATION_ROOT` records active cold construction and exact-state
installation across private worker pauses. Its work and time include completed and
discarded chunks; waiting between slices is excluded. A ready layout grants no bound.
These are subsets of containing LP work; nested template costs are not additional totals.
`ROOT_NUMERICAL_PREPARATION_ROOT` separates private numerical-owner readiness from
layout readiness. Its work and time are included in layout preparation and ordinary
LP construction totals; do not add these nested counters.
`ROOT_QUERY_ROOT` records the requested component, sparse or standalone route and
its work, cancellation, layout, numerical, certification or projection stop.
A component request does not establish that a component owner was constructed;
use the component lifecycle counters for that. Query work is the delta of charged
LP operations and overlaps assembly, numerical and certificate counters. Its time
also includes nested stages; do not add those observations together.
`PRESOLVE_COMPONENT_PROOF_ROOT` records the finite presolve query that solves compact
independent LP blocks before integer probing. `REFUTED` is a whole-parent contradiction,
`INCONCLUSIVE` solved at least one block without one, `SOURCE_DECLINED` stopped at the
source screen, `DECLINED` found no admissible block or work, and `INTERRUPTED` observed
a stop. Its steps count block solves, and its work is the presolve allowance it spent.

## Worker admission qualification

`bench.profile.FinitePortfolioLpCapture` runs through the ordinary captured MPS
source and mixed portfolio with `suite`, `problem`, `sha256`, `seed` and
`handoff=true|false`. Use a lab profile job. Optional `timeout-ms` is at most 30,000 ms;
`captures=1..4` bounds exact query payloads to 1 MiB and 65,536 serialized values each.
`cutoff-bits` selects the last observed native external cutoff, and
`capture-worker=bt/lp-default|any` selects queries. It retains 128 query metadata
records and 1,024 progress events, reporting omissions and declined captures.
A source that does not finish preparation with a finite route records a decline.
Only session-backed native queries are observed; general LP calls are omitted.
Exact LP payloads, optional owned basis snapshots and latest checked source points
have separate identities. Exact payloads use capture version 5, whose rows carry no
tolerance; readers accept versions 2, 3 and 5 and reject version 4 payloads. They do not establish warm replay, original-source proof
authority, CLI equivalence or production performance; capture spends the same
containing source deadline. Source fetching remains inside the containing lab job.

For phase/lifetime diagnosis use `param.portfolio-progress=true` to retain physical
creation/query/retirement, incumbent availability/read/import/consumption and settled
phase/cost events in CLI stderr. `armPhase.*`, `armLifecycle.*` and
`portfolioInvocationNs` statistics retain bounded summaries even without streaming.
Compare `param.companion-after-incumbent=true` or a separately varied
`param.companion-active-ms=N` with the same admission, rewards, coverage, source,
seed, preparation and containing core-time allowance. The default lifetime is
4,000 ms; changing it does not extend the outer deadline or LP allocation/work limits.
Keep reward, coverage and admission experiments separate. A private incumbent read
is not an accepted import, and consumption is not an improvement. F1's finite work
schedule does not reproduce mixed numerical elapsed schedules. Full-trace claims
require the capture's complete artifact marker; source outcome claims require the
corresponding independent checker receipts.

`finiteCompanionPreparationAttempts`, `finiteCompanionPreparationNs`,
`finiteCompanionPreparationReady` and `finiteCompanionPreparationUnavailable`
record the invocation's ordinary eager affine capture before worker factories. Retain
unavailable captures and captures followed by no worker query. This duration is
inside containing solve time, separate from factory, query and retirement counters;
it does not fund extra active time. Sampled JFR allocations cannot replace it when
choosing a construction or useful-lifetime policy. Whole-job costs still retain
exceptions that prevent a final invocation result.

`param.companion-admission=funded` requires `param.companion-after-incumbent=true`
and an elapsed deadline. It keeps the capability gate and explicit selections,
declines a pair without room for both requested active lifetimes, and defers shared
capture and private service construction until a funded first query. Capture pays
the current query grant and cannot consume the reserved pair lifetime. Opening a
later sibling requires room for that worker's requested lifetime. This control does
not extend any active, work or allocation allowance; ordinary admission is default.
`finiteCompanionAdmissionDeclined` and `finiteCompanionStartDeclines` distinguish
initial funding from late opening refusals. Deferred preparation counters are
inside the opening worker's segment, so do not add them to that segment again.
Retain zero-query and unavailable captures. Compare ordinary-off, incumbent-gated
eager construction, funded construction and a useful direct control with the same
source, budget, reward, coverage and reseed settings before selecting production
admission. A funded window alone does not establish useful handoff or net benefit.

`param.portfolio-reward=ordinary|source|source-rate|source-rate-family` varies rewards
independently of admission and coverage. `source` retains ordinary feasibility rewards, then rewards only
accepted incumbent improvements and terminal closure. Retain phase/cost counters
and source checks, including initialization, reseeding and retirement, when comparing
it with ordinary rewards. Counter changes alone do not establish a benefit.
`source-rate` prices finite positive accepted gain per observed factory and segment
time, retaining unproductive and feasibility setup costs until the next gain.
Strict accepted improvements after the first witness within the same segment are
priced in that segment; its complete startup remains charged. The first witness
has no synthetic gain. Phase labels remain selection-time observations, so use the
accepted objective sequence as well as ledger credits when auditing that boundary.
Failed and refuted segments earn zero while retaining their costs in peer pricing.
Initialization and checking are already inside segment time. Compare it separately
at fixed coverage, admission and reseeding, and retain the full containing-run ledger
for source preparation, retirement and independent checking. Time-sensitive rewards
make fixed-work traces sensitive to measured segment costs.

`source-rate-family` also prices accepted family gains against all observed sibling
factory and segment costs, retaining failed and unproductive work until the next
family gain. Family feedback uses the fractional rate score for every paid
post-incumbent segment, including silent complete-search segments. Complete workers
retain the selected coverage scope and share. Compare ordinary, worker-rate and
family-rate controls on the same binary at fixed probes, coverage, admission and reseeding. Full traces
retain the phase, gains and inclusive costs needed to reconstruct both rate ledgers.

`param.portfolio-probes=leader-half` redistributes the existing initial probe budget
to give its leading complete worker half while retaining every sibling's probe.
`lp-transfer` instead moves half of eligible LP probes' relative weight to the
leading complete non-LP worker, retaining other siblings' ordinary relative shares.
Deferred LP probes supply no weight. Actual durations remain bounded by the
containing time and segment/work caps; equal relative shares do not fix a work prefix.
Compare it with `ordinary` at fixed rewards, coverage, admission and reseeding.
Worker slots, seeds, total reservation and deadlines remain fixed. A containing
deadline is required; work diagnostics and explicit recipes reject this control.
Trace actual first-query, preparation and first-point costs instead of treating it
as extra solver time.

`param.portfolio-proof-workers=retained|complete` selects coverage of non-restarting
workers or all complete retained sessions, including internal restarts. Both scopes
use `param.portfolio-proof-share=0.5..1` within the same incumbent epoch; the default
scope is `retained` and share is `0.5`. Audit the actual worker recipes before a
coverage comparison: a scope with no eligible complete session cannot exercise its
share. Vary scope at a fixed share before varying share, holding reward, reseeding,
worker identities and resources fixed. Witness-only workers gain no proof authority.

`param.source-incumbent-completion=true` trials advisory discrete incumbent
completion under the existing numerical and joint-repair companion allowances.
The default is false. `numericalExternalCompletion*` and
`jointRepairExternalCompletion*` distinguish attempts, reused declines, retention
exhaustion and source/objective-checked points; ordinary import/consumption events
remain the downstream evidence. Recovery counters retain preparation, numerical,
exact and checking work. Compare source-matched on/off arms without changing the
admission gate, active lifetime, rewards or coverage. A completed point or a pool
read alone establishes neither consumption nor a performance benefit.
`*CompletionOriginalChecked` and `*CompletionExactOriginalChecked` record the
reconstructed original-source and adjusted objective check before import for
completed advisory seeds and exact-coordinate seeds, respectively.
Completed advisory seeds require the original witness check's exact-feasibility
result. Ordinary tolerance acceptance alone cannot qualify the exact handoff.
Repair publication uses the same original-source callback when supplied.
`jointRepairOriginalPublication*` counts checks, acceptance, rejection and unavailable
checks; their time is included in `jointRepairPublicationNs` and the active cap.
`*CompletionNanos` includes seed preparation, retained-attempt lookup, exact recovery
and checking for every call, including reused and failed attempts. It is a subset of
companion active time. Approximate real seed coordinates guide exact rational
reconstruction before residual LP completion; reconstruction and original-source
checking remain charged to the containing funding. A reconstructed point can avoid
an LP operation, but that alone establishes no source-level benefit.
`jointRepairCheckedCenterStarts` counts enabled completion's first connected repair
proposal from a checked pooled center, skipping its all-pinned bootstrap. The first
proposal frees at most two connected integers under the same repair allowance;
record completed checked improvements separately from proposal/import counts.
The first pending checked-center proposal receives continuation behind complete-worker
coverage within the unchanged companion cap, including root and center preparation
when a compatible advisory or exact-coordinate incumbent is available. Advisory
coordinates still require completion and exact original-source checking before use.
`jointRepairIncumbentPreparationStarts` counts these preparation requests, before
source checking admits a center. Retain unsuccessful and paused preparation/proposal
costs; continuation alone establishes no checked progress.

`param.companion-integers=true` trials bounded general-integer/continuous numerical
companions on the ordinary finite route. `false` retains the binary-only gate.
Both settings capture `admission` lines with fragment, objective, proof authority,
source mapping, retained state, setup dimensions, numerical resource limits and
explicit decline reasons. Capture dimensions are setup estimates, not measured RSS.
Use source-matched current default, binary-gate and expanded-gate controls with identical preparation,
seeds and containing budgets. Preserve qualified binary sources as admission
controls.

Compare independently checked feasibility and original objectives, routing and
construction time, worker initialization/segments/active-time retirement, source LP
work and allocation, publication checks, total wall/core time and measured RSS.
Failed preparation, checking and retirement belong to the containing comparison.
F1's work-driven mode remains available for finite integer/Boolean controls and
rejects numerical companions; mixed numerical elapsed schedules are not reproducible
work traces. S1's directional LP gains remain a separate opt-in branch control.
Native completion flags do not independently validate proofs.

## Prepared arithmetic learning

`bench.profile.OrdinaryArithmeticLearningProfile` takes `suite=ID problem=NAME
sha256=HEX timeout-ms=10000 nodes=4096 lp=auto|off learning=integer|pb|both trace=first-integer|first-pb|initial
attribution=false|true`.
`route=catalog seed=N` instead runs the ordinary single-core automatic CP catalog
through source setup and execution. This mode rejects `nodes` and attribution;
the ordinary elapsed schedule and recipe settings supply their own controls.
Catalog `trace=first-integer-attachment` compares integer derivation with admission
disabled and enabled under the same typed settings. It records the first publication
frontier, separate row and clause fixpoint boundaries, and their net bound changes.
`route=single` is the default fixed-seed backtrack traversal below and rejects `seed`.
Catalog capture records at most four native sessions in creation order, with worker
labels, initial levels and learned counts, canonical source and actual worker models,
their digests, and bounded traces. `native-capture` records carry no repeated timing
totals; one `arm-result` holds containing execution and process CPU, including observer
attachment, and reports omitted session callbacks. At most sixteen callbacks attempt
model snapshots, and each model admits 256 KiB. Missing factor codecs and oversized
snapshots report explicit export declines; they do not erase available worker traces
or establish zero activity. Generated preparation factors can therefore remain
unexported while a worker's actual model and derivation are retained.
The hook delegates recipe selectors and observes before branching; it does not replace
the ordinary catalog with a diagnostic recipe. Native counters, captured consequences,
source checking and uninstrumented performance remain separate observations.
It runs clause and opt-in
arithmetic arms through ordinary finite preparation and backtrack traversal,
without a decision replay. The existing bounded arithmetic trace records source
conflicts, historical endpoint rows, mapped admission, retained consumers and
retirement. Its live window admits 1,024 events and 65,536 words. Clauses above
64 literals and endpoint markers above 32 words produce explicit omission events
and a payload-omission count. A
trace with omissions cannot establish the omitted premises. The selector wrapper
attaches capture when its fresh native session is created, before LP proposals,
and delegates all decisions and notifications. The record reports that attachment
and the admitted-row count at that boundary. Actual branch attempts carry their
shared Boolean name when available, including LP-guided choices that bypass the
selector. Branch records keep only the chosen
coordinate and its domain; typed-row records keep their historical endpoints.
The integer arm's `trace=first-integer` keeps the most recent conflict window until
an integer object is admitted, then keeps its consumers, branch markers and
retirement. Other post-admission details are omitted. Discarded-window/event/word
counts and omitted observations are explicit; the live event and word caps stay
fixed. `trace=initial` keeps the initial window instead. The clause arm keeps its
initial window. Deadlines, decisions and total work/lifecycle counts cover the
entire invocation; discarding diagnostic data resets no solver allowance.
The default `learning=integer` records integer rows; `learning=pb` and `learning=both`
also admit Boolean arithmetic reasons. `trace=first-pb` uses the same rolling window
and object-specific consumer capture for the first admitted PB row.

Plain source bytes are hashed after corpus decompression with a 1 MiB input limit.
A catalog hash mismatch retains the bytes and observed digest and stops before solving.
Optional `source64=BASE64 format=FORMAT` uses the existing 96 KiB encoded-input
loader and requires the same source digest, avoiding runtime corpus discovery.
Original source bytes, canonical original/prepared models and installed provenance
remain in the capture. Bounded records also go to stdout, including both canonical
models, so retained live output can expose a capture awaiting file publication.
The live stream includes build/runtime provenance and references its fingerprint
from each arm. Canonical models admit 128 KiB each and live output admits 3 MiB.
A terminal drain allows five seconds plus 1.1 seconds per 64 KiB log chunk for
asynchronous publication; it is inside the profile allowance and outside the arm
timer. Each arm's deadline contains loading, preparation, solving,
reconstruction, native point checking and retirement. Native propagation work is a
subset of invocation cost; the arm timer excludes record serialization and output.
Process CPU and invocation-thread allocated bytes cover that interval, including
diagnostic recording; other threads' allocations are excluded. Unsupported counters
remain null. Optional propagation attribution exposes mechanism work and reason costs.
Completed optimization can release its native state before inspection. Such arms
retain the solver's lifecycle snapshot and report `retirementInspection=solver-released`;
stored-row counts are unavailable rather than zero, and no second retraction is attempted.
Set the profile execution limit separately from `profile.runTimeoutSec`, which
contains remote preparation, cache work, retries, capture and retirement. The
instrumented capture supplies neither independent
source checking nor a throughput claim. Use an ordinary lab adapter comparison
with source validation for whole-source outcomes; a missing consumer requires
further source or integration diagnosis. Defaults and export scope remain separate.

## Clausal repair buffer comparison

`lab/clause-primal-buffers.json` compares the production `ClausePrimalWalk` through
the repository bench protocol. Parameters `groups`, `costs` and `seeds` select
generated independent clause groups, two or up to 64 positive-cost variables, and
repair seeds. Cases verify the final original clauses and each attempted cost pin.
The JVM profile retains seven samples after warmup, with exact current-thread
allocation counters, construction and trial latency, work and assignment checksums.
These library measurements do not establish whole-solver throughput. Compare
revisions with identical harness sources in ordinary paired lab rows.

## Fixed-work SAT trajectories

`lab/fixed-work-sat.json` measures the direct native backtrack recipe on hash-pinned
DIMACS sources up to a fixed amount of work. Submit it with
`deploy/lab run` and one config per revision; each row then holds every arm on one
machine and attempt. Required parameters:

| Parameter | Meaning |
|---|---|
| `sources` | One to eight `SHA256:PATH` corpus entries; each declared hash is verified before the solve |
| `seeds` | One to eight distinct solver seeds; each source and seed is one case |
| `unit` | `conflicts` or `decisions` observed through the selectors, or charged handle `work` |
| `limit` | Fixed-work limit in `unit`, at most 10^9 |
| `deadline-seconds` | Emergency deadline per invocation, covering preparation and search, at most 900 |

Optional: `measurement=cold|warm` (default `cold`), `warmups=1..3` for `warm`
(default 1), `recipe` (default `clausal-balanced`), `trace-rows` (default 65,536)
and `heap-mib` (default 2,048).

Each case verifies the input and writes the plain source, then runs a child JVM with
one processor, serial GC and a fixed heap. `cold` measures the first solve in that
JVM; `warm` runs identical invocations first and retains each one. The child parses
and bakes the source (preparation), then opens, slices and closes the public
resumable handle (measured interval). Conflict and decision limits stop through the
search cancellation once the counted event occurs; work limits pass the remaining
work as the slice budget. Production cleanup, work charging and cancellation run
unchanged. The parent kills the child past its whole-process ceiling.

`invocations.jsonl` holds one record per invocation. Records retain preparation and
measured wall, thread CPU, process CPU, allocation, GC and JIT deltas; the limit point's
wall and thread CPU; `stop` (`limit`, `verdict` or `deadline`); handle work and
engine counters; and the trajectory. The trajectory folds every pick, commit,
conflict, restart and learned-database sweep into a 128-bit digest, with checkpoint
digests at each power of two from 1,024 events and the digest at the limit point.
Only the measured invocation writes `trace.tsv`, truncated at `trace-rows` and
flagged as such; the digest still covers every event. Selector conflicts differ from
the engine's `failures` counter. `identity.json` binds the revision, solver library
hash, harness and library fingerprints and both input hashes; `runtime.json` records
the child JVM, options, operating system and processor.

A deadline stop is `interrupted` and not `comparable`; it reports completed work
and no time metrics. A child without a measured record fails the case and retains
its completed warmups. Verdicts are native claims without independent source
validation, and no record qualifies ordinary ten-second performance.

`deploy/lab cases ID --json | scripts/compare-fixed-work.sh CONTROL CANDIDATE [--allow FACET]...`
pairs arms per comparison key and repeat; build it with `:klause-bench:installDist`.
A row is valid only when each arm has exactly one retained case that completed
comparable fixed work, both arms carry one accepted worker receipt and execution
frame (`record.labExecution`), and source hashes, seed, work unit and limit,
measurement, warmups, recipe, engine options, deadline, trace rows, runtime, case
resources, parameters, revision, solver library and harness and library fingerprints
agree within each arm and between arms. A shared host alone does not pair arms.
`--allow` declares intended differences: `revision` (revision and solver library),
`harness`, `library`, or the treatments `recipe`, `deadline-seconds`, `trace-rows`
and `heap-mib`. Contradicting evidence makes a row `invalid`, an arm without
completed comparable work `incomparable`, a missing arm `incomplete`, and a missing
receipt, frame, digest, hash or identity `unverifiable`. These rows list their
reasons and keep their trajectory diagnostic, but contribute no ratio. The lab
attaches the accepted worker receipt and execution frame to each fixed-work record.

Valid rows whose limit-point digests agree, or whose arms both reach a verdict with
equal full digests, are `matched` and report candidate/control wall and CPU ratios
at the limit point or verdict. Rows with different trajectories are `diverged`,
with the first differing checkpoint, unless both arms completed with a verdict
(`completed-diverged`, wall ratio only). The summary counts each class; its medians
cover matched rows only. Seeds need not change the trajectory; compare digests
across seeds before counting them as independent samples.

## Comparable sweep controls

The status-sweep recipe selects `sweep-v2` with [lab/bench.json](lab/bench.json) and pins
solver/compiler seed 1, one processor, a 10s CLI
budget, 60s compiler ceiling, 4096 MiB case memory, 2560 MiB heap, default GC,
debug statistics, uninstrumented measurement and default tolerance. The
`sdk-v2` comparison series retains complete assignments for supported independent
witness checks. A revision regression is attributed only by a fresh paired comparison
with identical source and matched seed/repeat blocks, never by an earlier job's
timings. A changed seed is not recovered performance.

Submit without placement tags, and declare no `requiredTags` in a manifest. The lab
runs work on its own machine first and adds cloud workers when the queue has piled up;
a tag such as `platform:linux` or `arch:x86_64` keeps a job off that machine and buys a
cloud node for it. A paired row runs all of its arms on one machine and comparisons are
fresh A/B runs inside one job, so no comparison needs a fixed platform. Declare a tag
only when the artifact itself is bound to a platform, as the Native executable of
`lab/library-lp-native.json` is, or when the measurement is about that architecture,
CPU family or SIMD level. `bench.adapterResources` and `measurement=resources` need no
`platform:linux` tag: the lab records them with GNU time on its own machine as well as
on cloud workers. Its figures compare within a row, whose arms share a machine, and not
between platforms. Do not copy the tag from an earlier experiment file.
Canonical recipes pin `parallel=1`. Retain the actual iteration cgroup receipt:
`cpus=1` and JVM `ActiveProcessorCount=1` describe the solver, while a parallel
iteration shares its aggregate CPU/memory grant across CLI/JIT/harness processes.
Preparation grants are separate. Compare matching physical group ceilings and
complete CPU usage, rather than treating the logical processor count as a hard
per-case quota. Cgroup CPU counters can be cumulative; sampled memory is not a peak.

`compiler-seed=1` makes the fixed MiniZinc lowering seed explicit; other values
are rejected. `comparison-series=NAME` labels a controlled series. Records retain
`comparisonControls`, including effective seeds, processors, memory, measurement,
exact mode and deadlines. `compiledInputHashes` separately hashes the FlatZinc and
output mapping before invocation, including failed invocations. Empty maps in
historical or uncompiled records mean unavailable, not equal. Match original
sources/dependencies, compiler/library identities, these compiled bytes, runtime
bytes/options and resource/deadline controls before a solver-only comparison.
Installed solver distribution hashes are expected to change across revisions.
Runtime identity retains the CLI launchers and non-solver distribution libraries.
`harnessFingerprint` hashes the bench class bytes independently of archive timestamps;
`libraryFingerprint` hashes the ordered non-solver bench classpath. Their retained
entries populate `buildProvenance.harness`. Solver and CLI implementation JARs stay
separate from those identities. Missing historical entries cannot establish equality.

The CLI deadline includes frontend construction/preparation/search; compressed
source decoding reduces its remaining allowance. MiniZinc compilation, preflight,
artifact hashing and output reconstruction are outside that deadline and inside
the containing case/job allowance. Independent checking is separate lab work.
Staging checks the containing deadline and thread interruption between bounded
read/write chunks and before invoking the CLI. It closes streams and removes
partial files on cancellation, exhausted preparation, decoding failure and CLI
failure. Cleanup runs even after the deadline and its cost remains charged.
`sourcePreparationMs`, `sourceCliMs`, `sourceCleanupMs` and `sourceInvocationMs` retain
preparation, the invocation callback, retirement and the whole source scope on
successful and failed attempts. `elapsedMs` remains the subprocess measurement.
Staged inputs also retain preparation as `sourceDecodeMs`; CLI delivery leaves
that separate decode measurement unavailable.
An exhausted preparation records no solver verdict and zero CLI time. Plain inputs
retain the same source ledger without decompression or temporary files. Staging cooperates between
IO calls; a blocked filesystem call can delay observation of cancellation.
JFR measurements retain phase, caller and allocation summaries in `solve.log`.
Summary analysis runs after CLI exit, outside its elapsed time and inside the
containing case/job allowance. Sample shares and estimated allocations diagnose
cost; instrumented timings do not qualify an ordinary production speedup.
Retain complete active preparation/execution/checking charges, failures and
retirement alongside CLI elapsed time; overlapping stage counters must not be
summed as disjoint costs. Native proof flags do not certify source optimality or
UNSAT. Unsupported checks stay explicit.

MiniZinc writes workspace and random temporary paths in two generated header
comments. `flatzincContentV1` retains every compiled byte except those two comment
lines immediately following `% Generated by MiniZinc ...`; their line endings are
retained as newlines. Raw `flatzinc` hashes and output mappings remain separate.
Only this explicit content policy permits path-only comment differences; changed
predicates, declarations, annotations, literals or remaining comments change the
content identity. Ordinary inputs without this exact three-line header retain
their raw identity. No source or compiled program is rewritten.

For ordinary CLI qualification, select `engines=cp`, `param.bt-arm=first-fail` and
`param.arms=2`. Omitting `param.boolean-proof-tasks` automatically admits eligible
single-core native satisfaction portfolios. Set it to `false` for independent
replicas or `true` to request task admission explicitly. Use the canonical lab
runtime, source-checking and physical controls.
Statistics expose `booleanProof.N.tasks`, `nativeRefutations`, `probeSegments`,
`retainedProbes`, `probeWork`, `workerWork` and an optional `decline`. A requested setting can decline
or finish probing without a partition; require actual task observations before
claiming task use. Probe work is a subset of worker work, while ordinary schedule
charges retain reservations and coordinator checks. Native closures do not supply
independent proof checking.

## Paired comparison audit

`scripts/paired-audit.sh` audits a retained paired job read-only, after `:klause-bench:installDist`.
Fetch the job with `lab fetch ID job/` and save `lab show ID` and `lab execution ID`:

```sh
klause-bench/scripts/paired-audit.sh --cases job/lab-cases.jsonl --job job.json \
  --execution execution.json --plans job/preparation --executed job/cases \
  --files files.json > audit.json
```

`--request` takes the experiment request; without it the job's `experiment` is used. Each arm is a
config over `base`; its `param.` keys are treatments, arms with different refs may differ in revision,
and `bench.request.parameters` supplies inherited values. Without a request pass `--arms a,b`.
`--treatment KEY` adds a benchCase parameter that may differ between arms, `--allow FACET`
permits an identity difference (`revision`, `runtime`, `harness`, `libraries`, `checker` or
`controls.KEY`), `--control KEY=VALUE` pins a comparison control and `--rows N` declares the
expected row count.

The declared experiment binds every arm to evidence the job retains:

- **Revision.** A ref that is a full commit id is the arm's revision; pin any other ref with
  `--revision ARM=SHA` from the submission. Each record's `gitSha` must equal it, and arms with one
  revision must share solver jar hashes. `--files` (`lab files ID --json`) also requires an
  accepted preparation archive for each revision.
- **Treatment values.** `--executed` reads each case's executed `N/bench-case.json`; `lab-cases.jsonl`
  holds the row's first-arm case for every arm. Request keys the planner passes through (`param.`,
  `lp`, `presolve`, `exact`, `verbose`) must carry the arm's value, or be absent when the arm leaves
  them unset and so inherits the solver default of its revision.
- **Resolved plan.** `--plans` reads `bench-plan-N.jsonl`, N counting non-reference arms in config
  order. Executed parameters and inputs must equal the arm's plan, plans must agree with the request,
  and planner keys where plans differ, such as `engines` resolved to `engine`, are treatments.
- **Cohort.** The first plan, or `bench.frozenCases`, crossed with the lab's seeds and repeats gives the
  expected rows. Absent rows are missing; a row or case outside the cohort, or with other inputs, is invalid.

`declared.gaps` names the evidence that is unavailable, such as an unpinned ref, absent plans or
executed cases, records without a commit, or a reference filter that may drop planned rows. Gaps
never fail rows; they withhold `declared.verified` and no history is resolved to fill them.

A row is one pair key, seed and repetition. It is accepted when every declared arm is retained
once with status `DONE`, all arms share one worker receipt, machine and execution frame, and
their sources, seeds, comparison controls, parameters and identities match except for declared
differences. Different rows may use different machines. Rows report `COMPLETE`, `CENSORED` when
an arm has no terminal verdict within its budget, `INVALID` with reasons, or `MISSING` for
cancelled or absent arms. The script exits 1 when a row is invalid or missing, 3 when rows are
accepted but the declared experiment is only partly verified, and 0 when it is verified.

The audit records the job's `bench.sourceValidation` setting and verifies it against a separate request when
both are available. Checker identities compare observed receipt policies. A requested check without a receipt
counts as `no-witness` or `missing-check` according to whether the solver retained an assignment. The arm
keeps its verdict and costs. Without a retained setting, a feasible arm still needs a matching receipt when
another arm has one, and absent results count as `request-unknown`.

Outcomes keep native claims, checked witnesses and native proofs apart; a valid check whose
witness digest does not match the retained witness is `valid-unbound`, and no retained record
carries an independent proof. Cost scopes stay separate because they nest: CLI CPU inside adapter
CPU, solver elapsed inside command wall time, and worker attempt counters over every row they ran.
Each case and attempt is counted once, unknown values are counted, and uncommitted attempts keep
their costs. Benefit thresholds belong to the campaign; an accepted comparison is not a speedup.

`FinitePortfolioLpCapture` accepts `capture-mode=joint-before handoff=true` for a
bounded direct-owner joint-repair diagnostic through `lab profile`. Supply the
usual source identity and seed. It uses finite preparation and the existing
four-second companion grant, captures at most four conditional LPs, and records
source scope, exact snapshot, basis and typed certificate rejection. Results require
matching LP owner and model revisions. Root queries
do not consume conditional capture capacity. Observer time spends the active grant;
the diagnostic does not establish full portfolio replay or production performance.
Completed infeasible candidates retain up to 4096 original ray entries as exact
IEEE-754 hexadecimal bits and the optional infeasible basis. Ray capture requires
the solver's exact solved-state identity to match the captured LP state. These
candidates carry no certificate or source-verdict authority.
Set `inspect-rays=true` to check each original and negated ray separately after
producer retirement. The existing kernel verifier gets a fresh meter per candidate,
with at most 2,000,000 work and 64 MiB modeled allocation; each captured LP projection
has the same separate limits. At most four rays and eight candidate checks run inside
the containing timeout. Inspection preserves the four-second producer grant and
reports native conditional-kernel outcomes without source publication or independent
proof authority.
