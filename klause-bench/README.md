# klause-bench

The bench selects input files and runs one case at a time through the installed
Klause CLI. This keeps parsing, lowering and solving on the same path users run.
[eignex-lab](https://github.com/Eignex/eignex-lab) handles experiments, A/B
comparisons, reference solvers, witness checks and profiling.

## Build and run

From the repository root with JDK 25, build both launchers and list the suites.

```sh
./gradlew :klause-cli:installJvmDist :klause-bench:installDist
bench=./klause-bench/build/install/klause-bench/bin/klause-bench
"$bench" list
```

Rebuild `:klause-cli:installJvmDist` after solver or CLI changes. The CLI's
`installDist` task leaves the old binary in place. Run harness tests with
`./gradlew :klause-bench:test`. See [MiniZinc setup](../klause-mzn-lib/README.md)
for compiler requirements.

## Select and solve

```sh
"$bench" list dimacs-core
"$bench" select suite=dimacs-core files=true features=true
"$bench" select set=sweep-v9 max=12 balance=format
"$bench" solve-one suite=dimacs-core problem=php4 timeout=1000 out=/tmp/php4
```

`select` writes one JSON object per problem. With no `suite` or `set` it selects
only files in the checkout. `features=true` adds available classifications.
`files=true` resolves model, data and include paths and may download external inputs.

- Filter with `suite`, `category`, `tag`, `kind=csp|cop` or `name` (substring or `*` glob).
- Sample with `per-family`, `seed` and `max`. Use `balance=format` to spread a cap
  across formats and `shard=K/N` to take one of N slices, numbered from 1.
- For a repeatable selection, list `suite/problem` pairs in a [set](sets/).
  Use `@other-set` to include another set. Only explicit `per-family` caps apply.

Pass the selected `suite` and `problem` to `solve-one`. It accepts `timeout` in
milliseconds, `engine`, `processors`, `solver-seed` and repeated `param=key=value`.
Check the JSON record in `out` even on a successful exit. It can report a load
or solve failure. Solver stdout normally goes to `<problem>.out`.

## Adding cases

**Smoke cases are complete files in the checkout.** For a pathological case,
commit a small, fixed input like the [six-mark Golomb ruler](smoke-corpus/xcsp3/golomb-6-17.xml).
List its path and expected result in [fixtures.tsv](src/main/resources/com/eignex/klause/bench/catalog/fixtures.tsv)
and document its origin and licence in the [smoke corpus](smoke-corpus/README.md).
Keep Kotlin generators and fixtures that load dynamic cases out of the catalog.
The file itself should be enough to reproduce the case.

**External suites use committed [indexes](corpus-index/) and [features](corpus-features/).**
Planning reads this metadata offline and pins inputs by SHA-256. The lab fetches
missing files at execution and verifies their hashes. Refresh the index with
`CommittedCorpusIndexes CORPUS_CACHE WORKSPACE [COLLECTION...]` on the bench
classpath when a collection changes.

## Run through eignex-lab

Submit with `deploy/lab` at [lab.eignex.com](https://lab.eignex.com) using the
[run guide](https://github.com/Eignex/eignex-lab/blob/main/docs/runs.md) and
[recipes](lab/recipes/). Choose [bench.json](lab/bench.json) for general runs,
[bench-mps.json](lab/bench-mps.json) for MPS only or [reference.json](lab/reference.json)
for reference inputs. Lab parameters use `timeout-ms` and `param.NAME`.
Request `measurement=jfr` for `report/cli.jfr` or `harness-jfr=true` for
`report/harness.jfr`. Both recordings can be collected in one run.

Use priority 0 and automatic placement. For A/B runs, pin the base revision to
the merge base and use a fixed solver arm and node limit across several seeds.
The lab runs all arms of each row on one machine in one attempt. Check witnesses
with `bench.sourceValidation` before reporting verdict counts.

## Corpus and build identity

`"$bench" corpus status` lists cached collections under `~/.cache/klause-bench/corpus`
or `$XDG_CACHE_HOME/klause-bench/corpus`. Set `KLAUSE_BENCH_CORPUS_MAX_GB` to change
the 60 GB limit. Use `corpus gc` to enforce it or `corpus compress` to reclaim space.
Solve records include hashes of the installed CLI and Java runtime. The lab
reuses verified file checksums through its workspace cache.

## LP capture and replay

Capture traces through the lab. Inspect the [basis corpus](../klause-solver/src/jvmTest/resources/basis-corpus/README.md)
or replay a trace from the repository root.

```sh
./gradlew :klause-solver:basisTrace --args="list"
./gradlew :klause-solver:basisTrace --args="verify"
./gradlew :klause-solver:basisTrace --args="replay trace=/absolute/path/to/trace.kbtrace"
```
