package com.eignex.klause.presolve

// Every tuning constant of presolve other than its float margins, in one place so that each can be read
// against the others.

// Round schedule. The fixpoint is almost always reached well before; reaching this cap exits the round loop and
// hands the partially reduced model to search.
internal const val MAX_PRESOLVE_ROUNDS: Int = 16

// Share of the model that other passes must change before a pass above `PresolveTiming.FAST` runs again,
// in addition to its observed cost/yield threshold.
internal const val RERUN_CHANGE_FRACTION: Double = 0.01

// Caps any single elective pass to at most 1/4 of remaining phase budget while 4+ passes remain due; exceeding
// interrupts that pass slice and leaves unspent budget in the pool.
internal const val MAX_PASS_SLICE_DIVISOR: Int = 4

// Outer presolve + LP-harvest loop: exits after MAX_PRESOLVE_HARVEST_ROUNDS even if harvest still tightens;
// MAX_PRE_PROBING_LP_WORK caps pre-probing LP component proofs (aborting early on expiry);
// MAX_FRUITLESS_PRE_BAKE_COLUMNS stops pre-bake OBBT after that many fruitless columns.
internal const val MAX_PRESOLVE_HARVEST_ROUNDS: Int = 4
internal const val MAX_PRE_PROBING_LP_WORK: Long = 4_000_000L
internal const val MAX_FRUITLESS_PRE_BAKE_COLUMNS: Int = 6

// Work units per entry of an external transform that is not matrix-native, relative to one simplex operation.
internal const val DEFAULT_PASS_BASE_WORK_WEIGHT: Long = 10L

// Root construction and root propagation.
internal const val ROOT_CONSTRUCTION_WEIGHT: Long = 53L
internal const val ROOT_PROPAGATION_WEIGHT: Long = 53L

// Integer-variable-to-factor ratio above which affine elimination caps its wide folds.
internal const val UNDERDETERMINED_RATIO: Int = 8

// Prepared-model signature: wider domains hash summary endpoints and counts instead of individual values.
internal const val SIGNATURE_MAX_DOMAIN_ENTRIES: Long = 4096L

// Matrix occurrence index: variables with more occurrences defer removal to lazy compaction instead of eager swap.
internal const val OCCURRENCE_EAGER_REMOVE_LIMIT: Int = 32

// Matrix row sweep: Diophantine reduction skips interior hole carving above the span cap (still tightening
// endpoints); cancellation is polled every ROW_SWEEP_POLL_STRIDE terms or values.
internal const val DIOPHANTINE_DOMAIN_SPAN_CAP: Long = 4096L
internal const val ROW_SWEEP_POLL_STRIDE: Int = 64

// Parallel rows.
internal const val PARALLEL_ROWS_WORK_WEIGHT: Long = 10L

// Bake-time SAC probe budgets, in `propagate` calls. Exceeding per-variable or total budget stops probing that
// variable or pass, marks the invocation interrupted, and keeps deductions found so far.
internal const val CAPPED_PROBE_BUDGET_PER_VAR: Int = 256
internal const val CAPPED_PROBE_TOTAL_BUDGET: Int = 20_000
internal const val AGGRESSIVE_PROBE_BUDGET_PER_VAR: Int = 4_096
internal const val AGGRESSIVE_PROBE_TOTAL_BUDGET: Int = 250_000

// Bounded integer probing: depleting credit without refutations or exhausting the work cap aborts probing and
// keeps partial deductions; each refuted value restores INTEGER_PROBE_CREDIT_PER_REFUTATION credits.
internal const val INTEGER_PROBE_INITIAL_CREDIT: Int = 128
internal const val INTEGER_PROBE_CREDIT_PER_REFUTATION: Int = 32
internal const val INTEGER_PROBE_MAX_WORK: Long = 50_000_000L

// Candidates one matrix pass may examine; remaining Booleans are skipped for that pass and the cursor is synced.
internal const val PROBE_PASS_MAX_CANDIDATES: Int = 2_048
internal const val IMPLICATION_GRAPH_MAX_CANDIDATES: Int = 2_048

// Interval probe work units per row term visited, scaled like the other source passes.
internal const val PROBE_SOURCE_WORK_WEIGHT: Long = 10L

// Row visits one interval probe fixpoint may spend, per row of the model; exceeding stops the fixpoint and commits
// partial tightenings.
internal const val PROBE_SOURCE_VISITS_PER_ROW: Long = 8L

// Work units per implication edge or graph node visited, relative to one simplex operation.
internal const val IMPLICATION_GRAPH_WORK_WEIGHT: Long = 10L

// Clause slots or literals blocked clause and bounded variable elimination visit between cancellation polls.
internal const val CLAUSE_SCAN_POLL_MASK: Int = 0xFF

// Blocked clause elimination. Exceeding the occurrence cap skips blocking on that literal; exceeding the visit cap
// stops checking the current clause and moves to the next.
internal const val BCE_ATTEMPT_VISIT_CAP: Int = 65_536
internal const val BCE_OCCURRENCE_CAP: Int = 4_096
internal const val BCE_WORK_WEIGHT: Long = 10L

// Bounded variable elimination. Exceeding the resolvent product, width, or pivot-work cap skips eliminating that
// variable and continues to the next.
internal const val BVE_RESOLVENT_PRODUCT_CAP: Int = 4_096
internal const val BVE_RESOLVENT_WIDTH_CAP: Int = 64
internal const val BVE_PIVOT_WORK_CAP: Int = 65_536
internal const val BVE_WORK_WEIGHT: Long = 10L

// Original clause subsumption: clauses wider than CLAUSE_SUBSUMPTION_MAX_WIDTH are ignored; exceeding work,
// candidate, or literal caps interrupts the pass and keeps partial reductions.
internal const val CLAUSE_SUBSUMPTION_MAX_WIDTH: Int = 8
internal const val CLAUSE_SUBSUMPTION_MAX_WORK: Long = 1_000_000L
internal const val CLAUSE_SUBSUMPTION_DEFAULT_CANDIDATES: Long = 100_000L
internal const val CLAUSE_SUBSUMPTION_DEFAULT_LITERALS: Long = 1_000_000L

// XOR elimination, in `rows × pivots × words`. Past it GF(2) elimination is skipped (leaving implied root units and
// GF(2) refutations to search); parity rows still propagate normally.
internal const val XOR_ELIMINATION_WORK_CAP: Long = 100_000_000L

// At-most-one clique merging, in simplex-operation units. The match weight is per factor visited and per
// literal compared against a candidate clique.
internal const val AMO_MATCH_WORK_WEIGHT: Long = 5L
internal const val AMO_INDEX_WORK_PER_LITERAL: Long = 48L
internal const val AMO_FOOTPRINT_WORK_PER_LITERAL: Long = 32L
internal const val AMO_COLLECT_WORK_PER_SLOT: Long = 96L

// Dominated variables and cover column dominance: exceeding index or compare work caps returns INTERRUPTED with
// zero or partial column pins.
internal const val DOMINANCE_SAFETY_VISIT_WORK: Long = 8L
internal const val COVER_DOMINANCE_MAX_INDEX_WORK: Long = 1_000_000L
internal const val COVER_DOMINANCE_MAX_COMPARE_WORK: Long = 1_000_000L
internal const val COVER_DOMINANCE_COMPARE_WORK_PER_ENTRY: Long = 16L

// Hashing or rebuilding one structural-key word, in simplex-operation units; refinement rounds measure 7k to
// 15k words per millisecond.
internal const val SYMMETRY_KEY_WORK_WEIGHT: Long = 24L

// Symmetry verification is quadratic in the group size; skipping only forgoes symmetries.
internal const val SYMMETRY_MAX_VERIFIED_GROUP: Int = 40

// Guards on the symmetry generator search: a size skip, a deterministic work budget, and bailing with what
// was found. All are sound: every returned permutation is verified by `isAutomorphism`.

// A factor of degree `d` and key weight `w` costs `Θ(d·w)` per refinement round, and a data-heavy
// factor such as a wide table has `w ≫ d`.
internal const val SYMMETRY_GENERATOR_ROUND_COST_BUDGET: Long = 500_000L

// Charged per refinement arc; a work count rather than wall-clock, so it is reproducible.
internal const val SYMMETRY_GENERATOR_WORK_BUDGET: Int = 200_000

// The value-incidence scan is `O((maxValue − minValue) · numIntVars)`; exceeding skips value-symmetry breaking.
internal const val VALUE_ORBIT_SCAN_BUDGET: Long = 50_000_000L

// Segment starts gathered before sorting; a hole-dense model past it keeps the per-value scan.
internal const val VALUE_SEGMENT_BOUNDARY_CAP: Long = 1_000_000L

// Bound on summed `Factor.structuralKeyWeight` for value-symmetry verification; exceeding skips value-symmetry
// breaking.
internal const val VALUE_ORBIT_KEY_BUDGET: Long = 1_000_000L
