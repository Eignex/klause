package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the shared search, in one place so that each can be read against the others.

// Adaptive cancellation polling: the gap between polls halves when it took longer than the target and doubles up to
// the maximum otherwise. A fixed cadence uses its own gap.
@InternalKlauseApi
const val CANCELLATION_POLL_MAX_INTERVAL: Int = 256
internal const val CANCELLATION_POLL_FIXED_INTERVAL: Int = 16
internal const val CANCELLATION_POLL_TARGET_MILLIS: Long = 5L

// Clause installation: the mask of the clause count at which cancellation is polled, and the literal at and above
// which the watches stay sparse.
internal const val CLAUSE_INSTALL_POLL_MASK: Int = 4095
internal const val MAX_DENSE_CLAUSE_LITERAL: Int = 1 shl 24

// Mask of scanned items between cancellation polls in unit propagation and assumption core extraction; follows the
// maximum cancellation polling interval so long linear passes respond within one polling window.
internal const val SEARCH_SCAN_POLL_MASK: Int = CANCELLATION_POLL_MAX_INTERVAL - 1

// Initial IntArrayList capacity of a watched-clause list; grows dynamically.
internal const val INITIAL_WATCH_CAPACITY: Int = 2

// Boolean variables below this are stored in dense arrays on the trail; larger variables use sparse hash maps.
@InternalKlauseApi
const val TRAIL_DENSE_BOOL_LIMIT: Int = 4_194_304

// Backjumps one learned conflict may cascade through at a node; exceeding falls back to chronological backtracking
// for that conflict.
internal const val MAX_NODE_BACKJUMPS: Int = 64

// Work charged for each atom or Boolean allocated during search.
internal const val DYNAMIC_ATOM_ALLOCATION_WORK: Long = 16L

// A replay walks native history as an eager publication built its proof, under the same allowance. The reader's
// node allowance counts only the terms the replay yields, so a proof reads at the cost of its eager form.
// Exceeding returns AtomPremiseVisit.Limit and declines the learned explanation, falling back to unlearned conflict
// handling.
internal const val PREMISE_REPLAY_VISITS: Int = 4096

// Default maximum nodes visited while expanding an atom premise DAG; exceeding returns AtomPremiseVisit.Limit and
// declines the explanation.
internal const val DEFAULT_ATOM_EXPLANATION_NODES: Int = 4096

// Middle-tier LBD cutoff for learned clauses (Oh, "Between SAT and UNSAT: The Fundamental Difference in CDCL SAT",
// SAT 2015, https://doi.org/10.1007/978-3-319-24318-4_23). Clauses with glueLbd < lbd <= midLbd sit in the middle
// tier; clauses with higher LBD sit in the local tier and are retired first.
internal const val DEFAULT_MID_LBD: Int = 6

// Highest LBD bucket tracked separately in the learned-clause store; clauses with higher LBD share the top local
// bucket.
internal const val MAX_TRACKED_LBD: Int = 64

// Distinct multi-band decision levels scanned linearly in one 64-byte L1 cache line before spilling to an in-place
// sort on the reusable scratchpad when scoring a learned clause's LBD.
internal const val LEARNED_LBD_LINEAR_SCAN_LIMIT: Int = 16

// Minimum retired slots before compacting the flat learned-clause pool and watch lists at a restart boundary when
// retired slots exceed live clauses. Skipped when the restart's reclamation budget is insufficient and retried later.
@InternalKlauseApi
const val LEARNED_COMPACTION_MIN_RETIRED: Int = 1024

// Initial capacities of the flat learned-clause store arrays, which double on demand.
internal const val LEARNED_INITIAL_SIG_CAPACITY: Int = 32
internal const val LEARNED_INITIAL_WATCH_TABLE_SIZE: Int = 32

// Each page spans the 64 literal slots charged together when sweeping empty watch lists.
@InternalKlauseApi
const val WATCH_PAGE_SHIFT: Int = 6

@InternalKlauseApi
const val WATCH_PAGE_MASK: Int = (1 shl WATCH_PAGE_SHIFT) - 1

// Learned row storage: initial policy array grows dynamically.
@InternalKlauseApi
const val LEARNED_POLICY_INITIAL_ROWS: Int = 8

// Each clause page starts its literal slab at least at this floor, doubling on overflow and compacting when live
// literals drop below 1 / CLAUSE_PAGE_COMPACT_DIVISOR of slab capacity.
internal const val CLAUSE_PAGE_MIN_SLAB_CAPACITY: Int = 16
internal const val CLAUSE_PAGE_COMPACT_DIVISOR: Int = 2

// First metadata allocation step past page 0 for staged shared clause pages; grows in two steps (16 -> 64) to drop
// five of six per-page metadata copies without the heap-layout slowdown observed under upfront 64-row allocation.
internal const val CLAUSE_PAGE_STAGED_INITIAL_ROWS: Int = 16

// Highest literal id eligible for dense O(k) stamp equality checks in learned-clause deduplication; larger literal
// ids fall back to a sparse multiset comparison without allocating a large stamp array.
internal const val LEARNED_MAX_DENSE_EQ_LITERAL: Int = 1 shl 20

// Reclamation work charged per retired learned clause during budgeted count-cap reduction.
@InternalKlauseApi
const val LEARNED_RETIRE_WORK: Long = 16L

// Reclamation work reserved per unit of a cleanup step that cannot be interrupted; remaining work defers to the next
// cleanup pass.
internal const val RECLAMATION_ATOMIC_PRICE: Long = 32L

// Exponential-moving-average restart parameters (Biere and Fröhlich, "Evaluating CDCL Restart Schemes", POS 2015,
// https://doi.org/10.29007/89dw): restart when `fastLbd * margin > slowLbd` once `warmup` conflicts have elapsed
// since start and since the previous restart, unless `trailSize > blockingFactor * trailEma` indicates deep progress.
// Trail blocking uses its own faster decay (`EMA_RESTART_TRAIL_ALPHA = 1 / 128`) rather than `slowAlpha = 1 / 16_384`:
// `slowLbd` tracks solve-wide clause quality, whereas trail blocking only guards an active plunge toward a model. A
// 1/16,384 trail decay leaves a sustained deeper trail regime (for instance after target phasing or rephasing) blocking
// restarts for thousands of conflicts in an unsatisfiable subtree, inflating learned clause width and poisoning
// `slowLbd`; at 1/128 a sudden plunge still blocks while a stalled deep trail adapts within ~100 conflicts.
internal const val EMA_RESTART_FAST_ALPHA: Double = 1.0 / 32.0
internal const val EMA_RESTART_SLOW_ALPHA: Double = 1.0 / 16_384.0
internal const val EMA_RESTART_TRAIL_ALPHA: Double = 1.0 / 128.0
internal const val EMA_RESTART_MARGIN: Double = 0.8
internal const val EMA_RESTART_BLOCKING_FACTOR: Double = 1.4
internal const val EMA_RESTART_WARMUP_CONFLICTS: Int = 50

// Minimum additive headroom when growing dynamic Boolean VSIDS heaps and phase-saving tables on atom registration,
// avoiding repeated reallocation when the first few dynamic atoms are registered one at a time.
@InternalKlauseApi
const val DYNAMIC_BOOL_GROWTH_SLACK: Int = 16

// Initial and maximum capacities of VSIDS's active integer conflict-literal pool. The pool grows by doubling up to
// the maximum; reaching the maximum triggers deterministic compaction that retains the highest-activity half and
// drops the coldest half, keeping recent conflict thresholds and equalities live without unbounded memory growth.
// Variables with no open tracked literal fall back to the configured value selector.
internal const val INT_CONFLICT_LITERAL_INITIAL_CAPACITY: Int = 64
internal const val INT_CONFLICT_LITERAL_MAX_SLOTS: Int = 16_384

// Most propagation waves hold one merged Boolean range. Release larger bursts on retraction.
internal const val ASSERTION_QUEUE_INITIAL_CAPACITY: Int = 8

// Log2 clauses per witness-level block in the permanent-lemma scan; matches the clause-page granularity so a single
// trail-stamp check skips 64 already-satisfied clauses after a cursor rewind while keeping invalidation narrow.
internal const val PERMANENT_WITNESS_BLOCK_SHIFT: Int = 6
