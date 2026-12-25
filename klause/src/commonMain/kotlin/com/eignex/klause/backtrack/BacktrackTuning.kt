package com.eignex.klause.backtrack

import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds

// Every tuning constant of the backtracking search outside its params types, in one place so that each can be read
// against the others.

// Converts simplex and node-LP work to approximate CP-node cost for slice accounting.
internal const val LP_WORK_PER_NODE: Long = 600L

// Converts propagation visits to approximate CP-node cost without changing slice sizes.
internal const val PROPAGATION_WORK_PER_NODE: Long = 4_000L

// Learned store reductions.
internal const val LEARNED_CAP_ADMISSION_DIVISOR: Int = 10
internal const val LEARNED_FIRST_REDUCTION_CONFLICTS: Long = 300L
internal const val LEARNED_REDUCTION_INTERVAL_INCREMENT: Long = 300L
internal const val LEARNED_IDLE_RETIRED_PER_MILLE: Int = 750

// Root learned retirement.
internal const val RETIREMENT_CAPTURE_WORK: Long = 2L

// Root inprocessing: PROBE_NEIGHBORHOOD_CLAUSES caps learned clauses loaded into one probe neighborhood; longer
// learned clauses past PROBE_NEIGHBORHOOD_LITERALS are skipped; exceeding ROOT_LITERAL_LIMIT ends the current root
// simplification/vivification/subsumption/probe slice and resumes on the next pass (skipping single clauses wider
// than the limit).
internal const val PROBE_NEIGHBORHOOD_CLAUSES: Int = 16
internal const val PROBE_NEIGHBORHOOD_LITERALS: Int = 8
internal const val ROOT_LITERAL_LIMIT: Int = 8192

// Binary implications admitted from root probes (exceeding stops admitting further implications while failed-literal
// units still run), and the work charged per step.
internal const val PROBE_IMPLICATION_LIMIT: Int = 64
internal const val PROBE_IMPLICATION_CAPTURE_WORK: Int = 16
internal const val PROBE_IMPLICATION_REASON_WORK: Int = 5
internal const val PROBE_IMPLICATION_ADMISSION_WORK: Int = 8

// Subsumption: caps clauses indexed in one slice; the round-robin cursor continues on the next restart.
internal const val SUBSUMPTION_INDEX_CLAUSES: Int = 1024

// Parity inprocessing: exceeding work, scratch-byte, or attach-byte caps aborts the pass or skips attaching further
// Gaussian XOR components (leaving clauses to normal CDCL/CP); PARITY_INITIAL_TABLE_CAPACITY grows dynamically;
// learned binaries past PARITY_MAX_LEARNED_BINARY_SCAN are omitted from parity cube extraction.
internal const val PARITY_WORK_CAP: Long = 4_194_304L
internal const val PARITY_MAX_SCRATCH_BYTES: Long = 4L * 1024L * 1024L
internal const val PARITY_MAX_ATTACH_BYTES: Long = 4L * 1024L * 1024L
internal const val PARITY_INITIAL_TABLE_CAPACITY: Int = 256
internal const val PARITY_MAX_LEARNED_BINARY_SCAN: Int = 256

// Caps admitting a pooled or previous candidate (pin check and real completion), composed with the run's own
// token: it bounds a run with budget to spare whose completion runs away. Exceeding drops that initial candidate
// without adopting it and starts search normally.
internal val LP_VERIFY_BUDGET: Duration = 100.milliseconds

// Clause primal: private repairs that propose models of an all-clause problem to the search.
// Part of the remaining time the clause primal may use: one over this divisor. A run that states neither a deadline
// nor a solve budget is limited by the active time alone.
internal const val CLAUSE_PRIMAL_TIME_DIVISOR: Long = 2L

// Caps the clause primal's active time over the whole solve. Once reached the primal ends for good and the traversal
// keeps the rest of the run. Under work scheduling no clock ends it.
internal const val CLAUSE_PRIMAL_ACTIVE_MILLIS: Long = 5_000L

// Time one call may take when its caller states none. The primal pauses there and the next call resumes it.
internal const val CLAUSE_PRIMAL_DEFAULT_CALL_MILLIS: Long = 2_500L

// Time one polishing pass may take. It pauses there and the next call resumes it.
internal val CLAUSE_PRIMAL_POLISHING_BUDGET: Duration = 100.milliseconds

// Most variables with a cost the clause primal takes on. An objective with more is left to the traversal alone.
internal const val CLAUSE_PRIMAL_MAX_COST_VARIABLES: Int = 64
