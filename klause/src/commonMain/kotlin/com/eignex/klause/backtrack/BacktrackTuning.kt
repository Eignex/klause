package com.eignex.klause.backtrack

import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds

// Every tuning constant of the backtracking search outside its params types, in one place so that each can be read
// against the others.

// Ceiling on the adaptive cancellation cadence (nodes between deadline polls); slow instances adapt below it.
internal const val CANCEL_CHECK_INTERVAL: Int = 256

// Target wall-clock gap (ms) between deadline polls, so deadline overshoot stays about this small whatever the
// per-node cost.
internal const val CANCEL_CHECK_TARGET_MS: Long = 5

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

// Root inprocessing.
internal const val PROBE_NEIGHBORHOOD_CLAUSES: Int = 16
internal const val PROBE_NEIGHBORHOOD_LITERALS: Int = 8
internal const val ROOT_LITERAL_LIMIT: Int = 8192

// Binary implications admitted from root probes, and the work charged per step.
internal const val PROBE_IMPLICATION_LIMIT: Int = 64
internal const val PROBE_IMPLICATION_CAPTURE_WORK: Int = 16
internal const val PROBE_IMPLICATION_REASON_WORK: Int = 5
internal const val PROBE_IMPLICATION_ADMISSION_WORK: Int = 8

// Subsumption.
internal const val SUBSUMPTION_INDEX_CLAUSES: Int = 1024

// Parity inprocessing.
internal const val PARITY_WORK_CAP: Long = 4_194_304L
internal const val PARITY_MAX_SCRATCH_BYTES: Long = 4L * 1024L * 1024L
internal const val PARITY_MAX_ATTACH_BYTES: Long = 4L * 1024L * 1024L
internal const val PARITY_INITIAL_TABLE_CAPACITY: Int = 256
internal const val PARITY_MAX_LEARNED_BINARY_SCAN: Int = 256

// Caps admitting a pooled or previous candidate (pin check and real completion), composed with the run's own
// token: it bounds a run with budget to spare whose completion runs away.
internal val LP_VERIFY_BUDGET: Duration = 100.milliseconds
