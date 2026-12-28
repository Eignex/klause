package com.eignex.klause.theory.qflra

// Every tuning constant of the linear theories that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `QfLraMargins.kt`.

// Optional difference index: declined above this edge count, skipping optional guard propagation or falling back to
// standard branching.
internal const val MAX_DIFFERENCE_INDEX_EDGES: Int = 65_536

// Difference guards poll external cancellation every DIFFERENCE_GUARD_POLL_INTERVAL units, and an attached work meter
// after every debit.
internal const val DIFFERENCE_GUARD_POLL_INTERVAL: Int = 64

// Each open origin costs one sparse query; matches the finite difference propagator's sweep budget. Exceeding stops
// the sweep pass and resumes from the saved cursor on the next propagate call.
internal const val DIFFERENCE_GUARD_HEAD_SWEEP_BUDGET: Int = 64

// Work of the shortest paths behind the root bounds of a difference system; exceeding skips root-bound publishing
// and lets search continue without those tightened bounds.
internal const val ROOT_PATH_WORK_LIMIT: Long = 65_536L

// Relative integer branches: the work charged per graph node, and the widest interval between two variables that is
// split; wider intervals fall back to standard branching.
internal const val RELATIVE_BRANCH_GRAPH_NODE_UNITS: Long = 32L
internal const val RELATIVE_BRANCH_MAX_INTERVAL_WIDTH: Long = 255L

// Integer branch levels from which a fractional point is tried by lattice reduction; standard splitting runs below.
internal const val LATTICE_REDUCTION_THRESHOLD: Int = 4

// Gomory cut feasibility attempt; exceeding work or allocation returns null and falls back to lattice reduction or
// integer branching.
internal const val GMI_WORK: Long = 250_000L
internal const val GMI_ALLOCATION: Long = 16L * 1024L * 1024L

// Widest scalar of partial implications; exceeding skips that optional propagation.
internal const val MAX_IMPLICATION_BITS: Int = 4096

// Boolean hints read from a partial point; exceeding skips phase hints and keeps baseline branching polarity.
internal const val MAX_POINT_HINT_ENTRIES: Int = 65_536
internal const val MAX_POINT_HINT_BITS: Int = 4096

// Strict-margin exact bound reconstruction backoff on repeated MISSING_BOUND_SIDE rejections.
// Threshold (4) tolerates brief transient rejections during an initial plunge before backing off sustained >99%
// reconstruction failure runs observed on open-column QF_LRA models (5,708 rejections in 5,713 reconstructions).
// Exponential skip window (4..256) keeps amortized failed-reconstruction overhead under 1% during long streaks while
// keeping fast direct and support-dual bound checks active on every zero-margin check so early partial conflicts stay
// intact, and re-probing at least every 256 checks so newly bounded subtrees recover reconstruction; any certified
// non-negative reconstructed margin bound resets backoff immediately.
internal const val STRICT_MARGIN_BOUND_BACKOFF_THRESHOLD: Int = 4
internal const val STRICT_MARGIN_BOUND_BACKOFF_INITIAL: Int = 4
internal const val STRICT_MARGIN_BOUND_BACKOFF_MAX: Int = 256

// Partial-node exact LP backoff when internal propagation escalates beyond fast float simplex (for example on
// wide-integer models whose bounds require exact rational continuation or reconstruction) without finding a conflict.
// Threshold (4) lets brief plunges detect immediate exact conflicts before backing off sustained non-conflicting
// exact partial solves. Exponential skip window (4..128) keeps amortized exact partial-check cost low on SAT plunges
// while still re-probing periodically, keeping direct bound conflicts and retained-point checks active on every node,
// and running full exact LP at decision level 0, integer branching, and every leaf check; any partial conflict or fast
// float solve resets backoff immediately.
internal const val PARTIAL_EXACT_LP_BACKOFF_THRESHOLD: Int = 4
internal const val PARTIAL_EXACT_LP_BACKOFF_INITIAL: Int = 4
internal const val PARTIAL_EXACT_LP_BACKOFF_MAX: Int = 128
