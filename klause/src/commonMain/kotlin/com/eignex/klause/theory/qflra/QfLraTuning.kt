package com.eignex.klause.theory.qflra

// Every tuning constant of the linear theories that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `QfLraMargins.kt`.

// Optional difference index: declined above this edge count, like the other private difference indexes.
internal const val MAX_DIFFERENCE_INDEX_EDGES: Int = 65_536

// Difference guards poll external cancellation every DIFFERENCE_GUARD_POLL_INTERVAL units, and an attached work meter
// after every debit.
internal const val DIFFERENCE_GUARD_POLL_INTERVAL: Int = 64

// Each open origin costs one sparse query; matches the finite difference propagator's sweep budget.
internal const val DIFFERENCE_GUARD_HEAD_SWEEP_BUDGET: Int = 64

// Work of the shortest paths behind the root bounds of a difference system.
internal const val ROOT_PATH_WORK_LIMIT: Long = 65_536L

// Relative integer branches: the work charged per graph node, and the widest interval between two variables that is
// split.
internal const val RELATIVE_BRANCH_GRAPH_NODE_UNITS: Long = 32L
internal const val RELATIVE_BRANCH_MAX_INTERVAL_WIDTH: Long = 255L

// Integer branch levels from which a fractional point is tried by lattice reduction.
internal const val LATTICE_REDUCTION_THRESHOLD: Int = 4

// Gomory cut feasibility attempt.
internal const val GMI_WORK: Long = 250_000L
internal const val GMI_ALLOCATION: Long = 16L * 1024L * 1024L

// Widest scalar of partial implications and of exact point arithmetic.
internal const val MAX_IMPLICATION_BITS: Int = 4096
internal const val MAX_POINT_BITS: Int = 4096

// Sparse elimination that repairs a point against the equalities.
internal const val MAX_REPAIR_COLUMNS: Int = 10000
internal const val MAX_REPAIR_ENTRIES: Long = 65536L
internal const val MAX_REPAIR_ELIMINATION_WORK: Long = 262144L

// Boolean hints read from a partial point.
internal const val MAX_POINT_HINT_ENTRIES: Int = 65_536
internal const val MAX_POINT_HINT_BITS: Int = 4096
