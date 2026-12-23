package com.eignex.klause.factor.table.internals

// Every tuning constant of the support indexes and diagram kernels, in one place so that each can be read
// against the others.

// Support index: the bytes it may retain, and the rows visited between two yields of a stepped traversal.
internal const val SUPPORT_INDEX_MAX_BYTES: Long = 32L * 1024 * 1024
internal const val SUPPORT_TRAVERSAL_BATCH: Int = 256

// Dense survivor bitsets are bounded so wide interval labels or wide domains use sorted intervals instead.
internal const val MDD_MAX_DENSE_SPAN: Int = 1 shl 18

// Values of a wide layer that one sweep removes one by one.
internal const val MDD_MAX_WIDE_GAP_WALK: Int = 4096

// Path weights: the states and edges of one diagram, and the cells that one propagation state retains.
internal const val MDD_PATH_WEIGHT_MAX_STATES: Int = 8192
internal const val MDD_PATH_WEIGHT_MAX_EDGES: Int = 8192
internal const val MDD_PATH_WEIGHT_MAX_CELLS: Int = 1_048_576

// Largest regular-explanation scratch that a state keeps between calls.
internal const val REGULAR_MAX_RETAINED_CELLS: Int = 1 shl 16
