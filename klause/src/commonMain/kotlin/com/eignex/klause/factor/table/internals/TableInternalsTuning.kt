package com.eignex.klause.factor.table.internals

// Every tuning constant of the support indexes and diagram kernels, in one place so that each can be read
// against the others.

// Support index: indexes exceeding the byte cap are not cached and fall back to unindexed full scans; stepped
// traversals yield after each batch of rows.
internal const val SUPPORT_INDEX_MAX_BYTES: Long = 32L * 1024 * 1024
internal const val SUPPORT_TRAVERSAL_BATCH: Int = 256

// Minimum live-tuple threshold below which STR2 clears rejected rows directly instead of delta-filtering.
internal const val TABLE_STR2_DELTA_MIN_WORK: Int = 64

// Dense survivor bitsets are bounded so wide interval labels or wide domains use sorted intervals instead.
internal const val MDD_MAX_DENSE_SPAN: Int = 1 shl 18

// Values of a wide layer that one sweep removes one by one; wider interior gaps fall back to bounds tightening
// (or a sparse domain walk if the domain span fits this cap).
internal const val MDD_MAX_WIDE_GAP_WALK: Int = 4096

// Path weights: above any of these caps path-weight building returns null and value ordering uses edge-support counts.
internal const val MDD_PATH_WEIGHT_MAX_STATES: Int = 8192
internal const val MDD_PATH_WEIGHT_MAX_EDGES: Int = 8192
internal const val MDD_PATH_WEIGHT_MAX_CELLS: Int = 1_048_576

// Largest regular-explanation scratch that a state keeps between calls; larger scratch is allocated transiently.
internal const val REGULAR_MAX_RETAINED_CELLS: Int = 1 shl 16
