package com.eignex.klause.solver.resources

import kotlin.math.ceil

// Converts simplex and node-LP work to approximate CP-node cost for slice accounting.
internal const val LP_WORK_PER_NODE: Long = 600L

// Converts component theory work (such as exact polynomial arithmetic) to approximate CP-node cost for slice
// accounting; follows [LP_WORK_PER_NODE] so complete and local-search polynomial arms price work at the same rate.
internal const val THEORY_WORK_PER_NODE: Long = LP_WORK_PER_NODE

// Converts propagation visits to approximate CP-node cost without changing slice sizes.
internal const val PROPAGATION_WORK_PER_NODE: Long = 4_000L

internal fun instructionAllowance(nodes: Long): Long =
    if (nodes < 0L) Long.MAX_VALUE else ceil(nodes * LS_INSTRUCTIONS_PER_WORK).toLong()

// LP work in local-search moves, at the rates a portfolio weighs a node by: LP work per node, and moves per
// node. Rounded up, so a completion is never free.
internal fun lpWorkToMoves(lpWork: Double): Long =
    ceil(lpWork / LP_WORK_PER_NODE * LS_INSTRUCTIONS_PER_WORK).toLong().coerceAtLeast(1L)
