package com.eignex.klause.theory

// Every tuning constant of the shared theory layer, in one place so that each can be read against the others.

// Allocation allowed to the refinement and to the exact continuation of one real cell.
internal const val CELL_EXACT_ALLOCATION: Long = 256L * 1024L * 1024L

// Most cases a factor is split into to make it linear under each of them.
internal const val MAX_CONDITIONED_LINEAR_CASES: Int = 4096
