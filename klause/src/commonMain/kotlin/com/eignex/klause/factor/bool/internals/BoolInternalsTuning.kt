package com.eignex.klause.factor.bool.internals

// Every tuning constant of the at-most-one clique analysis, in one place so that each can be read against the
// others.

// Counted in conflict-graph neighbour visits, which grow with clique overlap rather than clique count:
// a few wide overlapping at-most-ones cost more than many disjoint binary ones. Once exhausted, remaining cliques are
// kept unextended for the rest of the merge pass.
internal const val CLIQUE_MERGE_WORK_BUDGET: Long = 20_000_000L

// Mask on clique index for polling cancellation during clique extension (every 64 cliques).
internal const val CLIQUE_MERGE_CANCEL_POLL_MASK: Int = 0x3F

// Charge clique-extension work in simplex-operation units.
internal const val CLIQUE_MERGE_WORK_WEIGHT: Long = 5L

// Work charged for collecting the base cliques, building their conflict graph, and extending and pruning them
// under source funding.
internal const val CLIQUE_COLLECTION_WORK_PER_FACTOR: Long = 96L
internal const val CLIQUE_COLLECTION_WORK_PER_LITERAL: Long = 32L
internal const val CLIQUE_GRAPH_WORK_PER_MEMBERSHIP: Long = 32L
internal const val CLIQUE_SOURCE_NEIGHBOUR_WORK_WEIGHT: Long = 16L
internal const val CLIQUE_SOURCE_PRUNE_WORK_PER_MEMBERSHIP: Long = 24L
