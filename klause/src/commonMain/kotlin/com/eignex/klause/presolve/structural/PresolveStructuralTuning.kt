package com.eignex.klause.presolve.structural

// Every tuning constant of the structural presolve passes, in one place so that each can be read against
// the others.

// Structural reduction: every factor is charged; hook candidates also pay for their columns.
internal const val STRUCTURAL_WORK_WEIGHT: Long = 10L

// Comparison clause folding.
internal const val COMPARISON_FOLD_WORK_WEIGHT: Long = 10L

// Work units per factor, column, term, signature entry or rewrite visit of duplicate columns.
internal const val DUPLICATE_COLUMNS_WORK_WEIGHT: Long = 10L

// Compact factor expansion: factors exceeding these caps stay unexpanded with their native propagators.
internal const val COMPACT_EXPANSION_WORK_WEIGHT: Long = 4L
internal const val MAX_EXPANDED_BINS: Int = 64
internal const val COMPLEMENT_EXPAND_CAP: Long = 65_536L
internal const val DENSE_REGULAR_CAP: Long = 65_536L

// Reified global expansion.
internal const val REIFIED_EXPANSION_WORK_WEIGHT: Long = 10L

// Subset domination: rows wider than SUBSET_WIDTH_CAP are ignored; exceeding SUBSET_VISIT_CAP pauses and resumes
// on the next call; reaching SUBSET_PAIR_CAP stops further pair comparisons while remembered pairs remain active.
internal const val SUBSET_WIDTH_CAP: Int = 128
internal const val SUBSET_VISIT_CAP: Int = 65_536
internal const val SUBSET_PAIR_CAP: Int = 65_536
internal const val SUBSET_WORK_WEIGHT: Long = 10L
