package com.eignex.klause.meta.coreguided

// Every tuning constant of core-guided optimization, in one place so that each can be read against the others.

// Core deletion refinement: cores or models outside these bounds, or runs exceeding the work limit, return the
// unrefined core and continue OLL search.
internal const val CORE_REFINEMENT_WORK_LIMIT: Long = 32_768L
internal const val CORE_REFINEMENT_MIN_LITERALS: Int = 2
internal const val CORE_REFINEMENT_MAX_LITERALS: Int = 32
internal const val CORE_REFINEMENT_MAX_VARS: Long = 4_096L
internal const val CORE_REFINEMENT_MAX_FACTORS: Int = 4_096

// Auto-mode core refinement: cores outside the size range skip refinement; inside the range at most this many
// cheapest literals are probed under the auto work limit before keeping the unrefined core.
internal const val CORE_AUTO_REFINEMENT_MIN_LITERALS: Int = 3
internal const val CORE_AUTO_REFINEMENT_MAX_LITERALS: Int = 16
internal const val CORE_AUTO_REFINEMENT_CANDIDATES: Int = 2
internal const val CORE_AUTO_REFINEMENT_WORK_LIMIT: Long = 2_048L
