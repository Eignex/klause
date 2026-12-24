package com.eignex.klause.bnb.linear

import com.eignex.util.numbers.BigFraction

// Every tuning constant of the linear branch and bound that is not a float margin, in one place so that each can be
// read against the others. The float margins are in `BnbLinearMargins.kt`.

// A guard within the integrality tolerance of its value relaxes its row by the coefficient times that tolerance, so a
// wider row takes a slack instead.
internal val MAX_GUARD_COEFFICIENT: BigFraction = BigFraction.ofLong(10_000L)

// Exact linear search: the refutations of its compact frontier and the work spent on them, and the memory of the bound
// coverage it retains.
internal const val FRONTIER_REFUTATION_MAX_ENTRIES: Int = 32
internal const val FRONTIER_REFUTATION_MAX_WORK: Long = 160_000L
internal const val MAX_RETAINED_COVERAGE_BYTES: Long = 512L * 1024L * 1024L
