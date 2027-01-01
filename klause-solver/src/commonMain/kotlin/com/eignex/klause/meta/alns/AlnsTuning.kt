package com.eignex.klause.meta.alns

// Every tuning constant of ALNS that is neither an option default nor a float margin, in one place so that each can be
// read against the others.

// Bootstrap by backtracking: exceeding either cap ends CP bootstrap and falls back to local-search bootstrap.
internal const val ALNS_BT_BOOTSTRAP_FRACTION: Double = 0.5

// Bounds the bootstrap on a deadline-free run, where `shorten` cannot bound by time.
internal const val ALNS_BOOTSTRAP_DECISIONS: Long = 50_000L

// Connected repair: exceeding a slice or fragment budget yields back to ordinary ALNS iterations and resumes on the
// next slice.
internal const val CONNECTED_REPAIR_INSTRUCTIONS: Long = 120_000L
internal const val CONNECTED_REPAIR_SHARE: Long = 4L
internal const val CONNECTED_FRAGMENT_DECISIONS: Long = 20_000L

// Exponent of the Shaw bias `u^SHAW_EXPONENT` with which destroy operators pick.
internal const val SHAW_EXPONENT: Double = 3.0

// Ring-buffer capacity for cached scored points; older entries are evicted and re-scored on demand.
internal const val SCORED_ALNS_HELD_POINTS: Int = 4

// Adaptive neighborhood-size bandit (3 arms: single, half, full coordinate release) in `NeighborhoodAlns`:
// `reaction = 0.2` with `segmentLength = 1` blends `w_i = 0.8 * w_i + {1.0, 0.2}` on improvement vs non-improvement.
internal const val NEIGHBORHOOD_BANDIT_ARMS: Int = 3
internal const val NEIGHBORHOOD_BANDIT_REACTION: Double = 0.2
internal const val NEIGHBORHOOD_IMPROVED_REWARD: Double = 5.0
internal const val NEIGHBORHOOD_REJECTED_REWARD: Double = 1.0
