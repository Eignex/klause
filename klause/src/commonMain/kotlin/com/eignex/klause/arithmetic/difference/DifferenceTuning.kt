package com.eignex.klause.arithmetic.difference

// Every tuning constant of the difference-graph kernels in one place so matching cadences stay aligned.

// How often a relaxation sweep or cycle walk looks at cancellation: often enough to land inside one pass
// over a large edge set, rarely enough that the check does not show up against the relaxation itself.
internal const val DIFFERENCE_RELAXATION_POLL_INTERVAL: Int = 8192
