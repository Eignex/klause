package com.eignex.klause.theory.euf

// Every tuning constant of the EUF and equality-sharing components, gathered in one place.

// Power-of-two mask (every 64 steps) matching `DIFFERENCE_GUARD_POLL_INTERVAL` to amortize wall-clock
// cancellation polling inside merge, propagation, and arrangement loops while bounding check latency.
internal const val EUF_CANCELLATION_POLL_MASK: Int = 63

// Batch threshold for forwarding congruence-closure work debits to the cancellation work meter, matching
// the 64-step poll stride to cut per-merge virtual calls while flushing exact totals on loop exit.
internal const val EUF_CHARGE_FLUSH_THRESHOLD: Long = 64L
