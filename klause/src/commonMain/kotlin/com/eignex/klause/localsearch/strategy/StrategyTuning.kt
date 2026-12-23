package com.eignex.klause.localsearch.strategy

// Every tuning constant of the local search strategies, in one place so that each can be read against the
// others.

// Temperature of a Metropolis acceptance whose schedule sets none.
internal const val DEFAULT_METROPOLIS_TEMPERATURE: Double = 1.0

// Initial size of the candidate pools.
internal const val INITIAL_POOL_CAPACITY: Int = 16
