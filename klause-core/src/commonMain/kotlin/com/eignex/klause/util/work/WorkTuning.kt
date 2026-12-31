package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi

// Cooperative construction: the elements visited between two yields.
@InternalKlauseApi
const val CONSTRUCTION_BATCH_SIZE: Int = 256

// Bound the delay to the next clock read by both calls and charged work.
internal const val POLL_STRIDE_CALLS = 64
internal const val POLL_STRIDE_UNITS = 4_096L

// Arithmetic batches debit locally until the quantum expires or the operation exits.
@InternalKlauseApi
const val ARITHMETIC_QUANTUM = 8_192
internal const val ARITHMETIC_RESERVATION = 32_768

// Scalar scans amortize admission across visits. A large visit must still check for a stop between batches.
internal const val SCAN_RESERVATION = 65_536
internal const val SCAN_GRANTS_PER_CHECK = 64
