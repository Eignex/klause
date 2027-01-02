package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

// Contiguous column promotion. Covers up to 1M byte-column or 256K int-column variables in flat arrays
// without paged double-indirection while still capping overlapping copy bytes on very large sparse models.
@InternalKlauseApi
const val COLUMN_PROMOTION_MAX_BYTES: Int = 1_048_576

// A scan without worker polling uses the same interval between live checks as a bound worker.
internal const val STOP_POLL_INTERVAL = 1_024
