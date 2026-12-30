package com.eignex.klause.lowering

// Bit-vector slice materialization: chunk size for cancellation polling while copying one backing
// leaf array into an incrementally grown literal buffer, matching `QUOTED_SYMBOL_SCAN_POLL_CADENCE`
// so wide leaves respond promptly to cancellation without paying per-bit callback overhead.
internal const val INT_BIT_SLICE_COPY_POLL_CADENCE: Int = 64
