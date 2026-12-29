package com.eignex.klause.util

import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.mulExactOrNull

// The least common multiple of two positive values, or null when it leaves the `Long` range.
internal fun lcmOrNull(a: Long, b: Long): Long? = mulExactOrNull(a / gcdMagnitude(a, b).toLong(), b)
