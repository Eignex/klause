package com.eignex.klause.util.numeric

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.mulExactOrNull

// The least common multiple of two positive values, or null when it leaves the `Long` range.
@InternalKlauseApi
fun lcmOrNull(a: Long, b: Long): Long? = mulExactOrNull(a / gcdMagnitude(a, b).toLong(), b)
