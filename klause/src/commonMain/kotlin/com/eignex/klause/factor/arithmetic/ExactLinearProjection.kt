package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.IntegerConstants

internal fun IntegerConstants.permitsCompactPropagation(reified: Boolean): Boolean {
    // Endpoint complements can escape Long, and a widened interval cannot certify either endpoint.
    if (reified && (bound == Long.MIN_VALUE || bound == Long.MAX_VALUE)) return false
    // This coefficient budget keeps activity and residuals inside signed 128 bits even on full Long domains.
    var remaining = Long.MAX_VALUE
    for (index in 0 until coefficients.size) {
        val coefficient = coeff(index)
        if (coefficient == Long.MIN_VALUE) return false
        val magnitude = if (coefficient < 0L) -coefficient else coefficient
        if (magnitude > remaining) return false
        remaining -= magnitude
    }
    return true
}
