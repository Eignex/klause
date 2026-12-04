package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

internal fun observeIntegralPointShape(authority: ReconstructionAuthority, primal: List<BigFraction>) {
    val start = monotonicNanos()
    val termBits = IntArray(authority.m)
    val termCounts = IntArray(authority.m)
    val integralPoint = primal.all { it.den == BIG_ONE }
    var integralActivities = integralPoint
    var products = 0L
    for (row in authority.rhs.indices) {
        val rhs = authority.rhs[row]
        if (rhs.den != BIG_ONE) integralActivities = false
        if (rhs.isZero) continue
        termBits[row] = rhs.num.magnitudeBitLength()
        termCounts[row] = 1
    }
    for (column in primal.indices) {
        val coordinate = primal[column]
        if (coordinate.isZero) continue
        val bits = coordinate.num.magnitudeBitLength()
        for ((row, coefficient) in authority.matrix[column]) {
            if (coefficient.isZero) continue
            if (coefficient.den != BIG_ONE) integralActivities = false
            termBits[row] = maxOf(termBits[row], bits + coefficient.num.magnitudeBitLength())
            termCounts[row]++
            products++
        }
    }
    var activityBits = 0
    if (integralActivities) {
        for (row in termCounts.indices) {
            val count = termCounts[row]
            if (count == 0) continue
            val additionBits = Int.SIZE_BITS - (count - 1).countLeadingZeroBits()
            activityBits = maxOf(activityBits, termBits[row] + additionBits)
        }
    }
    val integralBounds = authority.bounds.all { bounds ->
        (bounds.lower == null || bounds.lower.number.value.den == BIG_ONE) &&
            (bounds.upper == null || bounds.upper.number.value.den == BIG_ONE)
    }
    val integralObjective = authority.costs.all { it.den == BIG_ONE } &&
        authority.constant.den == BIG_ONE && authority.external.den == BIG_ONE && authority.scale == BigFraction.ONE
    val integralOrigins = authority.origins.all { it.den == BIG_ONE }
    val nanos = monotonicNanos() - start
    println(
        "LP_INTEGRAL_POINT columns=${authority.n} rows=${authority.m} integralPoint=$integralPoint " +
            "integralActivities=$integralActivities activityBits=$activityBits integralBounds=$integralBounds " +
            "integralObjective=$integralObjective integralOrigins=$integralOrigins products=$products nanos=$nanos",
    )
}
