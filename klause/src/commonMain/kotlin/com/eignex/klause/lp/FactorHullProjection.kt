package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor

internal fun Factor.lpHullFamily(): HullFamily? = when (this) {
    is ArrayMinMax -> if (!isReal) HullFamily.ARRAY_MIN_MAX else null
    is Element -> if (!isReal) HullFamily.ELEMENT else null
    is GlobalCardinality -> HullFamily.GCC_COUNT
    is Mdd -> HullFamily.MDD
    is NValue -> HullFamily.NVALUE
    is Product -> if (isInteger) HullFamily.PRODUCT else null
    is Regular -> HullFamily.REGULAR
    is Table -> HullFamily.TABLE
    else -> null
}

internal fun Factor.lpHullEnabled(flags: HullFlags, elementIndexes: Set<Int>? = null): Boolean =
    (lpHullFamily()?.let(flags::enabled) ?: true) &&
        (this !is Element || isReal || elementIndexes == null || idx in elementIndexes)

// `null` wherever the build emits no hull, open-sided columns included, so the gate never sizes a
// family the relaxation declines.
internal fun Factor.estimateLpHull(boxes: RootBoxes): LpSizeEstimate? = when (this) {
    is Element -> if (!isReal) estimateLpHull(boxes) else null
    is GlobalCardinality -> estimateLpHull(boxes)
    is Mdd -> estimateLpHull(boxes)
    is NValue -> estimateLpHull(boxes)
    is Regular -> estimateLpHull(boxes)
    is Table -> estimateLpHull(boxes)
    else -> null
}

internal suspend fun SequenceScope<Unit>.prepareLpHull(
    factor: Factor,
    boxes: RootBoxes,
): LpSizeEstimate? = when (factor) {
    is Element -> if (!factor.isReal) prepareLpHull(factor, boxes) else null
    is GlobalCardinality -> prepareLpHull(factor, boxes)
    is Mdd -> prepareLpHull(factor, boxes)
    is NValue -> prepareLpHull(factor, boxes)
    is Regular -> prepareLpHull(factor, boxes)
    is Table -> prepareLpHull(factor, boxes)
    else -> null
}
