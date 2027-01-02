package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.withinNoScalingWindow
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min

// The eligibility gate considers only structural coefficients. Unit slack columns would bias the range toward one.
@InternalKlauseApi
class LpConditioning(
    // 0 when there are no entries.
    val minValue: Double,
    val maxValue: Double,
    // Worst max/min magnitude within a row, or 1 when no row holds two entries.
    val rowRatio: Double,
    val entries: Int,
) {
    val matrixRatio: Double get() = if (minValue > 0.0) maxValue / minValue else 1.0

    // Every magnitude lies inside [0.2, 5], where equilibration declines to scale.
    val withinHighsNoScalingWindow: Boolean get() = withinNoScalingWindow(minValue, maxValue, entries)

    internal companion object {
        val EMPTY: LpConditioning = LpConditioning(0.0, 0.0, 1.0, 0)
    }
}

@InternalKlauseApi
fun lpConditioning(model: LpModel): LpConditioning {
    var minValue = Double.MAX_VALUE
    var maxValue = 0.0
    var entries = 0
    val rowMin = DoubleArray(model.m) { Double.MAX_VALUE }
    val rowMax = DoubleArray(model.m)
    for (j in 0 until model.n) {
        model.forEachInColumnD(j) { row, value ->
            val magnitude = abs(value)
            // Structural zeroes carry no magnitude and would drive the ratios to infinity.
            if (magnitude > 0.0) {
                entries++
                minValue = min(minValue, magnitude)
                maxValue = max(maxValue, magnitude)
                rowMin[row] = min(rowMin[row], magnitude)
                rowMax[row] = max(rowMax[row], magnitude)
            }
        }
    }
    if (entries == 0) return LpConditioning.EMPTY
    var rowRatio = 1.0
    for (i in rowMax.indices) if (rowMax[i] > 0.0) rowRatio = max(rowRatio, rowMax[i] / rowMin[i])
    return LpConditioning(minValue, maxValue, rowRatio, entries)
}
