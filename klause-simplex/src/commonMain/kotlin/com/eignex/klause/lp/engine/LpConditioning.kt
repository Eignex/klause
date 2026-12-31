package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.withinNoScalingWindow
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min

// Structural coefficient magnitudes for `LpScalingView`'s eligibility gate. Logical columns are excluded: their
// unit entries would bias the measurement toward one. Empty rows and columns contribute no ratio.
@InternalKlauseApi
class LpConditioning(
    // 0 when there are no entries.
    val minValue: Double,
    val maxValue: Double,
    // Worst max/min magnitude within one row or column; 1 when none holds two entries.
    val rowRatio: Double,
    val columnRatio: Double,
    val entries: Int,
) {
    val matrixRatio: Double get() = if (minValue > 0.0) maxValue / minValue else 1.0

    // Every magnitude lies inside [0.2, 5], where equilibration declines to scale.
    val withinHighsNoScalingWindow: Boolean get() = withinNoScalingWindow(minValue, maxValue, entries)

    internal companion object {
        val EMPTY: LpConditioning = LpConditioning(0.0, 0.0, 1.0, 1.0, 0)
    }
}

// One pass over a matrix column by column, with `endColumn` after each column's entries.
internal class LpConditioningScan(rows: Int) {
    private var minValue = Double.MAX_VALUE
    private var maxValue = 0.0
    private var entries = 0
    private val rowMin = DoubleArray(rows) { Double.MAX_VALUE }
    private val rowMax = DoubleArray(rows)
    private var colMin = Double.MAX_VALUE
    private var colMax = 0.0
    private var columnRatio = 1.0

    fun add(row: Int, value: Double) {
        val magnitude = abs(value)
        // A structural zero is not an entry: it carries no magnitude to equilibrate and would
        // otherwise drive every ratio to infinity.
        if (magnitude > 0.0) {
            entries++
            minValue = min(minValue, magnitude)
            maxValue = max(maxValue, magnitude)
            colMin = min(colMin, magnitude)
            colMax = max(colMax, magnitude)
            rowMin[row] = min(rowMin[row], magnitude)
            rowMax[row] = max(rowMax[row], magnitude)
        }
    }

    fun endColumn() {
        if (colMax > 0.0) columnRatio = max(columnRatio, colMax / colMin)
        colMin = Double.MAX_VALUE
        colMax = 0.0
    }

    fun result(): LpConditioning {
        if (entries == 0) return LpConditioning.EMPTY
        var rowRatio = 1.0
        for (i in rowMax.indices) if (rowMax[i] > 0.0) rowRatio = max(rowRatio, rowMax[i] / rowMin[i])
        return LpConditioning(minValue, maxValue, rowRatio, columnRatio, entries)
    }
}

// O(nnz), so callers run it once per model.
@InternalKlauseApi
fun lpConditioning(model: LpModel): LpConditioning {
    val scan = LpConditioningScan(model.m)
    for (j in 0 until model.n) {
        model.forEachInColumnD(j) { row, value -> scan.add(row, value) }
        scan.endColumn()
    }
    return scan.result()
}
