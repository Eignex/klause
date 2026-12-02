package com.eignex.klause.lp.engine

import kotlin.math.abs

internal class PopBasicRefresh(
    private val beforeDepth: Int,
    private val depth: Int,
    private val kept: Boolean,
    private val real: Boolean,
    private val sameHeadings: Boolean,
    private val sameScale: Boolean,
    private val sameMatrix: Boolean,
    private val sameRegions: Boolean,
    private val primalOnly: Boolean,
    private val changedSeats: Int,
    private val changedStatuses: Int,
    private val retained: DoubleArray,
    private val tolerance: Double,
) {
    private val comparable
        get() = kept && real && sameHeadings && sameScale && sameMatrix && sameRegions && !primalOnly

    fun compare(fresh: DoubleArray, rhsNanos: Long, ftranNanos: Long) {
        var changedValues = -1
        var beyondTolerance = -1
        var maxDelta = 0.0
        if (comparable) {
            changedValues = 0
            beyondTolerance = 0
            for (row in fresh.indices) {
                val delta = abs(fresh[row] - retained[row])
                if (fresh[row].toBits() != retained[row].toBits()) changedValues++
                if (!delta.isFinite() || delta > tolerance) beyondTolerance++
                maxDelta = maxOf(maxDelta, delta)
            }
        }
        report("recomputed", "changedValues=$changedValues beyondTolerance=$beyondTolerance maxDelta=$maxDelta" +
            " rhsNs=$rhsNanos ftranNs=$ftranNanos")
    }

    fun skip() = report("skipped", "")

    private fun report(status: String, result: String) {
        println(
            "LP_POP_BASIC_REFRESH status=$status priorDepth=$beforeDepth depth=$depth" +
                " kept=$kept real=$real headings=$sameHeadings scale=$sameScale" +
                " matrix=$sameMatrix rhsAndOrigins=$sameRegions primalOnly=$primalOnly" +
                " changedSeats=$changedSeats changedStatuses=$changedStatuses rows=${retained.size} $result",
        )
    }
}
