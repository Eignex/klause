package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class LpPointActivityCensus {
    private class CheckedPoint(val model: ExactLpModel, val coordinates: List<BigFraction>)

    private var previous: CheckedPoint? = null

    fun observe(model: ExactLpModel, result: CertifiedLpResult) {
        if (result.certificationReused || (result.reconstruction?.pointSuccesses ?: 0) == 0) return
        val source = result.exactPrimal ?: return
        if (source.size != model.n) return

        val start = monotonicNanos()
        val current = List(model.n) { j ->
            val origin = model.column(j).origin.value
            if (origin.isZero) source[j] else source[j] - origin
        }
        val before = previous?.takeIf { model.sharesPointActivityInputs(it.model) }?.coordinates
        val touched = BooleanArray(model.m)
        var columnsChanged = 0
        var fullProducts = 0L
        var deltaProducts = 0L
        var integerCoordinates = 0
        for (j in current.indices) {
            val value = current[j]
            val entries = model.columnEntries(j)
            if (value.den == BIG_ONE) integerCoordinates++
            if (!value.isZero) fullProducts += entries.size
            if (before == null || value == before[j]) continue
            columnsChanged++
            deltaProducts += entries.size
            for (entry in entries) touched[entry.row] = true
        }
        val rowsTouched = touched.count { it }
        previous = CheckedPoint(model, current)
        val nanos = monotonicNanos() - start
        println(
            "LP_POINT_ACTIVITY columns=${model.n} rows=${model.m} sameInputs=${before != null} " +
                "integerCoordinates=$integerCoordinates columnsChanged=$columnsChanged rowsTouched=$rowsTouched " +
                "fullProducts=$fullProducts deltaProducts=$deltaProducts nanos=$nanos",
        )
    }
}
