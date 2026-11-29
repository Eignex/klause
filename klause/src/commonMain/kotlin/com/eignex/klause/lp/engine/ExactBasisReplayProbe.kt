package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.process.printErrorLine
import kotlin.time.TimeSource

// Controlled replay on the vendored band, dense and wide rational systems.
internal fun exactBasisReplayProbe(
    model: LpModel,
    float: FloatLpResult?,
    cancellation: ExecutionControl,
): CertifiedLpResult? {
    if (model.n !in setOf(24, 32, 56) || model.m < model.n || model.m > 128) return null
    val lower = IntArray(model.n) { -1 }
    val opposite = IntArray(model.n) { -1 }
    val selected = BooleanArray(model.m)
    var maxDenominator = 0
    for (column in 0 until model.n) {
        var negative = 0.0
        var positive = 0.0
        model.forEachRationalColumn(column) { row, value ->
            val magnitude = value.toDouble()
            maxDenominator = maxOf(maxDenominator, value.den.magnitudeBitLength())
            if (magnitude < negative) {
                lower[column] = row
                negative = magnitude
            }
            if (magnitude > positive) {
                opposite[column] = row
                positive = magnitude
            }
        }
        if (lower[column] < 0 || selected[lower[column]]) {
            printErrorLine("basis-replay-ineligible n=${model.n} m=${model.m} column=$column")
            return null
        }
        selected[lower[column]] = true
    }
    fun probe(label: String, work: Long): ExactBasisVerification {
        val headings = IntArray(model.n + selected.count { !it })
        for (i in 0 until model.n) headings[i] = i
        var slot = model.n
        val statuses = Array(model.numVars) { VarStatus.BASIC }
        for (row in selected.indices) {
            if (selected[row]) {
                statuses[model.n + row] = if (model.exactBounds(model.n + row).fixed) VarStatus.FIXED
                else VarStatus.AT_LOWER
            } else headings[slot++] = model.n + row
        }
        val clock = TimeSource.Monotonic.markNow()
        val result = verifyExactBasis(
            model, Basis(headings, statuses), cancellation = cancellation,
            limits = ExactBasisLimits(RationalBasisLimits(work = work, allocationBytes = 128L shl 20)),
        )
        val metrics = result.metrics
        printErrorLine("basis-replay label=$label n=${model.n} m=${model.m} " +
            "rank=${result.singularRank} decline=${metrics.decline} workCap=$work used=${metrics.work} " +
            "allocation=${metrics.allocation} ns=${clock.elapsedNow().inWholeNanoseconds} " +
            "fill=${metrics.peakFill} bits=${metrics.maxBits} builds=${metrics.builds} restarts=${metrics.restarts} " +
            "solves=${metrics.solves} witness=${result.witness != null} bound=${result.bound != null}")
        return result
    }
    probe("tight", 45_000L)
    probe("medium", 400_000L)
    val generous = probe("full", 10_000_000L)
    val duplicate = opposite.first()
    if (model.n == 32 && maxDenominator <= 20 && duplicate >= 0 && !selected[duplicate]) {
        selected[lower.last()] = false
        selected[duplicate] = true
        probe("singular", 10_000_000L)
    }
    if (generous.witness == null || cancellation()) return null
    return CertifiedLpResult(float, generous.bound, generous.witness, null, null, false, { null },
        basisVerification = generous.metrics)
}
