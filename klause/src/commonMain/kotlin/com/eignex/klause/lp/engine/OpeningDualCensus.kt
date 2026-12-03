package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal enum class OpeningDualClock { TOTAL, DUALS, BTRAN, KERNEL, QUALITY, GATHER, PRICING }

internal class OpeningDualSample(val index: Int) {
    val nanos = LongArray(OpeningDualClock.entries.size)
    var rhsEntries = -1
    var outputEntries = -1
    var pricingWork = 0L
    var feasible = false
    var qualitySampled = false
    var sameFactorAsPrevious = false
    var sameRhsAsPrevious = false
}

internal inline fun <T> OpeningDualSample?.timed(stage: OpeningDualClock, block: () -> T): T {
    if (this == null) return block()
    val start = TimeSource.Monotonic.markNow()
    try {
        return block()
    } finally {
        nanos[stage.ordinal] += start.elapsedNow().inWholeNanoseconds
    }
}

internal class OpeningDualCensus {
    private val samples = ArrayList<OpeningDualSample>()
    var active: OpeningDualSample? = null
        private set
    private var basisVersion = 0L
    private var objectiveVersion = 0L
    private var lastBasis = -1L
    private var lastObjective = -1L
    private var lastEntries = -1
    private var openingCount = 0

    fun open(): OpeningDualSample = OpeningDualSample(++openingCount).also { active = it }

    fun close(sample: OpeningDualSample) {
        samples += sample
        active = null
    }

    fun basisChanged() {
        basisVersion++
    }

    fun objectiveChanged() {
        objectiveVersion++
    }

    fun observeObjectiveRhs(entries: Int) {
        active?.let {
            it.rhsEntries = entries
            it.sameFactorAsPrevious = lastBasis == basisVersion
            it.sameRhsAsPrevious = (lastEntries == 0 && entries == 0) ||
                (it.sameFactorAsPrevious && lastObjective == objectiveVersion)
        }
        lastBasis = basisVersion
        lastObjective = objectiveVersion
        lastEntries = entries
    }

    fun report(rows: Int, columns: Int) {
        for (sample in samples) {
            println(buildString {
                append("; OPENING_DUAL_CHECK index=${sample.index} rows=$rows columns=$columns")
                append(" rhs=${sample.rhsEntries} output=${sample.outputEntries} pricingWork=${sample.pricingWork}")
                append(" feasible=${sample.feasible} qualitySampled=${sample.qualitySampled}")
                append(" sameFactors=${sample.sameFactorAsPrevious} sameRhs=${sample.sameRhsAsPrevious}")
                for (clock in OpeningDualClock.entries) append(" ${clock.name}=${sample.nanos[clock.ordinal]}")
            })
        }
        samples.clear()
    }
}
