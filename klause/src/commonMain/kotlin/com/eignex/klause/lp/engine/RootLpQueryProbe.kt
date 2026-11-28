package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal enum class RootLpQueryPart { PROJECT, CONSTRUCT, ADOPT, LOGICAL_BASIS, NUMERICAL, CERTIFICATE }

internal class RootLpQueryProbe(val detailed: Boolean) {
    private val started = TimeSource.Monotonic.markNow()
    private val totals = LongArray(RootLpQueryPart.entries.size)
    private val exclusive = LongArray(SimplexProfilePhase.entries.size)
    private val calls = IntArray(exclusive.size)
    private val refactors = IntArray(LpRefactorReason.entries.size)
    private var nested = 0L
    private var pivotNs = -1L
    private var feasibleNs = -1L
    private var optimalNs = -1L
    private var feasiblePivots = -1
    private var optimalPivots = -1
    private var feasiblePath = "-"
    private var floatPivots = 0
    private var floatWork = 0L
    private var floatRefactors = 0
    private var floatStop = "-"
    private var floatStartNs = -1L
    private var floatEndNs = -1L
    var rows = 0
    var columns = 0
    var preparationWork = 0L

    fun add(part: RootLpQueryPart, nanos: Long) {
        totals[part.ordinal] += nanos
    }

    inline fun <T> record(phase: SimplexProfilePhase, action: () -> T): T {
        val previous = nested
        nested = 0L
        val mark = TimeSource.Monotonic.markNow()
        try {
            return action()
        } finally {
            val elapsed = mark.elapsedNow().inWholeNanoseconds
            exclusive[phase.ordinal] += (elapsed - nested).coerceAtLeast(0)
            calls[phase.ordinal]++
            nested = previous + elapsed
        }
    }

    fun pivot() {
        if (pivotNs < 0L) pivotNs = started.elapsedNow().inWholeNanoseconds
    }

    fun refactor(reason: LpRefactorReason) {
        refactors[reason.ordinal]++
    }

    fun startFloat() {
        floatStartNs = started.elapsedNow().inWholeNanoseconds
    }

    fun feasible(path: String, pivots: Int) {
        if (feasibleNs >= 0L) return
        feasibleNs = started.elapsedNow().inWholeNanoseconds
        feasiblePath = path
        feasiblePivots = pivots
    }

    fun optimal(pivots: Int) {
        if (optimalNs >= 0L) return
        optimalNs = started.elapsedNow().inWholeNanoseconds
        optimalPivots = pivots
    }

    fun floatResult(solver: LpSolver) {
        floatEndNs = started.elapsedNow().inWholeNanoseconds
        floatPivots = solver.lastPivots
        floatWork = solver.lastMetrics.workOps
        floatRefactors = solver.lastRefactorizations
        floatStop = solver.lastTermination?.name ?: "-"
    }

    fun report(result: CertifiedLpResult?) {
        val elapsed = started.elapsedNow().inWholeNanoseconds
        println("; phase11-query $rows $columns $elapsed $preparationWork $floatPivots $floatWork " +
            "$floatRefactors $floatStop ${result?.verdict?.name ?: "-"} ${result?.witness != null}")
        println("; phase11-part " + RootLpQueryPart.entries.joinToString(" ") { "${it.name}=${totals[it.ordinal]}" })
        if (!detailed) return
        println("; phase11-milestones $floatStartNs $pivotNs $feasibleNs $optimalNs $floatEndNs " +
            "$feasiblePath $feasiblePivots $optimalPivots")
        println("; phase11-refactors " + LpRefactorReason.entries.joinToString(" ") { "${it.name}=${refactors[it.ordinal]}" })
        for (phase in SimplexProfilePhase.entries) {
            val index = phase.ordinal
            if (calls[index] > 0) println("; phase11-simplex ${phase.name} ${calls[index]} ${exclusive[index]}")
        }
    }
}

internal inline fun <T> RootLpQueryProbe?.time(part: RootLpQueryPart, action: () -> T): T {
    if (this == null) return action()
    val mark = TimeSource.Monotonic.markNow()
    try {
        return action()
    } finally {
        add(part, mark.elapsedNow().inWholeNanoseconds)
    }
}
