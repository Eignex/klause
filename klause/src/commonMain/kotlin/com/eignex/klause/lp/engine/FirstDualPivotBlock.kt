package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal class FirstDualPivotBlock {
    private val nanos = LongArray(SimplexProfilePhase.entries.size)
    private val calls = IntArray(SimplexProfilePhase.entries.size)
    private var start: TimeSource.Monotonic.ValueTimeMark? = null
    private var started = false
    private var previousNanos = 0L
    private var currentPhase = -1
    private var unprofiledNanos = 0L
    private var startingWork = 0L
    private var startingPivots = 0
    private var workBeforeReset = 0L
    private var pivotsBeforeReset = 0
    private var resets = 0
    private var openingChecks = 0
    private var emptyDualChecks = 0
    private var openingColumnWork = 0L
    private var emptyDualColumnWork = 0L

    val active: Boolean get() = start != null

    fun start(work: Long, pivots: Int) {
        if (started) return
        started = true
        startingWork = work
        startingPivots = pivots
        start = TimeSource.Monotonic.markNow()
    }

    fun enter(phase: SimplexProfilePhase): Int {
        tick()
        val previous = currentPhase
        currentPhase = phase.ordinal
        calls[currentPhase]++
        return previous
    }

    fun leave(previous: Int) {
        tick()
        currentPhase = previous
    }

    fun openingCheck(dual: DoubleArray, exact: Boolean, columnWork: Long) {
        openingChecks++
        openingColumnWork += columnWork
        if (exact && dual.all { it == 0.0 }) {
            emptyDualChecks++
            emptyDualColumnWork += columnWork
        }
    }

    fun resetAccounting(work: Long, pivots: Int) {
        if (!active) return
        workBeforeReset += work - startingWork
        pivotsBeforeReset += pivots - startingPivots
        startingWork = 0L
        startingPivots = 0
        resets++
    }

    fun finish(rows: Int, columns: Int, reason: LpRefactorReason?, work: Long, pivots: Int) {
        if (!active) return
        tick()
        start = null
        println(buildString {
            append("LP_FIRST_PIVOTS rows=$rows columns=$columns reason=${reason?.name ?: "SOLVE_FINISHED"}")
            append(" pivots=${pivotsBeforeReset + pivots - startingPivots}")
            append(" work=${workBeforeReset + work - startingWork} resets=$resets")
            append(" totalNs=$previousNanos unprofiledNs=$unprofiledNanos")
            append(" openingChecks=$openingChecks emptyDualChecks=$emptyDualChecks")
            append(" openingColumnWork=$openingColumnWork emptyDualColumnWork=$emptyDualColumnWork")
            for (phase in SimplexProfilePhase.entries) {
                val index = phase.ordinal
                append(" ${phase.name}Ns=${nanos[index]} ${phase.name}Calls=${calls[index]}")
            }
        })
    }

    private fun tick() {
        val elapsed = start?.elapsedNow()?.inWholeNanoseconds ?: return
        val delta = elapsed - previousNanos
        previousNanos = elapsed
        if (currentPhase < 0) unprofiledNanos += delta else nanos[currentPhase] += delta
    }
}
