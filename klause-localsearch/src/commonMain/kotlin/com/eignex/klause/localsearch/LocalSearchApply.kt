package com.eignex.klause.localsearch

import com.eignex.klause.ir.Lit
import com.eignex.klause.solution.Move
import com.eignex.klause.util.WorkMeter

internal fun LocalSearchState.addAllBreakMake() {
    for (id in 0 until problem.numFactors) adjustBoolBreakMake(id, +1)
}

// sign -1 retracts the factor's pre-move contribution, +1 re-adds it post-move.
@Suppress("NOTHING_TO_INLINE")
internal inline fun LocalSearchState.adjustBoolBreakMake(
    factorId: Int,
    sign: Int,
    setup: WorkMeter? = null,
) {
    if (!boolScoresInitialized) return
    val f = factors[factorId]
    problem.factors[factorId].withBooleanScope(distinct = true) { scope, literals ->
        if (setup != null) setup.charge(1L + scope.size)
        else if (chargeFactorRefreshes && scope.isNotEmpty()) inspectionWork?.charge(scope.size.toLong())
        for (entry in scope) {
            val w = if (literals) Lit.variable(entry) else entry
            val d = f.deltaIfBoolFlipped(this, factorId, w)
            if (d > 0) cachedBoolBreakCount[w] += sign
            else if (d < 0) cachedBoolMakeCount[w] += sign
        }
    }
}

internal inline fun LocalSearchState.commitMove(commit: () -> Unit) {
    check(!probe.active && !moveActive) { "local-search moves cannot be nested" }
    moveActive = true
    trackedMoveStarted = false
    try {
        commit()
    } finally {
        moveActive = false
    }
}

internal inline fun Move.forEachPart(visit: (Move) -> Unit) {
    if (this is Move.Compound) {
        for (part in parts) visit(part)
    } else {
        visit(this)
    }
}

internal fun LocalSearchState.slotOf(part: Move): Int = tabu.slotOf(MoveSink.keyOf(part))

internal fun LocalSearchState.currentOperand(part: Move): Long = when (part) {
    is Move.IntSet -> assignment.intValue(part.varId)
    is Move.RealSet -> assignment.realValue(part.varId).toRawBits()
    is Move.BoolFlip -> 0L
    is Move.Compound -> error("Compound parts must be primitive")
}

internal fun LocalSearchState.inverseOf(part: Move, operand: Long = currentOperand(part)): Move =
    if (part is Move.BoolFlip) part else MoveSink.decode(MoveSink.keyOf(part), operand)

// Each phase is a per-move-type method holding one loop, so C2 compiles them apart instead of recompiling the
// whole move on-stack for each loop it enters.
internal inline fun LocalSearchState.applyMove(
    slot: Int,
    retract: () -> Unit,
    commit: () -> Unit,
    refresh: () -> Unit,
    settle: () -> Unit,
) {
    retract()
    assignmentRevision++
    commit()
    refresh()
    settle()
    trackMove(slot)
}

internal fun LocalSearchState.trackMove(slot: Int) {
    if (!repairInitializing && !probe.active) {
        if (!trackedMoveStarted) {
            tabu.step++
            trackedMoveStarted = true
        }
        tabu.lastTouched[slot] = tabu.step
        if (tabu.touchCount[slot] < Int.MAX_VALUE) tabu.touchCount[slot]++
    }
}

// Brute-force factors retract pre-move break/make contributions (-1) or restore them (+1) if refresh is interrupted;
// incremental factors fold the whole delta into their own update once the move settles.
private inline fun LocalSearchState.adjustBruteForceBreakMake(
    touchedFactors: IntArray,
    sign: Int,
    maintainsIncrementally: (Invariant) -> Boolean,
) {
    if (!boolScoresInitialized) return
    for (factorId in touchedFactors) {
        if (!maintainsIncrementally(factors[factorId])) adjustBoolBreakMake(factorId, sign)
    }
}

// Each factor updates its own payload and then supplies its exact degree.
// Stopping mid-refresh leaves the coordinate updated ahead of untouched factors, so interruption rolls back the
// coordinate, the updated prefix, and any retracted brute-force break/make counts before probe restore runs.
private inline fun LocalSearchState.refreshFactors(
    touchedFactors: IntArray,
    applyToFactor: (factorId: Int) -> Int,
    rollback: (applied: Int) -> Unit,
) {
    val work = if (chargeFactorRefreshes) inspectionWork else null
    if (probe.active && touchedFactors.isNotEmpty()) probe.recordEvalWork(touchedFactors.size)
    if (work == null && !probe.checksWork) {
        for (factorId in touchedFactors) {
            probe.recordCumulativeBeforeRefresh(factorId)
            updateViolation(factorId, applyToFactor(factorId))
        }
        if (!probe.active && !repairInitializing && moveActive && touchedFactors.isNotEmpty()) {
            evalCheckpoint?.charge(touchedFactors.size.toLong())
        }
        return
    }
    var applied = 0
    try {
        while (applied < touchedFactors.size) {
            probe.checkWork()
            val factorId = touchedFactors[applied]
            probe.recordCumulativeBeforeRefresh(factorId)
            updateViolation(factorId, applyToFactor(factorId))
            applied++
        }
    } catch (interrupted: LocalSearchScoringInterrupted) {
        rollback(applied)
        throw interrupted
    }
    if (!probe.active && touchedFactors.isNotEmpty()) {
        if (work != null) work.charge(touchedFactors.size.toLong())
        else if (!repairInitializing && moveActive) evalCheckpoint?.charge(touchedFactors.size.toLong())
    }
}

private inline fun LocalSearchState.rollbackRefreshed(
    touchedFactors: IntArray,
    applied: Int,
    applyToFactor: (factorId: Int) -> Int,
) {
    for (i in applied - 1 downTo 0) {
        val factorId = touchedFactors[i]
        updateViolation(factorId, applyToFactor(factorId))
    }
}

// Incremental factors apply their O(1) / O(arity) update; brute-force factors add post-move contributions.
private inline fun LocalSearchState.settleBreakMake(
    touchedFactors: IntArray,
    maintainsIncrementally: (Invariant) -> Boolean,
    updateIncremental: (factorId: Int) -> Unit,
) {
    if (!boolScoresInitialized) return
    for (factorId in touchedFactors) {
        if (maintainsIncrementally(factors[factorId])) {
            updateIncremental(factorId)
        } else {
            adjustBoolBreakMake(factorId, +1)
        }
    }
}

internal fun LocalSearchState.applyBoolFlip(boolVar: Int) {
    definitionValues?.boolChanged(boolVar)
    val touched = projection.boolOccurrences[boolVar]
    applyMove(
        slot = boolVar,
        retract = { retractForBoolFlip(touched) },
        commit = {
            weightedScoring?.let { if (!probe.active) it.beforeFlip(boolVar) }
            assignment.flipBool(boolVar)
        },
        refresh = { refreshForBoolFlip(touched, boolVar) },
        settle = { settleForBoolFlip(touched, boolVar) },
    )
}

private fun LocalSearchState.retractForBoolFlip(touched: IntArray) =
    adjustBruteForceBreakMake(touched, -1) { it.maintainsBreakMakeIncrementally }

private fun LocalSearchState.refreshForBoolFlip(touched: IntArray, boolVar: Int) = refreshFactors(
    touched,
    applyToFactor = { refreshBoolFactor(it, boolVar) },
    rollback = { rollbackBoolFlip(touched, boolVar, it) },
)

private fun LocalSearchState.refreshBoolFactor(factorId: Int, boolVar: Int): Int {
    val factor = factors[factorId]
    factor.applyBoolFlip(this, factorId, boolVar)
    return factor.violationDegree(this, factorId)
}

private fun LocalSearchState.rollbackBoolFlip(touched: IntArray, boolVar: Int, applied: Int) {
    assignment.flipBool(boolVar)
    rollbackRefreshed(touched, applied) { refreshBoolFactor(it, boolVar) }
    adjustBruteForceBreakMake(touched, +1) { it.maintainsBreakMakeIncrementally }
}

private fun LocalSearchState.settleForBoolFlip(touched: IntArray, boolVar: Int) = settleBreakMake(
    touched,
    { it.maintainsBreakMakeIncrementally },
    { factors[it].updateBoolBreakMakeForFlip(this, it, boolVar) },
)

internal fun LocalSearchState.applyIntSet(intVar: Int, newValue: Long): Unit =
    applyIntSet(intVar, newValue) { touched, old -> refreshForIntSet(touched, intVar, old, newValue) }

internal inline fun LocalSearchState.applyIntSet(
    intVar: Int,
    newValue: Long,
    refresh: (touched: IntArray, old: Long) -> Unit,
) {
    val old = assignment.intValue(intVar)
    if (old == newValue) return
    definitionValues?.intChanged(intVar)
    val touched = projection.intOccurrences[intVar]
    applyMove(
        slot = problem.numBoolVars + intVar,
        retract = { retractForIntSet(touched) },
        commit = { assignment.setInt(intVar, newValue) },
        refresh = { refresh(touched, old) },
        settle = { settleForIntSet(touched, intVar, old) },
    )
}

internal fun LocalSearchState.retractForIntSet(touched: IntArray) =
    adjustBruteForceBreakMake(touched, -1) { it.maintainsIntBreakMakeIncrementallyForIntSet }

private fun LocalSearchState.refreshForIntSet(touched: IntArray, intVar: Int, old: Long, newValue: Long) =
    refreshFactors(
        touched,
        applyToFactor = { refreshIntFactor(it, intVar, old) },
        rollback = { rollbackIntSet(touched, intVar, old, newValue, it) },
    )

internal fun LocalSearchState.refreshIntFactor(factorId: Int, intVar: Int, old: Long): Int {
    val factor = factors[factorId]
    factor.applyIntSet(this, factorId, intVar, old)
    return factor.violationDegree(this, factorId)
}

private fun LocalSearchState.rollbackIntSet(
    touched: IntArray,
    intVar: Int,
    old: Long,
    newValue: Long,
    applied: Int,
) {
    assignment.setInt(intVar, old)
    rollbackRefreshed(touched, applied) { refreshIntFactor(it, intVar, newValue) }
    adjustBruteForceBreakMake(touched, +1) { it.maintainsIntBreakMakeIncrementallyForIntSet }
}

internal fun LocalSearchState.settleForIntSet(touched: IntArray, intVar: Int, old: Long) = settleBreakMake(
    touched,
    { it.maintainsIntBreakMakeIncrementallyForIntSet },
    { factors[it].updateIntBreakMakeForIntSet(this, it, intVar, old) },
)

internal fun LocalSearchState.applyRealSet(realVar: Int, newValue: Double) {
    val old = assignment.realValue(realVar)
    if (old.toRawBits() == newValue.toRawBits()) return
    val touched = projection.realOccurrences[realVar]
    applyMove(
        slot = problem.numBoolVars + problem.numIntVars + realVar,
        retract = { adjustBruteForceBreakMake(touched, -1) { false } },
        commit = { assignment.setReal(realVar, newValue) },
        refresh = { refreshForRealSet(touched, realVar, old, newValue) },
        settle = { settleBreakMake(touched, { false }, {}) },
    )
    if (!probe.active && ++realMovesSinceRefresh >= tuning.realRefreshInterval) refreshRealRows()
}

private fun LocalSearchState.refreshForRealSet(touched: IntArray, realVar: Int, old: Double, newValue: Double) =
    refreshFactors(
        touched,
        applyToFactor = { refreshRealFactor(it, realVar, old) },
        rollback = { rollbackRealSet(touched, realVar, old, newValue, it) },
    )

private fun LocalSearchState.refreshRealFactor(factorId: Int, realVar: Int, old: Double): Int {
    val factor = factors[factorId]
    factor.applyRealSet(this, factorId, realVar, old)
    return factor.violationDegree(this, factorId)
}

private fun LocalSearchState.rollbackRealSet(
    touched: IntArray,
    realVar: Int,
    old: Double,
    newValue: Double,
    applied: Int,
) {
    assignment.setReal(realVar, old)
    rollbackRefreshed(touched, applied) { refreshRealFactor(it, realVar, newValue) }
    adjustBruteForceBreakMake(touched, +1) { false }
}

internal fun LocalSearchState.updateViolation(
    factorId: Int,
    newDegree: Int = factors[factorId].violationDegree(this, factorId),
) {
    val oldDegree = factorDegree[factorId]
    val delta = newDegree - oldDegree
    if (delta == 0) return
    probe.recordDegreeChange(factorId, oldDegree)
    factorDegree[factorId] = newDegree
    cost += delta
    if (newDegree > 0) violated.add(factorId) else violated.remove(factorId)
}
