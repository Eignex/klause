package com.eignex.klause.propagation

import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.intdomain.runBounds
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal fun runRootPropagation(
    problem: Problem,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    skipExpensiveBake: Boolean,
): PropagationResult? =
    when (
        val capture = captureRootPropagation(
            problem = problem,
            assumptions = assumptions,
            exportFilter = assumptions,
            cancellation = cancellation,
            skipExpensiveBake = skipExpensiveBake,
        )
    ) {
        null -> null
        is RootPropagationCapture.Conflict -> capture.result
        is RootPropagationCapture.Deductions -> capture.export(assumptions)
    }

private fun captureRootPropagation(
    problem: Problem,
    assumptions: Assumptions,
    exportFilter: Assumptions,
    cancellation: ExecutionControl,
    skipExpensiveBake: Boolean,
): RootPropagationCapture? {
    val projection = PropagationProblem(problem)
    val meter = cancellation.accounting as? RootWorkMeter
    if (meter != null && projection.isNativeSatEligible && !meter.admitsNativeConstruction(problem, cancellation)) {
        return null
    }
    if (cancellation()) return null
    val state = PropagationState.root(projection, assumptions)
    if (cancellation.accounting == null) {
        return collectRootPropagation(exportFilter, state, cancellation, skipExpensiveBake)
    }
    val accounting = RootWorkAccounting(cancellation, state)
    try {
        return collectRootPropagation(exportFilter, state, accounting, skipExpensiveBake)
    } finally {
        accounting.flush()
    }
}

private fun collectRootPropagation(
    exportFilter: Assumptions,
    state: PropagationState,
    cancellation: ExecutionControl,
    skipExpensiveBake: Boolean,
): RootPropagationCapture {
    if (!state.seeded) {
        if (state.conflictLevels == null && state.bakedRootUnsat != null) {
            return RootPropagationCapture.Conflict(state.bakedRootUnsat)
        }
        val levels = state.conflictLevels ?: emptyIntArray()
        return RootPropagationCapture.Conflict(
            PropagationResult.Unsat(state.extractConflictBools(levels), state.extractConflictInts(levels), levels),
        )
    }
    val conflict = state.runRootFixpoint(cancellation, skipExpensiveBake)
    if (conflict != null) return RootPropagationCapture.Conflict(state.unsatFrom(conflict))

    return state.captureRootDeductions(exportFilter, cancellation)
}

// Runs every factor, then again from the baked Boolean pins that propagation alone did not derive. Returns the
// conflicting levels, or null without a conflict.
internal fun PropagationState.runRootFixpoint(
    cancellation: ExecutionControl,
    skipExpensiveBake: Boolean = false,
): IntArray? {
    val conflict = runToFixpoint(true, cancellation = cancellation, skipExpensiveBake = skipExpensiveBake)
    if (conflict != null || runCancelled) return conflict
    val installed = installBakedRootBools()
    return when {
        installed < 0 -> conflictLevels ?: emptyIntArray()
        installed == 0 -> null
        else -> runToFixpoint(false, cancellation = cancellation, skipExpensiveBake = skipExpensiveBake)
    }
}

private sealed interface RootPropagationCapture {
    class Conflict(val result: PropagationResult.Unsat) : RootPropagationCapture

    // Keep only the data that export reads so the fixpoint state can be collected before the arrays are allocated.
    class Deductions(
        private val pins: BooleanAssignments.RootPins,
        private val integers: PropagationResult.Implied,
        val cancelled: Boolean,
    ) : RootPropagationCapture {
        fun export(assumptions: Assumptions): PropagationResult.Implied {
            var count = 0
            if (assumptions.numBools == 0) {
                count = pins.count()
            } else {
                forEachBool(assumptions) { _, _ -> count++ }
            }
            if (count == 0) return integers
            val keys = IntArray(count)
            val pins = BooleanArray(count)
            var index = 0
            forEachBool(assumptions) { variable, value ->
                keys[index] = variable
                pins[index++] = value
            }
            return PropagationResult.Implied(
                boolKeys = keys,
                boolValues = pins,
                intKeys = integers.intKeys,
                intValues = integers.intValues,
                deductions = integers.deductions,
            )
        }

        private inline fun forEachBool(assumptions: Assumptions, action: (Int, Boolean) -> Unit) {
            val seedKeys = assumptions.boolKeys
            val seedValues = assumptions.boolValues
            var seed = 0
            pins.forEach { variable, value ->
                while (seed < seedKeys.size && seedKeys[seed] < variable) seed++
                if (seed >= seedKeys.size || seedKeys[seed] != variable || seedValues[seed] != value) {
                    action(variable, value)
                }
            }
        }
    }
}

internal fun PropagationState.rootDeductions(
    assumptions: Assumptions,
    cancellation: ExecutionControl = ExecutionControl.Never,
): PropagationResult.Implied =
    captureRootDeductions(assumptions, cancellation).export(assumptions)

private fun PropagationState.captureRootDeductions(
    assumptions: Assumptions,
    cancellation: ExecutionControl,
): RootPropagationCapture.Deductions {
    val export = rootIntDeductions(assumptions, cancellation)
    return RootPropagationCapture.Deductions(assignments.rootPins(), export.implied, runCancelled || export.cancelled)
}

private class IntDeductionExport(val implied: PropagationResult.Implied, val cancelled: Boolean)

private fun PropagationState.rootIntDeductions(
    assumptions: Assumptions,
    cancellation: ExecutionControl,
): IntDeductionExport {
    if (problem.numIntVars == 0) return IntDeductionExport(PropagationResult.Implied.EMPTY, cancelled = false)
    val intKeys = IntArrayList(initialCapacity = 8)
    val intValues = LongArrayList(initialCapacity = 8)
    val intMinKeys = IntArrayList(initialCapacity = 8)
    val intMinValues = LongArrayList(initialCapacity = 8)
    val intMaxKeys = IntArrayList(initialCapacity = 8)
    val intMaxValues = LongArrayList(initialCapacity = 8)
    val intHoleIds = IntArrayList(initialCapacity = 8)
    val intHoleValues = LongArrayList(initialCapacity = 8)
    val intSetKeys = IntArrayList(initialCapacity = 4)
    val intSetOffsets = IntArrayList(initialCapacity = 4).also { it.add(0) }
    val intSetValues = LongArrayList(initialCapacity = 8)
    var cancelled = false
    for (variable in 0 until problem.numIntVars) {
        val domain = intDomains[variable]
        if (domain.min == domain.max) {
            if (assumptions.intValueOrNull(variable) == domain.min) continue
            intKeys.add(variable)
            intValues.add(domain.min)
            continue
        }
        val original = rootDomains[variable]
        if (domain === original) continue
        val values = domain.spanOrNull()
        if (values != null && values.size <= domain.holeCount) {
            val seed = assumptions.deductions
            val previous = seed.intSetKeys.binarySearchInt(variable)
            if (previous < 0 || values.size < seed.intSetOffsets[previous + 1] - seed.intSetOffsets[previous]) {
                if (!appendIntSetValues(values, cancellation, intSetValues)) {
                    cancelled = true
                    break
                }
                intSetKeys.add(variable)
                intSetOffsets.add(intSetValues.size)
            }
            continue
        }
        val seedMin = maxOf(original.min, assumptions.deductions.intMinOrNull(variable) ?: Long.MIN_VALUE)
        val seedMax = minOf(original.max, assumptions.deductions.intMaxOrNull(variable) ?: Long.MAX_VALUE)
        if (domain.min > seedMin) {
            intMinKeys.add(variable)
            intMinValues.add(domain.min)
        }
        if (domain.max < seedMax) {
            intMaxKeys.add(variable)
            intMaxValues.add(domain.max)
        }
        if (domain.holeCount > 0L && !collectNewHoles(variable, assumptions, cancellation, intHoleIds, intHoleValues)) {
            cancelled = true
            break
        }
    }
    return IntDeductionExport(
        PropagationResult.Implied(
            boolKeys = emptyIntArray(),
            boolValues = emptyBooleanArray(),
            intKeys = intKeys.toIntArray(),
            intValues = intValues.toLongArray(),
            deductions = DeducedRestrictions(
                intMinKeys = intMinKeys.toIntArray(),
                intMinValues = intMinValues.toLongArray(),
                intMaxKeys = intMaxKeys.toIntArray(),
                intMaxValues = intMaxValues.toLongArray(),
                intHoleVarIds = intHoleIds.toIntArray(),
                intHoleValues = intHoleValues.toLongArray(),
                intSetKeys = intSetKeys.toIntArray(),
                intSetOffsets = if (intSetKeys.isEmpty()) emptyIntArray() else intSetOffsets.toIntArray(),
                intSetValues = intSetValues.toLongArray(),
            ),
        ),
        cancelled = cancelled,
    )
}

private fun appendIntSetValues(
    values: IntSpan,
    cancellation: ExecutionControl,
    out: LongArrayList,
): Boolean {
    val start = out.size
    values.forEachValue { value ->
        if (cancellation()) {
            out.truncateTo(start)
            return false
        }
        out.add(value)
    }
    return true
}

// Intersect `domain`'s interior gaps with `original`'s present runs so pre-existing gaps in `original` are skipped.
private fun PropagationState.collectNewHoles(
    variable: Int,
    assumptions: Assumptions,
    cancellation: ExecutionControl,
    intHoleIds: IntArrayList,
    intHoleValues: LongArrayList,
): Boolean {
    val origRuns = rootDomains[variable].runBounds()
    val domRuns = intDomains[variable].runBounds()
    var oi = 0
    var di = 0
    while (oi < origRuns.size && di + 2 < domRuns.size) {
        if (cancellation()) return false
        val gapLo = domRuns[di + 1] + 1L
        val gapHi = domRuns[di + 2] - 1L
        val oLo = origRuns[oi]
        val oHi = origRuns[oi + 1]
        when {
            oHi < gapLo -> oi += 2
            gapHi < oLo -> di += 2
            else -> {
                val lo = maxOf(oLo, gapLo)
                val hi = minOf(oHi, gapHi)
                var value = lo
                while (true) {
                    if (cancellation()) return false
                    if (!isAssumedHole(assumptions, variable, value)) {
                        intHoleIds.add(variable)
                        intHoleValues.add(value)
                    }
                    if (value == hi) break
                    value++
                }
                if (oHi <= gapHi) oi += 2 else di += 2
            }
        }
    }
    return true
}

private fun isAssumedHole(assumptions: Assumptions, variable: Int, value: Long): Boolean {
    val ids = assumptions.deductions.intHoleVarIds
    val values = assumptions.deductions.intHoleValues
    for (i in ids.indices) {
        if (ids[i] == variable && values[i] == value) return true
    }
    return false
}

internal class RootBakeOutcome(val result: PropagationResult, val complete: Boolean)

// Propagates the model under presolve or parent-root deductions, keeping both seeded and implied facts.
internal fun rootBake(
    problem: Problem,
    seedDeductions: PropagationResult,
    cancellation: ExecutionControl,
): PropagationResult = rootBakeOutcome(problem, seedDeductions, cancellation).result

internal fun rootBakeOutcome(
    problem: Problem,
    seedDeductions: PropagationResult,
    cancellation: ExecutionControl,
): RootBakeOutcome {
    val seed = seedDeductions as? PropagationResult.Implied
    val assumptions = if (seed == null || seed === PropagationResult.Implied.EMPTY) {
        Assumptions.None
    } else {
        seed.toAssumptions()
    }
    return when (
        val capture = captureRootPropagation(
            problem = problem,
            assumptions = assumptions,
            exportFilter = Assumptions.None,
            cancellation = cancellation,
            skipExpensiveBake = true,
        )
    ) {
        null -> RootBakeOutcome(seedDeductions, complete = false)

        is RootPropagationCapture.Conflict -> RootBakeOutcome(
            if (capture.result.conflictLevels.isEmpty()) capture.result else PropagationResult.Unsat(),
            complete = true,
        )

        is RootPropagationCapture.Deductions -> RootBakeOutcome(
            if (seedDeductions is PropagationResult.Unsat) seedDeductions else capture.export(Assumptions.None),
            complete = !capture.cancelled,
        )
    }
}
