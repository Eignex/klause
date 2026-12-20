package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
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
    val state = PropagationState.root(projection, assumptions)
    if (meter == null) {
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
    var conflict = state.runToFixpoint(
        allFactors = true,
        cancellation = cancellation,
        skipExpensiveBake = skipExpensiveBake,
    )
    if (conflict == null && !state.runCancelled) {
        val installed = state.installBakedRootBools()
        if (installed < 0) {
            conflict = state.conflictLevels ?: emptyIntArray()
        } else if (installed > 0) {
            conflict = state.runToFixpoint(
                allFactors = false,
                cancellation = cancellation,
                skipExpensiveBake = skipExpensiveBake,
            )
        }
    }
    if (conflict != null) {
        return RootPropagationCapture.Conflict(
            PropagationResult.Unsat(
                state.extractConflictBools(conflict),
                state.extractConflictInts(conflict),
                conflict,
                state.extractConflictFactors(),
            ),
        )
    }

    return state.captureRootDeductions(exportFilter)
}

private sealed interface RootPropagationCapture {
    class Conflict(val result: PropagationResult.Unsat) : RootPropagationCapture

    // Keep only the data that export reads so the fixpoint state can be collected before the arrays are allocated.
    class Deductions(
        private val assigned: Bits,
        private val values: Bits,
        private val integers: PropagationResult.Implied,
    ) : RootPropagationCapture {
        fun export(assumptions: Assumptions): PropagationResult.Implied {
            var count = 0
            if (assumptions.numBools == 0) {
                count = assigned.cardinality()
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
                intMinKeys = integers.intMinKeys,
                intMinValues = integers.intMinValues,
                intMaxKeys = integers.intMaxKeys,
                intMaxValues = integers.intMaxValues,
                intHoleVarIds = integers.intHoleVarIds,
                intHoleValues = integers.intHoleValues,
                intSetKeys = integers.intSetKeys,
                intSetOffsets = integers.intSetOffsets,
                intSetValues = integers.intSetValues,
            )
        }

        private inline fun forEachBool(assumptions: Assumptions, action: (Int, Boolean) -> Unit) {
            val seedKeys = assumptions.boolKeys
            val seedValues = assumptions.boolValues
            var seed = 0
            assigned.forEachSet { variable ->
                while (seed < seedKeys.size && seedKeys[seed] < variable) seed++
                val value = values.get(variable)
                if (seed >= seedKeys.size || seedKeys[seed] != variable || seedValues[seed] != value) {
                    action(variable, value)
                }
            }
        }
    }
}

internal fun PropagationState.rootDeductions(assumptions: Assumptions): PropagationResult.Implied =
    captureRootDeductions(assumptions).export(assumptions)

private fun PropagationState.captureRootDeductions(assumptions: Assumptions): RootPropagationCapture.Deductions =
    RootPropagationCapture.Deductions(boolAssigned, boolValueBits, rootIntDeductions(assumptions))

private fun PropagationState.rootIntDeductions(assumptions: Assumptions): PropagationResult.Implied {
    if (problem.numIntVars == 0) return PropagationResult.Implied.EMPTY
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
    for (variable in 0 until problem.numIntVars) {
        val domain = intDomains[variable]
        if (domain.min == domain.max) {
            if (assumptions.intValueOrNull(variable) == domain.min) continue
            intKeys.add(variable)
            intValues.add(domain.min)
            continue
        }
        val values = domain.spanOrNull()
        if (values != null && values.size <= domain.holeCount) {
            val seed = assumptions.deductions
            val previous = seed.intSetKeys.binarySearchInt(variable)
            if (previous < 0 || values.size < seed.intSetOffsets[previous + 1] - seed.intSetOffsets[previous]) {
                intSetKeys.add(variable)
                values.forEach { intSetValues.add(it) }
                intSetOffsets.add(intSetValues.size)
            }
            continue
        }
        val original = rootDomains[variable]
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
        domain.forEachHole { value ->
            if (value in original) {
                var alreadyAssumed = false
                for (i in 0 until assumptions.deductions.intHoleVarIds.size) {
                    if (assumptions.deductions.intHoleVarIds[i] == variable &&
                        assumptions.deductions.intHoleValues[i] == value
                    ) {
                        alreadyAssumed = true
                        break
                    }
                }
                if (!alreadyAssumed) {
                    intHoleIds.add(variable)
                    intHoleValues.add(value)
                }
            }
        }
    }
    return PropagationResult.Implied(
        boolKeys = emptyIntArray(),
        boolValues = emptyBooleanArray(),
        intKeys = intKeys.toIntArray(),
        intValues = intValues.toLongArray(),
        intMinKeys = intMinKeys.toIntArray(),
        intMinValues = intMinValues.toLongArray(),
        intMaxKeys = intMaxKeys.toIntArray(),
        intMaxValues = intMaxValues.toLongArray(),
        intHoleVarIds = intHoleIds.toIntArray(),
        intHoleValues = intHoleValues.toLongArray(),
        intSetKeys = intSetKeys.toIntArray(),
        intSetOffsets = if (intSetKeys.isEmpty()) emptyIntArray() else intSetOffsets.toIntArray(),
        intSetValues = intSetValues.toLongArray(),
    )
}

// Propagates the model under presolve or parent-root deductions, keeping both seeded and implied facts.
internal fun rootBake(
    problem: Problem,
    seedDeductions: PropagationResult,
    cancellation: ExecutionControl,
): PropagationResult {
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
        null -> seedDeductions

        is RootPropagationCapture.Conflict ->
            if (capture.result.conflictLevels.isEmpty()) capture.result else PropagationResult.Unsat()

        is RootPropagationCapture.Deductions ->
            if (seedDeductions is PropagationResult.Unsat) seedDeductions else capture.export(Assumptions.None)
    }
}
