package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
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
): PropagationResult? {
    val projection = PropagationProblem(problem)
    val meter = cancellation.accounting as? RootWorkMeter
    if (meter != null && projection.isNativeSatEligible && !meter.admitsNativeConstruction(problem, cancellation)) {
        return null
    }
    val state = PropagationState.root(projection, assumptions)
    if (meter == null) {
        return collectRootPropagation(assumptions, state, cancellation, skipExpensiveBake)
    }
    val accounting = RootWorkAccounting(cancellation, state)
    try {
        return collectRootPropagation(assumptions, state, accounting, skipExpensiveBake)
    } finally {
        accounting.flush()
    }
}

private fun collectRootPropagation(
    assumptions: Assumptions,
    state: PropagationState,
    cancellation: ExecutionControl,
    skipExpensiveBake: Boolean,
): PropagationResult {
    if (!state.seeded) {
        val levels = state.conflictLevels ?: emptyIntArray()
        return PropagationResult.Unsat(
            state.extractConflictBools(levels),
            state.extractConflictInts(levels),
            levels,
        )
    }
    val conflict = state.runToFixpoint(
        allFactors = true,
        cancellation = cancellation,
        skipExpensiveBake = skipExpensiveBake,
    )
    if (conflict != null) {
        return PropagationResult.Unsat(
            state.extractConflictBools(conflict),
            state.extractConflictInts(conflict),
            conflict,
            state.extractConflictFactors(),
        )
    }

    return state.rootDeductions(assumptions)
}

internal fun PropagationState.rootDeductions(assumptions: Assumptions): PropagationResult.Implied {
    val state = this
    var boolCount = 0
    if (assumptions.numBools == 0) {
        boolCount = boolAssigned.cardinality()
    } else {
        forEachRootBoolDeduction(assumptions) { _, _ -> boolCount++ }
    }
    val boolKeys = if (boolCount == 0) emptyIntArray() else IntArray(boolCount)
    val boolValues = if (boolCount == 0) emptyBooleanArray() else BooleanArray(boolCount)
    if (boolCount != 0) {
        var index = 0
        forEachRootBoolDeduction(assumptions) { variable, value ->
            boolKeys[index] = variable
            boolValues[index++] = value
        }
    }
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
        val domain = state.intDomains[variable]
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
        val original = state.rootDomains[variable]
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
        boolKeys = boolKeys,
        boolValues = boolValues,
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

private inline fun PropagationState.forEachRootBoolDeduction(
    assumptions: Assumptions,
    action: (Int, Boolean) -> Unit,
) {
    val seedKeys = assumptions.boolKeys
    val seedValues = assumptions.boolValues
    var seed = 0
    boolAssigned.forEachSet { variable ->
        while (seed < seedKeys.size && seedKeys[seed] < variable) seed++
        val value = boolValueAt(variable)
        if (seed >= seedKeys.size || seedKeys[seed] != variable || seedValues[seed] != value) {
            action(variable, value)
        }
    }
}

// Merges deductions supplied by presolve.
internal fun rootBake(
    problem: Problem,
    seedDeductions: PropagationResult,
    cancellation: ExecutionControl,
): PropagationResult {
    val base = runRootPropagation(
        problem,
        Assumptions.None,
        cancellation,
        skipExpensiveBake = true,
    ) ?: return seedDeductions
    return when {
        base is PropagationResult.Unsat -> base
        seedDeductions is PropagationResult.Unsat -> seedDeductions
        seedDeductions === PropagationResult.Implied.EMPTY -> base
        else -> (base as PropagationResult.Implied).merge(seedDeductions as PropagationResult.Implied)
    }
}
