package com.eignex.klause.meta.coreguided

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.DeducedRestrictions
import com.eignex.util.collections.IntHashSet

internal inline fun coreQueryPins(caller: Assumptions, softCount: Int, softAt: (Int) -> Int): Assumptions {
    if (softCount == 0) return caller
    val keys = IntArray(softCount + caller.numBools)
    val values = BooleanArray(keys.size)
    var sorted = true
    for (index in 0 until softCount) {
        // Unsigned literal order sorts by variable while keeping the polarity for the merge.
        val key = softAt(index) xor Int.MIN_VALUE
        if (index > 0 && key < keys[index - 1]) sorted = false
        keys[index] = key
    }
    if (!sorted) keys.sort(0, softCount)

    var softIndex = softCount - 1
    var callerIndex = caller.numBools - 1
    var write = keys.lastIndex
    while (softIndex >= 0 && callerIndex >= 0) {
        val literal = keys[softIndex] xor Int.MIN_VALUE
        val variable = Lit.variable(literal)
        val callerVariable = caller.boolKeys[callerIndex]
        if (variable >= callerVariable) {
            keys[write] = variable
            values[write] = !Lit.isPositive(literal)
            softIndex--
            if (variable == callerVariable) callerIndex--
        } else {
            keys[write] = callerVariable
            values[write] = caller.boolValues[callerIndex--]
        }
        write--
    }
    while (softIndex >= 0) {
        val literal = keys[softIndex--] xor Int.MIN_VALUE
        keys[write] = Lit.variable(literal)
        values[write--] = !Lit.isPositive(literal)
    }
    while (callerIndex >= 0) {
        keys[write] = caller.boolKeys[callerIndex]
        values[write--] = caller.boolValues[callerIndex--]
    }
    val start = write + 1
    return Assumptions(
        if (start == 0) keys else keys.copyOfRange(start, keys.size),
        if (start == 0) values else values.copyOfRange(start, values.size),
        caller.intKeys, caller.intValues, coreQueryDeductions(caller),
    )
}

internal fun coreQueryDeductions(caller: Assumptions): DeducedRestrictions {
    val deductions = caller.deductions
    if (caller.numInts == 0 || deductions.isEmpty) return deductions
    val pinned = IntHashSet()
    for (variable in caller.intKeys) pinned.add(variable)
    return deductions.mergedWith(DeducedRestrictions.None, pinned)
}
