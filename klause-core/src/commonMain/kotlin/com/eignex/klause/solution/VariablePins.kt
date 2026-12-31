package com.eignex.klause.solution

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.binarySearchInt

/**
 * Exact values of some variables, with the [deductions] that narrow other integer variables alongside them.
 *
 * Storage is parallel arrays sorted by key. The [bools] / [ints] map views allocate on every access; hot
 * paths use [forEachBool], [forEachInt], [boolValueOrNull] and [intValueOrNull].
 */
abstract class VariablePins @InternalKlauseApi constructor(
    /** Bool var ids, ascending. Public for primitive iteration in [forEachBool]. */
    val boolKeys: IntArray,
    /** Values aligned with [boolKeys]. */
    val boolValues: BooleanArray,
    /** Int var ids fixed to an exact value, ascending. */
    val intKeys: IntArray,
    /** Values aligned with [intKeys]. */
    val intValues: LongArray,
    /** Bound tightenings, interior holes and survivor sets of the int vars left open; disjoint from [intKeys]. */
    val deductions: DeducedRestrictions,
) {
    /** True iff no bool or int variable has an exact value; [deductions] may still narrow some. */
    val isEmpty: Boolean get() = boolKeys.isEmpty() && intKeys.isEmpty()

    /** Number of fixed Boolean variables. */
    val numBools: Int get() = boolKeys.size

    /** Number of integer variables fixed to an exact value. */
    val numInts: Int get() = intKeys.size

    /** Value of bool [id], or `null` if it is not fixed here. */
    fun boolValueOrNull(id: Int): Boolean? {
        val idx = boolKeys.binarySearchInt(id)
        return if (idx >= 0) boolValues[idx] else null
    }

    /** Value of int [id], or `null` if it is not fixed here. */
    fun intValueOrNull(id: Int): Long? {
        val idx = intKeys.binarySearchInt(id)
        return if (idx >= 0) intValues[idx] else null
    }

    /** Primitive iteration over fixed bools in ascending-key order. No allocation. */
    inline fun forEachBool(action: (id: Int, value: Boolean) -> Unit) {
        for (i in boolKeys.indices) action(boolKeys[i], boolValues[i])
    }

    /** Primitive iteration over fixed ints in ascending-key order. No allocation. */
    inline fun forEachInt(action: (id: Int, value: Long) -> Unit) {
        for (i in intKeys.indices) action(intKeys[i], intValues[i])
    }

    /** Map view. Allocates a `LinkedHashMap` per access; hot paths should call [forEachBool] /
     *  [boolValueOrNull] instead. */
    val bools: Map<Int, Boolean>
        get() = pinMap(boolKeys) { boolValues[it] }

    /** Map view. Allocates per access; see [bools]. */
    val ints: Map<Int, Long>
        get() = pinMap(intKeys) { intValues[it] }

    @InternalKlauseApi
    fun sameValues(other: VariablePins): Boolean = boolKeys.contentEquals(other.boolKeys) &&
        boolValues.contentEquals(other.boolValues) &&
        intKeys.contentEquals(other.intKeys) &&
        intValues.contentEquals(other.intValues)

    @InternalKlauseApi
    fun valuesHash(): Int {
        var h = boolKeys.contentHashCode()
        h = 31 * h + boolValues.contentHashCode()
        h = 31 * h + intKeys.contentHashCode()
        h = 31 * h + intValues.contentHashCode()
        return h
    }
}

private inline fun <V> pinMap(keys: IntArray, value: (index: Int) -> V): Map<Int, V> {
    if (keys.isEmpty()) return emptyMap()
    return keys.indices.associateTo(LinkedHashMap<Int, V>(keys.size)) { keys[it] to value(it) }
}
