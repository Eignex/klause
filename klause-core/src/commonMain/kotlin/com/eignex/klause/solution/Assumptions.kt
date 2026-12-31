package com.eignex.klause.solution

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys

/**
 * Call-scoped pins of variables to values, accepted by the entry points on `Solver` and
 * `Optimizer`. The `Problem` is untouched; operations that cannot enforce non-empty
 * assumptions reject them, and session counting uses an isolated conditioned model.
 *
 * Jointly infeasible assumptions may yield `null` / `Unknown` instead of `Unsat` when the engine cannot prove
 * unsatisfiability.
 *
 * Exact pins come from [withBool] / [withInt] / [mergedWith]. Presolve-derived bound tightenings, holes and
 * set restrictions ride alongside in [deductions] and are applied together with the pins at seed time.
 */
class Assumptions @InternalKlauseApi constructor(
    boolKeys: IntArray,
    boolValues: BooleanArray,
    intKeys: IntArray,
    intValues: LongArray,
    deductions: DeducedRestrictions = DeducedRestrictions.None,
) : VariablePins(boolKeys, boolValues, intKeys, intValues, deductions) {

    // Operations may outlive the caller's scope, so capture every pin and restriction array.
    @InternalKlauseApi
    fun snapshot(): Assumptions = Assumptions(
        boolKeys.copyOf(), boolValues.copyOf(), intKeys.copyOf(), intValues.copyOf(),
        DeducedRestrictions(
            deductions.intMinKeys.copyOf(), deductions.intMinValues.copyOf(),
            deductions.intMaxKeys.copyOf(), deductions.intMaxValues.copyOf(),
            deductions.intHoleVarIds.copyOf(), deductions.intHoleValues.copyOf(),
            deductions.intSetKeys.copyOf(), deductions.intSetOffsets.copyOf(), deductions.intSetValues.copyOf(),
        ),
    )

    /** True iff Boolean variable [id] is pinned. */
    fun isFrozenBool(id: Int): Boolean = boolKeys.binarySearchInt(id) >= 0

    /** True iff integer variable [id] is pinned to an exact value. */
    fun isFrozenInt(id: Int): Boolean = intKeys.binarySearchInt(id) >= 0

    /**
     * Merge `this` with [other]; on key overlap, [other]'s value wins (last-write
     * semantics, which sessions rely on). Returns a fresh [Assumptions]; the inputs are untouched.
     */
    fun mergedWith(other: Assumptions): Assumptions {
        if (other.isEmpty && other.deductions.isEmpty) return this
        if (this.isEmpty && deductions.isEmpty) return other
        val mergedBoolKeys = IntArrayList(boolKeys.size + other.boolKeys.size)
        val mergedBoolValues = BooleanArray(boolKeys.size + other.boolKeys.size)
        forEachMerged(boolKeys, other.boolKeys) { fromOther, k ->
            val source = if (fromOther) other else this
            mergedBoolValues[mergedBoolKeys.size] = source.boolValues[k]
            mergedBoolKeys.add(source.boolKeys[k])
        }
        val mergedIntKeys = IntArrayList(intKeys.size + other.intKeys.size)
        val mergedIntValues = LongArrayList(intKeys.size + other.intKeys.size)
        forEachMerged(intKeys, other.intKeys) { fromOther, k ->
            val source = if (fromOther) other else this
            mergedIntKeys.add(source.intKeys[k])
            mergedIntValues.add(source.intValues[k])
        }
        val intKeysArray = mergedIntKeys.toIntArray()
        val intValuesArray = mergedIntValues.toLongArray()
        // Drop only deductions that the merged exact pin satisfies; violated restrictions remain active.
        val mergedDeductions = DeducedRestrictions.merge(listOf(this, other)) { id ->
            val idx = intKeysArray.binarySearchInt(id)
            if (idx >= 0) intValuesArray[idx] else null
        }
        return Assumptions(
            boolKeys = mergedBoolKeys.toIntArray(),
            boolValues = mergedBoolValues.copyOf(mergedBoolKeys.size),
            intKeys = intKeysArray,
            intValues = intValuesArray,
            deductions = mergedDeductions,
        )
    }

    private fun copy(
        boolKeys: IntArray = this.boolKeys,
        boolValues: BooleanArray = this.boolValues,
        intKeys: IntArray = this.intKeys,
        intValues: LongArray = this.intValues,
        deductions: DeducedRestrictions = this.deductions,
    ): Assumptions = Assumptions(boolKeys, boolValues, intKeys, intValues, deductions)

    /** Return a fresh [Assumptions] that also pins bool [id] to [value]. Existing
     *  bool pin on [id] is overwritten. */
    fun withBool(id: Int, value: Boolean): Assumptions {
        val idx = boolKeys.binarySearchInt(id)
        return if (idx >= 0) {
            val nv = boolValues.copyOf()
            nv[idx] = value
            copy(boolValues = nv)
        } else {
            val insert = -(idx + 1)
            copy(boolKeys = boolKeys.inserted(insert, id), boolValues = boolValues.inserted(insert, value))
        }
    }

    /** Return a fresh [Assumptions] that also pins int [id] to [value]. Existing
     *  int pin on [id] is overwritten; any prior bound tightening on [id] satisfied
     *  by [value] is dropped. */
    fun withInt(id: Int, value: Long): Assumptions {
        val newDeductions = deductions.withoutBoundsSubsumedBy(id, value)
        val idx = intKeys.binarySearchInt(id)
        return if (idx >= 0) {
            val nv = intValues.copyOf()
            nv[idx] = value
            copy(intValues = nv, deductions = newDeductions)
        } else {
            val insert = -(idx + 1)
            copy(
                intKeys = intKeys.inserted(insert, id),
                intValues = intValues.inserted(insert, value),
                deductions = newDeductions,
            )
        }
    }

    /** Return a fresh [Assumptions] with [id]'s lower bound tightened to at least [value]. */
    fun withTightenedMin(id: Int, value: Long): Assumptions = copy(deductions = deductions.withTightenedMin(id, value))

    /** Return a fresh [Assumptions] with [id]'s upper bound tightened to at most [value]. */
    fun withTightenedMax(id: Int, value: Long): Assumptions = copy(deductions = deductions.withTightenedMax(id, value))

    /** Return a fresh [Assumptions] with `id ≠ value` added as an interior-hole assumption. Idempotent if
     *  the hole already exists. The caller ensures [value] is in the var's current effective domain; the
     *  engine raises on an attempt to exclude a singleton's sole value. */
    fun withIntHole(id: Int, value: Long): Assumptions = copy(deductions = deductions.withIntHole(id, value))

    override fun equals(other: Any?): Boolean =
        other is Assumptions && sameValues(other) && deductions == other.deductions

    override fun hashCode(): Int = 31 * valuesHash() + deductions.hashCode()

    override fun toString(): String = "Assumptions(bools=$bools, ints=$ints)"

    /** Shared [Assumptions] instances and builders. */
    companion object {
        /** The empty assumption set (nothing pinned). */
        val None: Assumptions =
            Assumptions(emptyIntArray(), emptyBooleanArray(), emptyIntArray(), emptyLongArray())

        /** Map-based factory, e.g. `Assumptions(bools = mapOf(0 to true))`. */
        operator fun invoke(bools: Map<Int, Boolean> = emptyMap(), ints: Map<Int, Long> = emptyMap()): Assumptions {
            if (bools.isEmpty() && ints.isEmpty()) return None
            val bKeys = bools.keys.toIntArray().also { it.sort() }
            val bVals = BooleanArray(bKeys.size) { bools.getValue(bKeys[it]) }
            val iKeys = ints.keys.toIntArray().also { it.sort() }
            val iVals = LongArray(iKeys.size) { ints.getValue(iKeys[it]) }
            return Assumptions(bKeys, bVals, iKeys, iVals)
        }

        // Single-pass merge preserving last-write semantics across all scopes without quadratic intermediate copies.
        @InternalKlauseApi
        fun mergeAll(scopes: Iterable<Assumptions>): Assumptions {
            var single: Assumptions? = null
            var nonEmptyCount = 0
            for (scope in scopes) {
                if (scope.isEmpty && scope.deductions.isEmpty) continue
                nonEmptyCount++
                if (nonEmptyCount == 1) single = scope
            }
            if (nonEmptyCount == 0) return None
            if (nonEmptyCount == 1) return checkNotNull(single)

            val boolMap = MutableIntObjectMap<Boolean>()
            val intMap = MutableIntLongMap()
            for (scope in scopes) {
                scope.forEachBool { id, value -> boolMap.put(id, value) }
                scope.forEachInt { id, value -> intMap.put(id, value) }
            }
            val boolKeys = boolMap.sortedKeys()
            val boolValues = BooleanArray(boolKeys.size) { boolMap.getValue(boolKeys[it]) }
            val intKeys = intMap.sortedKeys()
            val intValues = LongArray(intKeys.size) { intMap.getOrDefault(intKeys[it], 0L) }
            val mergedDeductions = DeducedRestrictions.merge(scopes) { id ->
                if (intMap.containsKey(id)) intMap.getOrDefault(id, 0L) else null
            }
            return Assumptions(boolKeys, boolValues, intKeys, intValues, mergedDeductions)
        }
    }
}
