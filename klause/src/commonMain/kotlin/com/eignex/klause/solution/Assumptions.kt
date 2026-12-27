package com.eignex.klause.solution

import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys

/**
 * Call-scoped pins of variables to values, accepted by the entry points on [com.eignex.klause.engine.Solver] and
 * [com.eignex.klause.engine.Optimizer]. The `Problem` is untouched; operations that cannot enforce non-empty
 * assumptions reject them, and session counting uses an isolated conditioned model.
 *
 * Jointly infeasible assumptions may yield `null` / `Unknown` instead of `Unsat` when the engine cannot prove
 * unsatisfiability.
 *
 * Exact pins come from [withBool] / [withInt] / [mergedWith]. Presolve-derived bound tightenings, holes and
 * set restrictions ride alongside in [deductions] and are applied together with the pins at seed time.
 *
 * Storage is parallel arrays sorted by key. The [bools] / [ints] map views allocate on every access; hot
 * paths use [forEachBool], [forEachInt], [boolValueOrNull] and [intValueOrNull].
 */
class Assumptions internal constructor(
    /** Bool var ids, ascending. Public for primitive iteration in [forEachBool]. */
    val boolKeys: IntArray,
    /** Pinned values aligned with [boolKeys]. */
    val boolValues: BooleanArray,
    /** Int var ids pinned to an exact value, ascending. */
    val intKeys: IntArray,
    /** Pinned values aligned with [intKeys]. */
    val intValues: LongArray,
    /** Presolve-derived bound/hole/set narrowings applied alongside the pins; disjoint from [intKeys]. */
    val deductions: DeducedRestrictions = DeducedRestrictions.None,
) {

    // Operations may outlive the caller's scope, so capture every pin and restriction array.
    internal fun snapshot(): Assumptions = Assumptions(
        boolKeys.copyOf(), boolValues.copyOf(), intKeys.copyOf(), intValues.copyOf(),
        DeducedRestrictions(
            deductions.intMinKeys.copyOf(), deductions.intMinValues.copyOf(),
            deductions.intMaxKeys.copyOf(), deductions.intMaxValues.copyOf(),
            deductions.intHoleVarIds.copyOf(), deductions.intHoleValues.copyOf(),
            deductions.intSetKeys.copyOf(), deductions.intSetOffsets.copyOf(), deductions.intSetValues.copyOf(),
        ),
    )

    /** True iff no bool or int variable is pinned. */
    val isEmpty: Boolean get() = boolKeys.isEmpty() && intKeys.isEmpty()

    /** Number of pinned Boolean variables. */
    val numBools: Int get() = boolKeys.size

    /** Number of exactly-pinned integer variables. */
    val numInts: Int get() = intKeys.size

    /** True iff Boolean variable [id] is pinned. */
    fun isFrozenBool(id: Int): Boolean = boolKeys.binarySearchInt(id) >= 0

    /** True iff integer variable [id] is pinned to an exact value. */
    fun isFrozenInt(id: Int): Boolean = intKeys.binarySearchInt(id) >= 0

    /** Pinned value for bool [id], or `null` if it isn't an assumption. */
    fun boolValueOrNull(id: Int): Boolean? {
        val idx = boolKeys.binarySearchInt(id)
        return if (idx >= 0) boolValues[idx] else null
    }

    /** Pinned value for int [id], or `null` if it isn't an assumption. */
    fun intValueOrNull(id: Int): Long? {
        val idx = intKeys.binarySearchInt(id)
        return if (idx >= 0) intValues[idx] else null
    }

    /** Primitive iteration over bool pins in ascending-key order. No allocation. */
    inline fun forEachBool(action: (id: Int, value: Boolean) -> Unit) {
        for (i in boolKeys.indices) action(boolKeys[i], boolValues[i])
    }

    /** Primitive iteration over int pins in ascending-key order. No allocation. */
    inline fun forEachInt(action: (id: Int, value: Long) -> Unit) {
        for (i in intKeys.indices) action(intKeys[i], intValues[i])
    }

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
        // Bound/hole/set tightenings drop any var the merge pins exactly (the pin subsumes).
        val pinned = IntHashSet()
        for (i in 0 until mergedIntKeys.size) pinned.add(mergedIntKeys[i])
        val mergedDeductions = deductions.mergedWith(other.deductions, pinned)
        return Assumptions(
            boolKeys = mergedBoolKeys.toIntArray(),
            boolValues = mergedBoolValues.copyOf(mergedBoolKeys.size),
            intKeys = mergedIntKeys.toIntArray(),
            intValues = mergedIntValues.toLongArray(),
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
     *  int pin on [id] is overwritten; any prior bound tightening on [id] is dropped
     *  since the exact pin subsumes it. */
    fun withInt(id: Int, value: Long): Assumptions {
        val newDeductions = deductions.withoutBounds(id)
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

    /** Map view. Allocates a `LinkedHashMap` per access; hot paths should call [forEachBool] /
     *  [boolValueOrNull] instead. */
    val bools: Map<Int, Boolean>
        get() = pinMap(boolKeys) { boolValues[it] }

    /** Map view. Allocates per access — see [bools]. */
    val ints: Map<Int, Long>
        get() = pinMap(intKeys) { intValues[it] }

    override fun equals(other: Any?): Boolean {
        if (other !is Assumptions) return false
        return boolKeys.contentEquals(other.boolKeys) &&
            boolValues.contentEquals(other.boolValues) &&
            intKeys.contentEquals(other.intKeys) &&
            intValues.contentEquals(other.intValues) &&
            deductions == other.deductions
    }

    override fun hashCode(): Int {
        var h = boolKeys.contentHashCode()
        h = 31 * h + boolValues.contentHashCode()
        h = 31 * h + intKeys.contentHashCode()
        h = 31 * h + intValues.contentHashCode()
        h = 31 * h + deductions.hashCode()
        return h
    }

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
        internal fun mergeAll(scopes: Iterable<Assumptions>): Assumptions {
            var single: Assumptions? = null
            var nonEmptyCount = 0
            var anyDeductions = false
            for (scope in scopes) {
                val hasDeductions = !scope.deductions.isEmpty
                if (scope.isEmpty && !hasDeductions) continue
                nonEmptyCount++
                if (nonEmptyCount == 1) single = scope
                if (hasDeductions) anyDeductions = true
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
            val mergedDeductions = if (anyDeductions) mergeDeductions(scopes, intMap) else DeducedRestrictions.None
            return Assumptions(boolKeys, boolValues, intKeys, intValues, mergedDeductions)
        }

        private fun mergeDeductions(scopes: Iterable<Assumptions>, pinnedInts: MutableIntLongMap): DeducedRestrictions {
            val minMap = MutableIntLongMap()
            val maxMap = MutableIntLongMap()
            val holeMap = MutableIntObjectMap<LongHashSet>()
            val setMap = MutableIntObjectMap<LongArray>()
            for (scope in scopes) {
                val restrictions = scope.deductions
                if (restrictions.isEmpty) continue
                restrictions.forEachIntMin { id, value ->
                    if (!pinnedInts.containsKey(id)) {
                        minMap.put(id, maxOf(minMap.getOrDefault(id, Long.MIN_VALUE), value))
                    }
                }
                restrictions.forEachIntMax { id, value ->
                    if (!pinnedInts.containsKey(id)) {
                        maxMap.put(id, minOf(maxMap.getOrDefault(id, Long.MAX_VALUE), value))
                    }
                }
                restrictions.forEachIntHole { id, value ->
                    if (!pinnedInts.containsKey(id)) holeMap.getOrPut(id) { LongHashSet() }.add(value)
                }
                restrictions.forEachIntSet { id, survivors ->
                    if (!pinnedInts.containsKey(id)) setMap.put(id, survivors)
                }
            }
            return DeducedRestrictions.build(minMap, maxMap, holeMap, setMap)
        }
    }
}
