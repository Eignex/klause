package com.eignex.klause.propagation

import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.solution.pinMap
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.arrays.emptyBooleanArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys

/**
 * Result of `Problem.propagate`. Either a (possibly empty) set of
 * literals/values forced beyond the input assumptions, or a sound (but incomplete) proof of
 * infeasibility.
 */
sealed interface PropagationResult {

    /**
     * Newly forced facts beyond the input assumptions, as parallel arrays sorted by key. The primitive accessors
     * are the hot path; the [bools] / [ints] map views serve cold call sites.
     */
    class Implied internal constructor(
        /** Bool var ids in ascending order. */
        val boolKeys: IntArray,
        /** Forced values aligned with [boolKeys]. */
        val boolValues: BooleanArray,
        /** Int var ids forced to a singleton value, ascending. */
        val intKeys: IntArray,
        /** Forced values aligned with [intKeys]. */
        val intValues: LongArray,
        /** Int var ids whose lower bound was tightened short of a singleton, ascending; disjoint from [intKeys]. */
        val intMinKeys: IntArray = emptyIntArray(),
        /** Lower-bound values aligned with [intMinKeys]. */
        val intMinValues: LongArray = emptyLongArray(),
        /** Int var ids whose upper bound was tightened, ascending. */
        val intMaxKeys: IntArray = emptyIntArray(),
        /** Upper-bound values aligned with [intMaxKeys]. */
        val intMaxValues: LongArray = emptyLongArray(),
        /** Interior holes: parallel `(varId, value)` rows in lex order. Each row
         *  encodes `v ≠ value`, with `value` strictly between v's current min and max. */
        val intHoleVarIds: IntArray = emptyIntArray(),
        /** Forbidden values aligned with [intHoleVarIds]. */
        val intHoleValues: LongArray = emptyLongArray(),
        /** Variables reduced to a sparse survivor set, ascending, instead of O(span) holes; disjoint from [intKeys]. */
        val intSetKeys: IntArray = emptyIntArray(),
        /** CSR row offsets into [intSetValues]; size `intSetKeys.size + 1`, or empty when there are none. */
        val intSetOffsets: IntArray = emptyIntArray(),
        /** Concatenated ascending survivor values, sliced per variable by [intSetOffsets]. */
        val intSetValues: LongArray = emptyLongArray(),
    ) : PropagationResult {

        /** True iff nothing was forced. */
        val isEmpty: Boolean get() = boolKeys.isEmpty() && intKeys.isEmpty()

        /** Number of forced Boolean variables. */
        val numBools: Int get() = boolKeys.size

        /** Number of forced (singleton) integer variables. */
        val numInts: Int get() = intKeys.size

        /** Forced value for bool [id], or null if not implied. */
        fun boolValueOrNull(id: Int): Boolean? {
            val idx = boolKeys.binarySearchInt(id)
            return if (idx >= 0) boolValues[idx] else null
        }

        /** Forced value for int [id], or null if not implied. */
        fun intValueOrNull(id: Int): Long? {
            val idx = intKeys.binarySearchInt(id)
            return if (idx >= 0) intValues[idx] else null
        }

        /** Tightened lower bound for int [id], or null if none. */
        fun intMinOrNullCompat(id: Int): Long? {
            val idx = intMinKeys.binarySearchInt(id)
            return if (idx >= 0) intMinValues[idx] else null
        }

        /** Tightened upper bound for int [id], or null if none. */
        fun intMaxOrNullCompat(id: Int): Long? {
            val idx = intMaxKeys.binarySearchInt(id)
            return if (idx >= 0) intMaxValues[idx] else null
        }

        /** Invoke [action] for each lower-bound tightening `(id, value)`. */
        inline fun forEachIntMin(action: (id: Int, value: Long) -> Unit) {
            for (i in intMinKeys.indices) action(intMinKeys[i], intMinValues[i])
        }

        /** Invoke [action] for each upper-bound tightening `(id, value)`. */
        inline fun forEachIntMax(action: (id: Int, value: Long) -> Unit) {
            for (i in intMaxKeys.indices) action(intMaxKeys[i], intMaxValues[i])
        }

        /** Invoke [action] for each interior hole `(id, forbiddenValue)`. */
        inline fun forEachIntHole(action: (id: Int, value: Long) -> Unit) {
            for (i in intHoleVarIds.indices) action(intHoleVarIds[i], intHoleValues[i])
        }

        /** Invoke [action] for each forced Boolean `(id, value)`. */
        inline fun forEachBool(action: (id: Int, value: Boolean) -> Unit) {
            for (i in boolKeys.indices) action(boolKeys[i], boolValues[i])
        }

        /** Invoke [action] for each forced integer `(id, value)`. */
        inline fun forEachInt(action: (id: Int, value: Long) -> Unit) {
            for (i in intKeys.indices) action(intKeys[i], intValues[i])
        }

        /** Invoke [action] for each survivor-set restriction `(id, ascending survivors)`. */
        inline fun forEachIntSet(action: (id: Int, survivors: LongArray) -> Unit) {
            for (i in intSetKeys.indices) {
                action(intSetKeys[i], intSetValues.copyOfRange(intSetOffsets[i], intSetOffsets[i + 1]))
            }
        }

        /** This implied set as [Assumptions]; the layouts match, so each array is copied without rebuilding. */
        fun toAssumptions(): Assumptions = Assumptions(
            boolKeys, boolValues, intKeys, intValues,
            DeducedRestrictions(
                intMinKeys, intMinValues, intMaxKeys, intMaxValues, intHoleVarIds, intHoleValues,
                intSetKeys, intSetOffsets, intSetValues,
            ),
        ).snapshot()

        /** Map view. Allocates a `LinkedHashMap` per access; hot paths should use
         *  [forEachBool] / [boolValueOrNull] instead. */
        val bools: Map<Int, Boolean>
            get() = pinMap(boolKeys) { boolValues[it] }

        /** Map view. See [bools]. */
        val ints: Map<Int, Long>
            get() = pinMap(intKeys) { intValues[it] }

        override fun equals(other: Any?): Boolean {
            if (other !is Implied) return false
            return boolKeys.contentEquals(other.boolKeys) &&
                boolValues.contentEquals(other.boolValues) &&
                intKeys.contentEquals(other.intKeys) &&
                intValues.contentEquals(other.intValues)
        }

        override fun hashCode(): Int {
            var h = boolKeys.contentHashCode()
            h = 31 * h + boolValues.contentHashCode()
            h = 31 * h + intKeys.contentHashCode()
            h = 31 * h + intValues.contentHashCode()
            return h
        }

        override fun toString(): String = "Implied(bools=$bools, ints=$ints)"

        /**
         * Conjunction with [other]: conflicting assignments or empty narrowed domains return [Unsat], bounds take
         * the tighter value, holes union, survivor sets intersect, and a variable pinned in the union leaves the
         * bound, hole and set tables.
         */
        fun merge(other: Implied): PropagationResult = ImpliedMerger(this, other).merge()

        /** This implied set with int [v]'s lower bound raised to at least [newMin]. */
        fun withMin(v: Int, newMin: Long): Implied = edited { mins, _, _ ->
            mins.put(v, maxOf(mins.getOrDefault(v, Long.MIN_VALUE), newMin))
        }

        /** This implied set with int [v]'s upper bound lowered to at most [newMax]. */
        fun withMax(v: Int, newMax: Long): Implied = edited { _, maxes, _ ->
            maxes.put(v, minOf(maxes.getOrDefault(v, Long.MAX_VALUE), newMax))
        }

        /** This implied set with interior [value] excluded from int [v]'s domain (`v ≠ value`). */
        fun withHole(v: Int, value: Long): Implied = edited { _, _, holes ->
            holes.getOrPut(v) { LongHashSet() }.add(value)
        }

        private inline fun edited(
            edit: (
                mins: MutableIntLongMap,
                maxes: MutableIntLongMap,
                holes: MutableIntObjectMap<LongHashSet>,
            ) -> Unit,
        ): Implied {
            val bools = MutableIntObjectMap<Boolean>()
            forEachBool { k, v -> bools.put(k, v) }
            val ints = MutableIntLongMap()
            forEachInt { k, v -> ints.put(k, v) }
            val mins = MutableIntLongMap()
            forEachIntMin { k, v -> mins.put(k, v) }
            val maxes = MutableIntLongMap()
            forEachIntMax { k, v -> maxes.put(k, v) }
            val holes = MutableIntObjectMap<LongHashSet>()
            forEachIntHole { id, v -> holes.getOrPut(id) { LongHashSet() }.add(v) }
            val sets = MutableIntObjectMap<LongArray>()
            forEachIntSet { id, survivors -> sets.put(id, survivors) }
            edit(mins, maxes, holes)
            return build(bools, ints, mins, maxes, holes, sets)
        }

        /** Shared [PropagationResult] instances. */
        companion object {
            internal fun build(
                bools: MutableIntObjectMap<Boolean>,
                ints: MutableIntLongMap,
                mins: MutableIntLongMap,
                maxes: MutableIntLongMap,
                holes: MutableIntObjectMap<LongHashSet>,
                sets: MutableIntObjectMap<LongArray>,
            ): Implied {
                val bKeys = bools.sortedKeys()
                val iKeys = ints.sortedKeys()
                val deduced = DeducedRestrictions.build(mins, maxes, holes, sets)
                if (bKeys.isEmpty() && iKeys.isEmpty() && deduced.isEmpty) return EMPTY
                return Implied(
                    boolKeys = bKeys,
                    boolValues = BooleanArray(bKeys.size) { bools.getValue(bKeys[it]) },
                    intKeys = iKeys,
                    intValues = LongArray(iKeys.size) { ints.getOrDefault(iKeys[it], 0L) },
                    intMinKeys = deduced.intMinKeys,
                    intMinValues = deduced.intMinValues,
                    intMaxKeys = deduced.intMaxKeys,
                    intMaxValues = deduced.intMaxValues,
                    intHoleVarIds = deduced.intHoleVarIds,
                    intHoleValues = deduced.intHoleValues,
                    intSetKeys = deduced.intSetKeys,
                    intSetOffsets = deduced.intSetOffsets,
                    intSetValues = deduced.intSetValues,
                )
            }

            /** The empty implied set (nothing forced). */
            val EMPTY: Implied = Implied(emptyIntArray(), emptyBooleanArray(), emptyIntArray(), emptyLongArray())

            /** Map-based factory; the bound-tightening args carry non-singleton deductions. */
            operator fun invoke(
                bools: Map<Int, Boolean> = emptyMap(),
                ints: Map<Int, Long> = emptyMap(),
                intMinKeys: IntArray = emptyIntArray(),
                intMinValues: LongArray = emptyLongArray(),
                intMaxKeys: IntArray = emptyIntArray(),
                intMaxValues: LongArray = emptyLongArray(),
                intHoleVarIds: IntArray = emptyIntArray(),
                intHoleValues: LongArray = emptyLongArray(),
                intSetKeys: IntArray = emptyIntArray(),
                intSetOffsets: IntArray = emptyIntArray(),
                intSetValues: LongArray = emptyLongArray(),
            ): Implied {
                if (bools.isEmpty() && ints.isEmpty() &&
                    intMinKeys.isEmpty() && intMaxKeys.isEmpty() && intHoleVarIds.isEmpty() && intSetKeys.isEmpty()
                ) {
                    return EMPTY
                }
                val bKeys = bools.keys.toIntArray().also { it.sort() }
                val bVals = BooleanArray(bKeys.size) { bools.getValue(bKeys[it]) }
                val iKeys = ints.keys.toIntArray().also { it.sort() }
                val iVals = LongArray(iKeys.size) { ints.getValue(iKeys[it]) }
                return Implied(
                    bKeys, bVals, iKeys, iVals,
                    intMinKeys, intMinValues, intMaxKeys, intMaxValues,
                    intHoleVarIds, intHoleValues,
                    intSetKeys, intSetOffsets, intSetValues,
                )
            }
        }
    }

    /**
     * Sound, incomplete proof of infeasibility.
     *
     * [conflictLevels] are the decision levels involved; level 0, the problem-constraint phase, never appears.
     * [conflictBools] / [conflictInts] name the variables native conflict analysis visited when it learned a
     * constraint, else the decision variables at the conflicting levels. [conflictFactors] are the
     * `Problem.factors` ids that derived the contradiction, empty when a seed assumption check failed. The
     * conflict is jointly unsatisfiable but not necessarily minimal; an empty one means the problem constraints
     * alone are infeasible.
     */
    // Primitive arrays: produced once per conflict on a hot path and only iterated or membership-tested. Array
    // fields compare by reference; no consumer compares a whole Unsat by value.
    @ConsistentCopyVisibility
    data class Unsat internal constructor(
        val conflictBools: IntArray = emptyIntArray(),
        val conflictInts: IntArray = emptyIntArray(),
        val conflictLevels: IntArray = emptyIntArray(),
        val conflictFactors: IntArray = emptyIntArray(),
        // Null at level 0, inside an assumption seed, or in a backend that does not run the analyzer.
        internal val learnedClause: ConflictAnalyzer.AnalysisResult? = null,
    ) : PropagationResult
}

private class ImpliedMerger(
    private val left: PropagationResult.Implied,
    private val right: PropagationResult.Implied,
) {
    private val bools = MutableIntObjectMap<Boolean>()
    private val ints = MutableIntLongMap()
    private val mins = MutableIntLongMap()
    private val maxes = MutableIntLongMap()
    private val holes = MutableIntObjectMap<LongHashSet>()
    private val sets = MutableIntObjectMap<LongArray>()

    fun merge(): PropagationResult {
        val consistent = mergeBools() &&
            mergeInts() &&
            mergeSets() &&
            applyBoundsAndHoles()
        return if (consistent) {
            PropagationResult.Implied.build(bools, ints, mins, maxes, holes, sets)
        } else {
            PropagationResult.Unsat()
        }
    }

    private fun applyBoundsAndHoles(): Boolean {
        left.forEachIntMin { k, v -> mins.put(k, v) }
        right.forEachIntMin { k, v -> mins.put(k, maxOf(mins.getOrDefault(k, Long.MIN_VALUE), v)) }
        left.forEachIntMax { k, v -> maxes.put(k, v) }
        right.forEachIntMax { k, v -> maxes.put(k, minOf(maxes.getOrDefault(k, Long.MAX_VALUE), v)) }
        left.forEachIntHole { id, v -> holes.getOrPut(id) { LongHashSet() }.add(v) }
        right.forEachIntHole { id, v -> holes.getOrPut(id) { LongHashSet() }.add(v) }
        return validateAndStripPinnedInts() &&
            narrowSurvivorSets() &&
            snapLowerBoundsPastHoles() &&
            snapUpperBoundsPastHoles() &&
            resolveTightBounds() &&
            trimHolesOutsideBounds()
    }

    private fun mergeBools(): Boolean {
        left.forEachBool { k, v -> bools.put(k, v) }
        right.forEachBool { k, v ->
            val existing = bools[k]
            if (existing != null && existing != v) return false
            bools.put(k, v)
        }
        return true
    }

    private fun mergeInts(): Boolean {
        left.forEachInt { k, v -> ints.put(k, v) }
        right.forEachInt { k, v ->
            if (ints.containsKey(k) && ints.getOrDefault(k, 0L) != v) return false
            ints.put(k, v)
        }
        return true
    }

    private fun mergeSets(): Boolean {
        left.forEachIntSet { id, s ->
            if (s.isEmpty()) return false
            sets.put(id, s)
        }
        right.forEachIntSet { id, t ->
            val existing = sets[id]
            val merged = if (existing == null) t else intersectSorted(existing, t)
            if (merged.isEmpty()) return false
            sets.put(id, merged)
        }
        return true
    }

    private fun validateAndStripPinnedInts(): Boolean {
        var consistent = true
        ints.forEach { k, value ->
            if (mins.containsKey(k) && value < mins.getOrDefault(k, Long.MIN_VALUE)) consistent = false
            if (maxes.containsKey(k) && value > maxes.getOrDefault(k, Long.MAX_VALUE)) consistent = false
            if (holes[k]?.contains(value) == true) consistent = false
            val survivors = sets[k]
            if (survivors != null && survivors.binarySearchLong(value) < 0) consistent = false
            mins.remove(k)
            maxes.remove(k)
            holes.remove(k)
            sets.remove(k)
        }
        return consistent
    }

    private fun narrowSurvivorSets(): Boolean {
        for (k in sets.sortedKeys()) {
            val raw = sets.getValue(k)
            val lo = if (mins.containsKey(k)) mins.getOrDefault(k, Long.MIN_VALUE) else Long.MIN_VALUE
            val hi = if (maxes.containsKey(k)) maxes.getOrDefault(k, Long.MAX_VALUE) else Long.MAX_VALUE
            val kept = filterSurvivors(raw, lo, hi, holes[k])
            if (kept.isEmpty()) return false
            mins.remove(k)
            maxes.remove(k)
            holes.remove(k)
            if (kept.size == 1) {
                sets.remove(k)
                ints.put(k, kept[0])
            } else {
                sets.put(k, kept)
            }
        }
        return true
    }

    private fun filterSurvivors(raw: LongArray, lo: Long, hi: Long, forbidden: LongHashSet?): LongArray {
        if (lo == Long.MIN_VALUE && hi == Long.MAX_VALUE && forbidden == null) return raw
        val out = LongArrayList(raw.size)
        for (v in raw) {
            if (v in lo..hi && forbidden?.contains(v) != true) out.add(v)
        }
        return out.toLongArray()
    }

    private fun snapLowerBoundsPastHoles(): Boolean {
        for (k in mins.sortedKeys()) {
            val forbidden = holes[k] ?: continue
            var lo = mins.getOrDefault(k, Long.MIN_VALUE)
            while (lo in forbidden) {
                if (lo == Long.MAX_VALUE) return false
                lo++
            }
            mins.put(k, lo)
        }
        return true
    }

    private fun snapUpperBoundsPastHoles(): Boolean {
        for (k in maxes.sortedKeys()) {
            val forbidden = holes[k] ?: continue
            var hi = maxes.getOrDefault(k, Long.MAX_VALUE)
            while (hi in forbidden) {
                if (hi == Long.MIN_VALUE) return false
                hi--
            }
            maxes.put(k, hi)
        }
        return true
    }

    private fun resolveTightBounds(): Boolean {
        for (k in mins.sortedKeys()) {
            if (!maxes.containsKey(k)) continue
            val lo = mins.getOrDefault(k, Long.MIN_VALUE)
            val hi = maxes.getOrDefault(k, Long.MAX_VALUE)
            if (lo > hi) return false
            if (lo == hi) {
                mins.remove(k)
                maxes.remove(k)
                holes.remove(k)
                ints.put(k, lo)
            }
        }
        return true
    }

    private fun trimHolesOutsideBounds(): Boolean {
        for (k in holes.sortedKeys()) {
            val hasMin = mins.containsKey(k)
            val hasMax = maxes.containsKey(k)
            if (!hasMin && !hasMax) continue
            val lo = if (hasMin) mins.getOrDefault(k, Long.MIN_VALUE) else Long.MIN_VALUE
            val hi = if (hasMax) maxes.getOrDefault(k, Long.MAX_VALUE) else Long.MAX_VALUE
            val filtered = LongHashSet()
            holes.getValue(k).forEach { value ->
                if ((!hasMin || value > lo) && (!hasMax || value < hi)) filtered.add(value)
            }
            if (filtered.isEmpty()) holes.remove(k) else holes.put(k, filtered)
        }
        return true
    }

    private fun intersectSorted(a: LongArray, b: LongArray): LongArray {
        val out = LongArrayList(minOf(a.size, b.size))
        var i = 0
        var j = 0
        while (i < a.size && j < b.size) {
            when {
                a[i] < b[j] -> i++

                a[i] > b[j] -> j++

                else -> {
                    out.add(a[i])
                    i++
                    j++
                }
            }
        }
        return out.toLongArray()
    }
}
