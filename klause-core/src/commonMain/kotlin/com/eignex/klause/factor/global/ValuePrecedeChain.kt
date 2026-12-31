package com.eignex.klause.factor.global

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

/**
 * `value_precede_chain(values, xs)`: for every `i` in `1 until values.size`, any occurrence of `values(i)`
 * in [xs] must be preceded by an occurrence of `values(i - 1)`. When [covered] is `true`, every value in
 * [values] must also appear at least once in [xs].
 *
 * Propagation enforces GAC over the whole chain by tracking feasible first-occurrence prefixes forward and
 * backward (Y. C. Law and J. H. M. Lee, "Global Constraints for Integer and Set Value Precedence", CP 2004,
 * https://doi.org/10.1007/978-3-540-30201-8_28; "Symmetry Breaking Constraints for Value Symmetries in
 * Constraint Satisfaction", Constraints 2006, https://doi.org/10.1007/s10601-006-7095-8).
 */
class ValuePrecedeChain(
    /** Ordered chain of values whose first occurrences must appear in sequence. */
    val values: LongArray,
    /** Sequence of integer variable ids over which precedence holds. */
    val xs: IntArray,
    /** When `true`, every value in [values] must appear at least once in [xs]. */
    val covered: Boolean = false,
) : KeyedFactor(FactorKind.VALUE_PRECEDE_CHAIN) {

    override val structuralKeyWeight: Int = (xs.size.toLong() + values.size.toLong())
        .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()

    override fun remap(mapping: VarRemap): Factor = ValuePrecedeChain(values, mapping.ints(xs), covered)

    // Positional: both value chain order and variable sequence order decide precedence.
    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.bool(covered)
        sink.constLongs(values)
        sink.intVars(xs)
    }

    override fun remapValues(valueMap: (Long) -> Long): Factor =
        ValuePrecedeChain(LongArray(values.size) { valueMap(values[it]) }, xs, covered)

    override val variables: VarList = SpanIntVars(xs)
}

// Canonical view of a value precedence chain shared by propagation and local search.
// Keeping only the first occurrence of each variable in `xs` preserves exact semantics because a later
// occurrence of the same variable never alters any value's first occurrence; distinct variables then
// satisfy the independent-domain premise of Law & Lee's prefix DP. Any duplicate value in `values`
// introduces a cycle `v_a -> ... -> v_b = v_a`, making every value from the earliest repeated index
// onward statically impossible.
@InternalKlauseApi
class ValuePrecedeChainSpec(rawValues: LongArray, rawXs: IntArray, val covered: Boolean) {
    val uniqueXs: IntArray
    val activeValues: LongArray
    val forbiddenList: LongArray
    val forbiddenSet: LongHashSet
    val valueToRank: MutableLongIntMap
    val unsatisfiable: Boolean

    init {
        val seenVars = IntHashSet(rawXs.size)
        var hasDupVar = false
        for (v in rawXs) {
            if (!seenVars.add(v)) {
                hasDupVar = true
                break
            }
        }
        uniqueXs = if (!hasDupVar) {
            rawXs
        } else {
            seenVars.clear()
            val out = IntArrayList(rawXs.size)
            for (v in rawXs) {
                if (seenVars.add(v)) out.add(v)
            }
            out.toIntArray()
        }

        val firstIndex = MutableLongIntMap(rawValues.size)
        var cycleStart = rawValues.size
        for (r in rawValues.indices) {
            val value = rawValues[r]
            val prev = firstIndex.getOrDefault(value, -1)
            if (prev >= 0) {
                if (prev < cycleStart) cycleStart = prev
            } else {
                firstIndex.put(value, r)
            }
        }

        activeValues = if (cycleStart == rawValues.size) rawValues else rawValues.copyOf(cycleStart)
        if (cycleStart < rawValues.size) {
            val fSet = LongHashSet(rawValues.size - cycleStart)
            val fList = LongArrayList(rawValues.size - cycleStart)
            for (r in cycleStart until rawValues.size) {
                val value = rawValues[r]
                if (fSet.add(value)) fList.add(value)
            }
            forbiddenSet = fSet
            forbiddenList = fList.toLongArray()
        } else {
            forbiddenSet = LongHashSet()
            forbiddenList = emptyLongArray()
        }

        val ranks = MutableLongIntMap(activeValues.size)
        for (r in activeValues.indices) ranks.put(activeValues[r], r)
        valueToRank = ranks
        unsatisfiable = covered && (cycleStart < rawValues.size || uniqueXs.size < activeValues.size)
    }
}
