package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.IntIntLookup
import com.eignex.util.collections.MutableIntIntMap

internal class PartitionSequence(
    val positionClass: IntArray,
    val prefixes: IntArray,
    val members: List<IntArray>,
    val classByVariable: IntIntLookup,
)

// Positive labels with a running maximum that starts at zero and rises by at most one
// give the order of first occurrences. Keep the original rows as the authority.
internal fun partitionSequencePreparation(
    problem: Problem,
    domains: Array<IntDomain>?,
    occurrences: Array<IntArray>,
): Sequence<PartitionSequence?> = sequence {
    val implied = problem.impliedFactorMask ?: return@sequence
    if (problem.semantics.effective.format != SourceFormat.FLATZINC || !problem.hasSymmetryBreaking) return@sequence
    val reader = PartitionSequenceReader(problem, domains, implied, occurrences)
    val maxima = IntArrayList()
    for (id in problem.factors.indices) {
        if (reader.maximum(id) != null) maxima.add(id)
        if ((id + 1) % PARTITION_SEQUENCE_BATCH == 0) yield(null)
    }
    yieldAll(reader.read(maxima))
}

private class PartitionSequenceReader(
    private val problem: Problem,
    private val domains: Array<IntDomain>?,
    private val implied: BooleanArray,
    private val occurrences: Array<IntArray>,
) {
    private val claimed = IntHashSet()
    private var visits = 0

    fun maximum(id: Int): ArrayMinMax? {
        if (!implied[id]) return null
        val max = problem.factors[id] as? ArrayMinMax ?: return null
        return max.takeIf { it.max && it.xs.size == 2 && it.result !in it.xs && it.xs[0] != it.xs[1] }
    }

    fun read(maxima: IntArrayList): Sequence<PartitionSequence?> = sequence {
        var firstLabel = -1
        for (initialMaximum in 0L..1L) {
            for (index in 0 until maxima.size) {
                if (++visits % PARTITION_SEQUENCE_BATCH == 0) yield(null)
                val id = maxima[index]
                if (id in claimed) continue
                val max = checkNotNull(maximum(id))
                val previous = max.xs.firstOrNull { fixed(it) == initialMaximum } ?: continue
                val label = otherInput(max, previous)
                if (!positive(label) || !boundedStep(max.result, previous)) continue
                if (initialMaximum == 0L && fixed(max.result) == 1L) {
                    firstLabel = if (firstLabel == -1) label else AMBIGUOUS
                }
                val chain = follow(id, previous, initialMaximum, firstLabel) ?: continue
                yield(chain)
            }
        }
    }

    private suspend fun SequenceScope<PartitionSequence?>.follow(
        start: Int,
        seed: Int,
        initialMaximum: Long,
        firstLabel: Int,
    ): PartitionSequence? {
        val positions = IntArrayList()
        val prefixes = IntArrayList()
        val rows = IntArrayList()
        val results = IntHashSet()
        if (initialMaximum == 1L) {
            // FlatZinc allocates a separate column for each literal occurrence.
            // A unique first maximum can supply the first slot behind a literal one.
            positions.add(firstLabel.takeIf { it >= 0 } ?: -1)
            prefixes.add(seed)
        }
        var previous = seed
        var id = start
        while (id >= 0) {
            val max = checkNotNull(maximum(id))
            if (id in claimed || max.result == seed || !results.add(max.result)) return null
            val label = otherInput(max, previous)
            positions.add(label)
            prefixes.add(max.result)
            rows.add(id)
            previous = max.result
            id = next(previous)
            if (id == AMBIGUOUS) return null
        }
        if (positions.size < 2 || (0 until positions.size).any { positions[it] in results }) return null
        val plan = classes(positions, prefixes.toIntArray(), results) ?: return null
        rows.forEach { claimed.add(it) }
        return plan
    }

    private suspend fun SequenceScope<PartitionSequence?>.next(previous: Int): Int {
        var next = -1
        for (id in occurrences[previous]) {
            if (++visits % PARTITION_SEQUENCE_BATCH == 0) yield(null)
            val max = maximum(id) ?: continue
            if (previous !in max.xs || !positive(otherInput(max, previous))) continue
            if (!boundedStep(max.result, previous)) continue
            if (next >= 0) return AMBIGUOUS
            next = id
        }
        return next
    }

    private suspend fun SequenceScope<PartitionSequence?>.boundedStep(result: Int, previous: Int): Boolean {
        val fixed = fixed(previous)
        val upper = domains?.get(result)?.max ?: problem.intDomainOrNull(result)?.max
        if (fixed != null && fixed < Long.MAX_VALUE && upper != null && upper <= fixed + 1L) return true
        for (id in occurrences[result]) {
            if (++visits % PARTITION_SEQUENCE_BATCH == 0) yield(null)
            if (!implied[id]) continue
            val row = problem.factors[id] as? Linear ?: continue
            if (!row.isPlainIntegerRow || row.op != LinearOp.LE) continue
            val constants = row.integerConstants ?: continue
            if (constants.bound == 1L && unitDifference(row.vars, constants, result, previous)) return true
            if (fixed != null && fixed < Long.MAX_VALUE && row.vars.size == 1 &&
                constants.coeff(0) == 1L && constants.bound <= fixed + 1L
            ) return true
        }
        return false
    }

    private suspend fun SequenceScope<PartitionSequence?>.classes(
        positions: IntArrayList,
        prefixes: IntArray,
        results: IntHashSet,
    ): PartitionSequence? {
        val classIds = MutableIntIntMap()
        val members = ArrayList<IntArray>()
        val positionClass = IntArray(positions.size)
        for (position in positionClass.indices) {
            if (++visits % PARTITION_SEQUENCE_BATCH == 0) yield(null)
            val label = positions[position]
            val index = classIds.getOrDefault(label, -1)
            positionClass[position] = if (index >= 0) index else members.size
            if (index >= 0) continue
            val group = IntArrayList()
            classIds.put(label, members.size)
            if (label >= 0) group.add(label)
            var offset = 0
            while (offset < group.size) {
                val current = group[offset++]
                if (current in results) return null
                for (id in occurrences[current]) {
                    if (++visits % PARTITION_SEQUENCE_BATCH == 0) yield(null)
                    val row = problem.factors[id] as? Linear ?: continue
                    if (!row.isPlainIntegerRow || row.op != LinearOp.EQ || row.vars.size != 2) continue
                    val constants = row.integerConstants ?: continue
                    val other = if (row.vars[0] == current) row.vars[1] else row.vars[0]
                    if (constants.bound == 0L && (unitDifference(row.vars, constants, current, other) ||
                            unitDifference(row.vars, constants, other, current)) &&
                        !classIds.containsKey(other)
                    ) {
                        classIds.put(other, members.size)
                        group.add(other)
                    }
                }
            }
            members.add(group.toIntArray())
        }
        return PartitionSequence(positionClass, prefixes, members, classIds)
    }

    private fun fixed(variable: Int): Long? {
        val domain = domains?.get(variable) ?: problem.intDomainOrNull(variable) ?: return null
        return domain.min.takeIf { it == domain.max }
    }

    private fun positive(variable: Int): Boolean =
        problem.intBounds.hasLower(variable) && problem.intBounds.lower(variable) >= 1L

    private fun otherInput(max: ArrayMinMax, input: Int): Int = if (max.xs[0] == input) max.xs[1] else max.xs[0]
}

internal fun unitDifference(vars: IntArray, constants: IntegerConstants, positive: Int, negative: Int): Boolean {
    if (vars.size != 2) return false
    val first = if (vars[0] == positive && vars[1] == negative) 0 else 1
    return vars[first] == positive && vars[1 - first] == negative &&
        constants.coeff(first) == 1L && constants.coeff(1 - first) == -1L
}

private const val AMBIGUOUS = -2
