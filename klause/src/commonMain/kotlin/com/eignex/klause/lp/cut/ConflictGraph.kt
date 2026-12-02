package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

// A source row witnesses every pair of distinct members without storing its edges.
internal class ConflictGraph(problem: Problem) {
    private val incidence = MutableIntObjectMap<IntArrayList>()

    init {
        for (source in problem.factors.indices) {
            val literals = conflictLiterals(problem.factors[source]) ?: continue
            for (literal in literals) {
                val sources = incidence.getOrPut(literal) { IntArrayList(1) }
                if (sources.isEmpty() || sources.last() != source) sources.add(source)
            }
        }
    }

    // First fit in term order gives each clique the same members as growing it to completion
    // before starting the next. A candidate clique must share a source with its seed.
    fun cliquePartition(literals: IntArray): IntArray {
        val cliques = arrayOfNulls<CoverClique>(literals.size)
        val seedsBySource = MutableIntObjectMap<IntArrayList>()
        val partition = IntArray(literals.size)
        var groupCount = 0
        for (position in literals.indices) {
            val literal = literals[position]
            val sources = incidence[literal]
            if (sources == null) {
                partition[position] = groupCount++
                continue
            }
            var group = groupCount
            sources.forEach { source ->
                val seeds = seedsBySource[source] ?: return@forEach
                for (i in 0 until seeds.size) {
                    val candidate = seeds[i]
                    if (candidate >= group) break
                    val clique = checkNotNull(cliques[candidate])
                    if (clique.accepts(literal, sources, position)) {
                        group = candidate
                        break
                    }
                }
            }
            partition[position] = group
            if (group == groupCount) {
                cliques[group] = CoverClique(sources)
                sources.forEach { source -> seedsBySource.getOrPut(source) { IntArrayList(1) }.add(group) }
                groupCount++
            }
            checkNotNull(cliques[group]).add(literal, sources)
        }
        return partition
    }

    private inner class CoverClique(seedSources: IntArrayList) {
        private val members = IntHashSet(1)
        private val commonSources = IntArrayList(seedSources.size).apply {
            seedSources.forEach { add(it) }
        }
        private var lastChecked = -1

        fun accepts(literal: Int, sources: IntArrayList, position: Int): Boolean {
            if (lastChecked == position) return false
            lastChecked = position
            // A repeated term can be selected with itself and must be placed in a different group.
            if (literal in members) return false
            if (sharesSource(commonSources, sources)) return true
            members.forEach { if (!sharesSource(sources, checkNotNull(incidence[it]))) return false }
            return true
        }

        fun add(literal: Int, sources: IntArrayList) {
            members.add(literal)
            var retained = 0
            commonSources.forEach { if (sources.containsSource(it)) commonSources[retained++] = it }
            commonSources.truncateTo(retained)
        }
    }
}

private fun conflictLiterals(factor: Factor): IntArray? = when (factor) {
    is Clause -> if (factor.literals.size == 2 && factor.literals.none { Lit.isPositive(it) }) {
        IntArray(2) { Lit.negate(factor.literals[it]) }
    } else {
        null
    }

    is Cardinality -> if (factor.max == 1) positiveGroup(factor.literals) else null

    is PseudoBoolean -> if (factor.op == PbOp.LE && permitsLongPseudoBoolean(factor.constants) &&
        factor.bound == 1L && factor.weights.all { it == 1L }
    ) {
        positiveGroup(factor.literals)
    } else {
        null
    }

    else -> null
}

private fun positiveGroup(literals: IntArray): IntArray? =
    literals.takeIf { it.size >= 2 && it.all(Lit::isPositive) }

private fun sharesSource(first: IntArrayList, second: IntArrayList): Boolean {
    val shorter = if (first.size <= second.size) first else second
    val longer = if (shorter === first) second else first
    shorter.forEach { if (longer.containsSource(it)) return true }
    return false
}

private fun IntArrayList.containsSource(source: Int): Boolean {
    val index = lowerBound(source)
    return index < size && this[index] == source
}
