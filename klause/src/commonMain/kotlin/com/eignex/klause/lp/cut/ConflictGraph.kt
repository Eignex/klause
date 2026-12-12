package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanInterval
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
    fun cliquePartition(literals: IntArray): IntArray = Partition(literals.size).assign(literals)

    private inner class Partition(size: Int) {
        private val cliques = arrayOfNulls<CoverClique>(size)
        private val groupsBySeed = MutableIntObjectMap<IntArrayList>()
        private val seedsBySource = MutableIntObjectMap<IntArrayList>()
        private var groupCount = 0

        fun assign(literals: IntArray): IntArray = IntArray(literals.size) { position ->
            val literal = literals[position]
            val sources = incidence[literal] ?: return@IntArray groupCount++
            val group = firstCompatible(literal, sources, position)
            if (group == groupCount) {
                cliques[group] = CoverClique(literal, sources)
                // A repeated seed registers its source memberships once, even if it starts many cliques.
                groupsBySeed.getOrPut(literal) {
                    sources.forEach { source -> seedsBySource.getOrPut(source) { IntArrayList(1) }.add(literal) }
                    IntArrayList(1)
                }.add(group)
                groupCount++
            } else {
                checkNotNull(cliques[group]).add(literal, sources)
            }
            group
        }

        private fun firstCompatible(literal: Int, sources: IntArrayList, position: Int): Int {
            var best = groupCount
            if (groupsBySeed.size < sources.size) {
                groupsBySeed.forEach { seed, groups ->
                    if (seed != literal && groups[0] < best && sharesSource(sources, checkNotNull(incidence[seed]))) {
                        best = firstIn(groups, literal, sources, position, best)
                    }
                }
            } else {
                sources.forEach { source ->
                    val seeds = seedsBySource[source] ?: return@forEach
                    for (i in 0 until seeds.size) {
                        val seed = seeds[i]
                        val groups = checkNotNull(groupsBySeed[seed])
                        if (groups[0] >= best) break
                        if (seed != literal) best = firstIn(groups, literal, sources, position, best)
                    }
                }
            }
            return best
        }

        private fun firstIn(groups: IntArrayList, literal: Int, sources: IntArrayList, position: Int, best: Int): Int {
            for (i in 0 until groups.size) {
                val group = groups[i]
                if (group >= best) break
                if (checkNotNull(cliques[group]).accepts(literal, sources, position)) return group
            }
            return best
        }
    }

    private inner class CoverClique(seed: Int, sources: IntArrayList) {
        private val members = IntHashSet(1).apply { add(seed) }
        private var fewestSources = sources
        private var commonSource = sources[0]
        private var lastChecked = -1

        fun accepts(literal: Int, sources: IntArrayList, position: Int): Boolean {
            if (lastChecked == position) return false
            lastChecked = position
            // A repeated term can be selected with itself and must be placed in a different group.
            if (literal in members) return false
            if (commonSource != NO_SOURCE && sources.containsSource(commonSource)) return true
            members.forEach { if (!sharesSource(sources, checkNotNull(incidence[it]))) return false }
            return true
        }

        fun add(literal: Int, sources: IntArrayList) {
            if (sources.size < fewestSources.size) fewestSources = sources
            if (commonSource != NO_SOURCE && !sources.containsSource(commonSource)) {
                commonSource = replacementSource(sources)
            }
            members.add(literal)
        }

        // If the intersection is empty, it stays empty as more members join the clique.
        private fun replacementSource(sources: IntArrayList): Int {
            fewestSources.forEach { source ->
                if (sources.containsSource(source) && allMembersIn(source)) return source
            }
            return NO_SOURCE
        }

        private fun allMembersIn(source: Int): Boolean {
            members.forEach { if (!checkNotNull(incidence[it]).containsSource(source)) return false }
            return true
        }
    }
}

private const val NO_SOURCE = -1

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

    is PseudoBooleanInterval -> conflictLiterals(factor.upperSide)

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
