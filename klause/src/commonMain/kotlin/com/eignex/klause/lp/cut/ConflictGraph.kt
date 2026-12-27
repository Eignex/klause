package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.statesBinary
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

// A source row witnesses every pair of distinct members without storing its edges.
// Supports signed Boolean literals (`>= 0`) and signed binary integer keys (`< 0`, via `intLiteralKey`).
internal class ConflictGraph(problem: Problem, private val work: KnapsackCoverWork? = null) {
    private val incidence = MutableIntObjectMap<IntArrayList>()

    init {
        for (source in problem.factors.indices) {
            work?.visit()
            val factor = problem.factors[source]
            addConflictGroups(problem, factor, source, work) { id, members ->
                work?.visit(members.size)
                for (member in members) {
                    val sources = incidence.getOrPut(member) { IntArrayList(1) }
                    if (sources.isEmpty() || sources.last() != id) sources.add(id)
                }
            }
        }
    }

    // First fit in term order gives each clique the same members as growing it to completion
    // before starting the next. A candidate clique must share a source with its seed.
    fun cliquePartition(literals: IntArray): IntArray = Partition(literals.size).assign(literals)

    companion object {
        // Negative key space disjoint from Boolean `Lit` (`>= 0`) for binary integer variables `(v, complemented)`.
        fun intLiteralKey(variable: Int, complemented: Boolean): Int = -(2 * variable + (if (complemented) 2 else 1))
    }

    private inner class Partition(size: Int) {
        private val cliques = arrayOfNulls<CoverClique>(size)
        private val groupsBySeed = MutableIntObjectMap<IntArrayList>()
        private val seedsBySource = MutableIntObjectMap<IntArrayList>()
        private var groupCount = 0

        fun assign(literals: IntArray): IntArray = IntArray(literals.size) { position ->
            work?.visit()
            val literal = literals[position]
            val sources = incidence[literal] ?: return@IntArray groupCount++
            val group = firstCompatible(literal, sources, position)
            if (group == groupCount) {
                cliques[group] = CoverClique(literal, sources)
                // A repeated seed registers its source memberships once, even if it starts many cliques.
                groupsBySeed.getOrPut(literal) {
                    work?.visit(sources.size)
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
                    work?.visit()
                    if (seed != literal && groups[0] < best &&
                        sharesSource(sources, checkNotNull(incidence[seed]), work)
                    ) {
                        best = firstIn(groups, literal, sources, position, best)
                    }
                }
            } else {
                sources.forEach { source ->
                    work?.visit()
                    val seeds = seedsBySource[source] ?: return@forEach
                    for (i in 0 until seeds.size) {
                        work?.visit()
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
                work?.visit()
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
            members.forEach { if (!sharesSource(sources, checkNotNull(incidence[it]), work)) return false }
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
                work?.visit()
                if (sources.containsSource(source) && allMembersIn(source)) return source
            }
            return NO_SOURCE
        }

        private fun allMembersIn(source: Int): Boolean {
            members.forEach {
                work?.visit()
                if (!checkNotNull(incidence[it]).containsSource(source)) return false
            }
            return true
        }
    }
}

private const val NO_SOURCE = -1

private inline fun addConflictGroups(
    problem: Problem,
    factor: Factor,
    source: Int,
    work: KnapsackCoverWork?,
    emit: (sourceId: Int, members: IntArray) -> Unit,
) {
    val baseId = source * 2
    when (factor) {
        is Clause -> if (factor.literals.size == 2) {
            emit(baseId, IntArray(2) { Lit.negate(factor.literals[it]) })
        }

        is Cardinality -> if (factor.max == 1 && factor.literals.size >= 2) {
            emit(baseId, factor.literals)
        }

        is PseudoBoolean -> if (permitsLongPseudoBoolean(factor.constants) && factor.literals.size >= 2) {
            if (factor.op != PbOp.GE) {
                unitPbAtMostOne(factor, flip = false, work)?.let { emit(baseId, it) }
            }
            if (factor.op != PbOp.LE) {
                unitPbAtMostOne(factor, flip = true, work)?.let { emit(baseId + 1, it) }
            }
        }

        is Linear -> if (factor.isPlainIntegerRow && factor.vars.size >= 2) {
            val row = factor.integerConstants ?: return
            if (factor.op == LinearOp.LE || factor.op == LinearOp.EQ) {
                unitLinearAtMostOne(problem, factor.vars, row.bound, flip = false, work) { row.coeff(it) }
                    ?.let { emit(baseId, it) }
            }
            if (factor.op == LinearOp.GE || factor.op == LinearOp.EQ) {
                unitLinearAtMostOne(problem, factor.vars, row.bound, flip = true, work) { row.coeff(it) }
                    ?.let { emit(baseId + 1, it) }
            }
        }

        else -> Unit
    }
}

private fun unitPbAtMostOne(factor: PseudoBoolean, flip: Boolean, work: KnapsackCoverWork?): IntArray? {
    work?.visit(factor.literals.size)
    val expected = if (flip) -1L else 1L
    var complemented = 0L
    for (i in factor.literals.indices) {
        when (factor.weights[i]) {
            expected -> Unit
            -expected -> complemented++
            else -> return null
        }
    }
    val effectiveBound = if (flip) {
        if (factor.bound == Long.MIN_VALUE) return null else -factor.bound
    } else {
        factor.bound
    }
    if (effectiveBound + complemented != 1L) return null
    if (complemented == 0L) return factor.literals
    return IntArray(factor.literals.size) { i ->
        val lit = factor.literals[i]
        if (factor.weights[i] == expected) lit else Lit.negate(lit)
    }
}

@Suppress("LongParameterList")
private inline fun unitLinearAtMostOne(
    problem: Problem,
    vars: IntArray,
    rawBound: Long,
    flip: Boolean,
    work: KnapsackCoverWork?,
    coeffOf: (Int) -> Long,
): IntArray? {
    work?.visit(vars.size)
    val expected = if (flip) -1L else 1L
    var complemented = 0L
    for (i in vars.indices) {
        if (!problem.statesBinary(vars[i])) return null
        when (coeffOf(i)) {
            expected -> Unit
            -expected -> complemented++
            else -> return null
        }
    }
    val effectiveBound = if (flip) {
        if (rawBound == Long.MIN_VALUE) return null else -rawBound
    } else {
        rawBound
    }
    if (effectiveBound + complemented != 1L) return null
    return IntArray(vars.size) { i ->
        ConflictGraph.intLiteralKey(vars[i], complemented = coeffOf(i) != expected)
    }
}

private fun sharesSource(first: IntArrayList, second: IntArrayList, work: KnapsackCoverWork?): Boolean {
    val shorter = if (first.size <= second.size) first else second
    val longer = if (shorter === first) second else first
    val cost = searchCost(longer.size)
    shorter.forEach {
        work?.visit(cost)
        if (longer.containsSource(it)) return true
    }
    return false
}

private fun IntArrayList.containsSource(source: Int): Boolean {
    val index = lowerBound(source)
    return index < size && this[index] == source
}
