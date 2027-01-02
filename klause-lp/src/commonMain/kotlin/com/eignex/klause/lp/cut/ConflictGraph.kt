package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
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
@InternalKlauseApi
class ConflictGraph(problem: Problem, private val work: SeparationWork? = null) {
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

    @InternalKlauseApi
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
            if (commonSource != NO_SOURCE && sources.containsSorted(commonSource)) return true
            members.forEach { if (!sharesSource(sources, checkNotNull(incidence[it]), work)) return false }
            return true
        }

        fun add(literal: Int, sources: IntArrayList) {
            if (sources.size < fewestSources.size) fewestSources = sources
            if (commonSource != NO_SOURCE && !sources.containsSorted(commonSource)) {
                commonSource = replacementSource(sources)
            }
            members.add(literal)
        }

        // If the intersection is empty, it stays empty as more members join the clique.
        private fun replacementSource(sources: IntArrayList): Int {
            fewestSources.forEach { source ->
                work?.visit()
                if (sources.containsSorted(source) && allMembersIn(source)) return source
            }
            return NO_SOURCE
        }

        private fun allMembersIn(source: Int): Boolean {
            members.forEach {
                work?.visit()
                if (!checkNotNull(incidence[it]).containsSorted(source)) return false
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
    work: SeparationWork?,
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

        is PseudoBoolean -> {
            if (factor.literals.size < 2) return
            if (!permitsLongPseudoBoolean(factor.constants) { work?.visit(it) }) return
            for (flip in listOf(false, true)) {
                if (factor.op == (if (flip) PbOp.LE else PbOp.GE)) continue
                val literals = factor.literals
                unitAtMostOne(literals.size, factor.bound, flip, work, { factor.weights[it] }) { i, complemented ->
                    if (complemented) Lit.negate(literals[i]) else literals[i]
                }?.let { emit(if (flip) baseId + 1 else baseId, it) }
            }
        }

        is Linear -> if (factor.isPlainIntegerRow && factor.vars.size >= 2 && factor.op != LinearOp.NE) {
            val row = factor.integerConstants ?: return
            val vars = factor.vars
            for (flip in listOf(false, true)) {
                if (factor.op == (if (flip) LinearOp.LE else LinearOp.GE)) continue
                unitAtMostOne(
                    vars.size, row.bound, flip, work,
                    coeffOf = { if (problem.statesBinary(vars[it])) row.coeff(it) else 0L },
                ) { i, complemented -> ConflictGraph.intLiteralKey(vars[i], complemented) }
                    ?.let { emit(if (flip) baseId + 1 else baseId, it) }
            }
        }

        else -> Unit
    }
}

// The members of the at-most-one that a `<=` row over unit coefficients states, or a `>=` row when `flip`; null when
// it states none.
@Suppress("LongParameterList")
private inline fun unitAtMostOne(
    size: Int,
    bound: Long,
    flip: Boolean,
    work: SeparationWork?,
    coeffOf: (Int) -> Long,
    member: (index: Int, complemented: Boolean) -> Int,
): IntArray? {
    work?.visit(size)
    val expected = if (flip) -1L else 1L
    var complemented = 0L
    for (i in 0 until size) {
        when (coeffOf(i)) {
            expected -> Unit
            -expected -> complemented++
            else -> return null
        }
    }
    if (flip && bound == Long.MIN_VALUE) return null
    if ((if (flip) -bound else bound) + complemented != 1L) return null
    return IntArray(size) { member(it, coeffOf(it) != expected) }
}

private fun sharesSource(first: IntArrayList, second: IntArrayList, work: SeparationWork?): Boolean {
    val shorter = if (first.size <= second.size) first else second
    val longer = if (shorter === first) second else first
    val cost = searchCost(longer.size)
    shorter.forEach {
        work?.visit(cost)
        if (longer.containsSorted(it)) return true
    }
    return false
}

@InternalKlauseApi
fun IntArrayList.containsSorted(value: Int): Boolean {
    val index = lowerBound(value)
    return index < size && this[index] == value
}
