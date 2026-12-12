package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.bool.PseudoBooleanInterval
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

// An edge is witnessed by a source row containing both literals. Incidence keeps wide at-most-ones
// linear in storage. The full source row is retained even when only part of it has positive LP weight.
internal class SignedConflictGraph(
    problem: Problem,
    private val work: CliqueSeparationWork,
    hasWeight: (Int) -> Boolean,
) {
    internal class Group(val source: IntArray, val members: IntArray)

    private class Incidence {
        val groups = IntArrayList(1)
        var visits = 0L
    }

    private val incidence = MutableIntObjectMap<Incidence>()
    private val groups = ArrayList<Group>()
    val groupCount: Int get() = groups.size

    init {
        for (factor in problem.factors) {
            work.visit()
            when (factor) {
                is Clause -> if (factor.literals.size == 2) {
                    add(IntArray(2) { Lit.negate(factor.literals[it]) }, hasWeight)
                }

                is Cardinality -> if (factor.max == 1) add(factor.literals, hasWeight)

                is PseudoBoolean -> {
                    if (factor.op != PbOp.GE) unitAtMostOne(factor, upper = true)?.let { add(it, hasWeight) }
                    if (factor.op != PbOp.LE) unitAtMostOne(factor, upper = false)?.let { add(it, hasWeight) }
                }

                is PseudoBooleanInterval -> {
                    unitAtMostOne(factor.upperSide, upper = true)?.let { add(it, hasWeight) }
                    unitAtMostOne(factor.lowerSide, upper = false)?.let { add(it, hasWeight) }
                }
            }
        }
    }

    fun group(id: Int): Group = groups[id]

    fun sharedLiterals(): IntArray {
        val result = IntArrayList()
        incidence.forEach { literal, entry ->
            work.visit()
            if (entry.groups.size > 1) result.add(literal)
        }
        return result.toIntArray()
    }

    fun candidates(base: IntArray, seed: Int): IntArray {
        val pivot = leastIncident(base)
        val incident = checkNotNull(incidence[pivot])
        if (incident.groups.size == 1) return IntArray(0)
        val candidates = IntHashSet()
        for (i in 0 until incident.groups.size) {
            work.visit()
            val group = incident.groups[i]
            if (group == seed) continue
            for (literal in groups[group].members) {
                work.visit()
                candidates.add(literal)
            }
        }
        for (literal in base) {
            work.visit()
            candidates.remove(literal)
        }
        return candidates.toIntArray()
    }

    // Both incidence lists are in source order. Search from the shorter one so an edge at a hub
    // does not have to walk the hub's entire list to find its witness.
    fun edgeSource(a: Int, b: Int, retained: IntHashSet, pending: IntHashSet): Int {
        val left = checkNotNull(incidence[a]).groups
        val right = checkNotNull(incidence[b]).groups
        val shorter = if (left.size <= right.size) left else right
        val longer = if (shorter === left) right else left
        var best = NO_EDGE
        for (i in 0 until shorter.size) {
            work.visit(searchCost(longer.size))
            val group = shorter[i]
            if (!containsGroup(longer, group)) continue
            if (group in retained || group in pending) return group
            if (best == NO_EDGE || groups[group].source.size < groups[best].source.size) best = group
        }
        return best
    }

    fun containsClique(members: IntArray): Boolean {
        val incident = checkNotNull(incidence[leastIncident(members)]).groups
        for (i in 0 until incident.size) {
            work.visit()
            val group = incident[i]
            if (groups[group].members.size < members.size) continue
            if (members.all { literal ->
                    val list = checkNotNull(incidence[literal]).groups
                    work.visit(searchCost(list.size))
                    containsGroup(list, group)
                }
            ) {
                return true
            }
        }
        return false
    }

    private fun leastIncident(members: IntArray): Int {
        var pivot = members.first()
        var visits = Long.MAX_VALUE
        for (literal in members) {
            work.visit()
            val incidenceVisits = checkNotNull(incidence[literal]).visits
            if (incidenceVisits < visits) {
                pivot = literal
                visits = incidenceVisits
            }
        }
        return pivot
    }

    private fun add(source: IntArray, hasWeight: (Int) -> Boolean) {
        if (source.size < 2) return
        val seen = IntHashSet()
        val active = IntArrayList()
        for (literal in source) {
            work.visit()
            if (hasWeight(literal) && seen.add(literal)) active.add(literal)
        }
        if (active.size < 2) return
        val id = groups.size
        for (i in 0 until active.size) {
            work.visit()
            val literal = active[i]
            val entry = incidence.getOrPut(literal) { Incidence() }
            entry.groups.add(id)
            entry.visits += active.size
        }
        groups.add(Group(source, active.toIntArray()))
    }

    private fun unitAtMostOne(factor: PseudoBoolean, upper: Boolean): IntArray? {
        val constants = factor.integerConstants ?: return null
        val expected = if (upper) 1L else -1L
        var complemented = 0
        for (i in factor.literals.indices) {
            work.visit()
            when (constants.coeff(i)) {
                expected -> Unit
                -expected -> complemented++
                else -> return null
            }
        }
        // Negating a unit term adds its complemented literal and subtracts one from the activity.
        val bound = (1L - complemented) * expected
        if (constants.bound != bound) return null
        if (complemented == 0) return factor.literals
        work.visit(factor.literals.size)
        return IntArray(factor.literals.size) {
            val literal = factor.literals[it]
            if (constants.coeff(it) == expected) literal else Lit.negate(literal)
        }
    }

    private fun containsGroup(list: IntArrayList, group: Int): Boolean {
        val index = list.lowerBound(group)
        return index < list.size && list[index] == group
    }

    companion object {
        const val NO_EDGE = -1
    }
}

internal fun searchCost(size: Int): Int = Int.SIZE_BITS - size.countLeadingZeroBits() + 1
