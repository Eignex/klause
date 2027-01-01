package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.global.boundsRangeFits
import com.eignex.klause.factor.global.runBoundsSweeps
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationWork
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.longAt
import com.eignex.klause.propagation.putLong
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

// Two O(n log n) sweeps (the second over negated bounds) push bounds to Hall interval edges with
// union-find chains over the sorted endpoints.
//
// López-Ortiz, Quimper, Tromp, van Beek, "A fast and simple algorithm for bounds consistency of the
// alldifferent constraint", IJCAI 2003, https://mlanthology.org/ijcai/2003/lopezortiz2003ijcai-fast
@InternalKlauseApi
fun boundsAllDifferentFilter(
    state: PropagationState,
    vars: IntArray,
    premises: IntArray = emptyIntArray(),
    tag: Int = 0,
): AllDifferentConflict? {
    val n = vars.size
    if (n < 2) return null

    val lo = LongArray(n) { state.intDomains[vars[it]].min }
    val hi = LongArray(n) { state.intDomains[vars[it]].max }
    if (!boundsRangeFits(lo, hi)) return filterFixedDistinctness(state, vars, LongHashSet(), premises)
    val newLo = lo.copyOf()
    val newHi = hi.copyOf()

    val conflict = runBoundsSweeps(lo, hi, newLo, newHi, vars, state.finiteWork::check)
    if (conflict != null) return AllDifferentConflict.Hall(conflict)

    for (i in 0 until n) {
        state.finiteWork.check()
        if (newLo[i] > lo[i]) {
            val ant = boundsReason(state, tag, vars[i], true, newLo[i], premises)
            if (!state.tightenIntMin(vars[i], newLo[i], ant)) {
                return AllDifferentConflict.BoundsTighten(vars, vars[i], lower = true, bound = newLo[i])
            }
        }
        if (newHi[i] < hi[i]) {
            val ant = boundsReason(state, tag, vars[i], false, newHi[i], premises)
            if (!state.tightenIntMax(vars[i], newHi[i], ant)) {
                return AllDifferentConflict.BoundsTighten(vars, vars[i], lower = false, bound = newHi[i])
            }
        }
    }
    return null
}

internal fun filterFixedDistinctness(
    state: PropagationState,
    vars: IntArray,
    exceptValues: LongHashSet,
    premises: IntArray,
): AllDifferentConflict? {
    val fixed = MutableLongIntMap()
    for (variable in vars) {
        val domain = state.intDomains[variable]
        if (domain.min != domain.max || domain.min in exceptValues) continue
        val previous = fixed.getOrDefault(domain.min, -1)
        if (previous >= 0) return AllDifferentConflict.Hall(intArrayOf(previous, variable))
        fixed.put(domain.min, variable)
    }
    for (variable in vars) {
        val domain = state.intDomains[variable]
        var failure: IntArray? = null
        fixed.forEach { value, owner ->
            if (failure == null && owner != variable && value in domain &&
                !state.excludeIntValue(variable, value, hallReason(state, intArrayOf(owner), premises))
            ) {
                failure = intArrayOf(owner, variable)
            }
        }
        if (failure != null) return AllDifferentConflict.Hall(failure)
    }
    return null
}

private fun boundsHallPayload(tag: Int, x: Int, lower: Boolean, bound: Long, premises: IntArray): IntArray {
    val head = intArrayOf(BOUNDS_HALL, tag, x, if (lower) 1 else 0, 0, 0)
    putLong(head, 4, bound)
    return if (premises.isEmpty()) head else head + premises
}

// A lazy reason explainBoundsHall later builds from the crossed Hall interval; without the undo log nothing
// reads reasons and the presence premises stand in.
private fun boundsReason(
    state: PropagationState,
    tag: Int,
    x: Int,
    lower: Boolean,
    bound: Long,
    premises: IntArray,
): IntArray? = state.deductionReason(
    payload = { boundsHallPayload(tag, x, lower, bound, premises) },
    eager = { premises },
)

// Explains a conflict where a Hall-implied bound tightening emptied a variable's domain: combine the
// Hall interval proving `x >= bound` (or `x <= bound`) with `x`'s opposing bound that holds now.
internal fun boundsConflictReason(
    state: PropagationState,
    conflict: AllDifferentConflict.BoundsTighten,
    premises: IntArray,
): IntArray? {
    val now = state.undo.size
    val level = state.currentLevel
    val payload = boundsHallPayload(
        tag = 0,
        x = conflict.variable,
        lower = conflict.lower,
        bound = conflict.bound,
        premises = premises,
    )
    val base = explainBoundsHall(state, conflict.vars, { true }, payload, now, level)
    val reason = ReasonLiterals()
    for (lit in base) reason.add(lit)
    val opposing = if (conflict.lower) {
        state.boundLiteral(conflict.variable, false, conflict.bound - 1L, now, level)
    } else {
        state.boundLiteral(conflict.variable, true, conflict.bound + 1L, now, level)
    }
    reason.add(opposing)
    val literals = reason.literals()
    return if (literals.isEmpty() && level == 0) null else literals
}

// Marks a lazy bounds-Hall reason; its second entry tags the filtered variable array.
@InternalKlauseApi
const val BOUNDS_HALL = -10

// A Hall interval the bound crossed, as it stood at atTrail: the other variables confined to it fill it, so
// the moved variable, which started inside, lies past it.
@InternalKlauseApi
fun explainBoundsHall(
    state: PropagationState,
    vars: IntArray,
    present: (Int) -> Boolean,
    payload: IntArray,
    atTrail: Int,
    atLevel: Int,
): IntArray {
    val x = payload[2]
    val lower = payload[3] == 1
    val bound = longAt(payload, 4)
    if (if (lower) bound == Long.MIN_VALUE else bound == Long.MAX_VALUE) {
        return fallbackBoundsReason(state, vars, present, payload, atTrail, atLevel)
    }
    val fixedEdge = if (lower) bound - 1 else bound + 1
    val own = state.domainAt(x, atTrail)
    val ownEdge = if (lower) own.min else own.max
    val n = vars.size
    val eligibleVars = IntArray(n)
    val eligibleEdge = LongArray(n)
    var eligibleCount = 0
    for (i in 0 until n) {
        state.finiteWork.check()
        val v = vars[i]
        if (v == x || !present(i)) continue
        val d = state.domainAt(v, atTrail)
        if (if (lower) d.max <= fixedEdge else d.min >= fixedEdge) {
            eligibleVars[eligibleCount] = v
            eligibleEdge[eligibleCount] = if (lower) d.min else d.max
            eligibleCount++
        }
    }
    val chosenEdge = findHallEdge(eligibleEdge, eligibleCount, lower, fixedEdge, ownEdge, state.finiteWork)
        ?: return fallbackBoundsReason(state, vars, present, payload, atTrail, atLevel)
    val a = if (lower) chosenEdge else fixedEdge
    val b = if (lower) fixedEdge else chosenEdge
    val reason = ReasonLiterals()
    for (k in 0 until eligibleCount) {
        state.finiteWork.check()
        if (if (lower) eligibleEdge[k] >= a else eligibleEdge[k] <= b) {
            val v = eligibleVars[k]
            reason.add(state.boundLiteral(v, true, a, atTrail, atLevel))
            reason.add(state.boundLiteral(v, false, b, atTrail, atLevel))
        }
    }
    reason.add(state.boundLiteral(x, lower, if (lower) a else b, atTrail, atLevel))
    for (i in 6 until payload.size) reason.add(payload[i])
    return reason.literals()
}

// The bound came from a Hall interval when it was moved, so one is normally found above; if not, every
// present variable's bounds still imply it.
private fun fallbackBoundsReason(
    state: PropagationState,
    vars: IntArray,
    present: (Int) -> Boolean,
    payload: IntArray,
    atTrail: Int,
    atLevel: Int,
): IntArray {
    val out = IntArrayList()
    for (i in vars.indices) {
        if (!present(i)) continue
        val v = vars[i]
        state.finiteWork.check()
        val d = state.domainAt(v, atTrail)
        val bl = state.boundLiteral(v, true, d.min, atTrail, atLevel)
        if (bl != Lit.NONE) out.add(bl)
        val bu = state.boundLiteral(v, false, d.max, atTrail, atLevel)
        if (bu != Lit.NONE) out.add(bu)
    }
    for (i in 6 until payload.size) out.add(payload[i])
    return out.toIntArray()
}

// A lower bound moved to `bound` crossed an interval ending at `fixedEdge = bound - 1` that began at or below
// `ownEdge`; an upper bound mirrors it. Sweep eligible endpoints in one pass to find the narrowest interval
// whose confined variables fill it.
private fun findHallEdge(
    eligibleEdge: LongArray,
    eligibleCount: Int,
    lower: Boolean,
    fixedEdge: Long,
    ownEdge: Long,
    finiteWork: FinitePropagationWork,
): Long? {
    if (eligibleCount == 0) return null
    val order = argsortBy(eligibleCount) { l, r ->
        if (lower) eligibleEdge[r].compareTo(eligibleEdge[l]) else eligibleEdge[l].compareTo(eligibleEdge[r])
    }
    var idx = 0
    var checkedOwn = false
    while (idx < eligibleCount) {
        finiteWork.check()
        val edge = eligibleEdge[order[idx]]
        if (!checkedOwn && (if (lower) edge < ownEdge else edge > ownEdge)) {
            checkedOwn = true
            val ownFills = if (lower) fillsSpan(idx, ownEdge, fixedEdge) else fillsSpan(idx, fixedEdge, ownEdge)
            if (ownFills) return ownEdge
        }
        if (edge == ownEdge) checkedOwn = true
        while (idx < eligibleCount && eligibleEdge[order[idx]] == edge) {
            finiteWork.check()
            idx++
        }
        val a = if (lower) edge else fixedEdge
        val b = if (lower) fixedEdge else edge
        if ((if (lower) edge <= ownEdge else edge >= ownEdge) && fillsSpan(idx, a, b)) return edge
    }
    if (!checkedOwn) {
        val ownFills = if (lower) {
            fillsSpan(eligibleCount, ownEdge, fixedEdge)
        } else {
            fillsSpan(eligibleCount, fixedEdge, ownEdge)
        }
        if (ownFills) return ownEdge
    }
    return null
}

private fun fillsSpan(count: Int, lo: Long, hi: Long): Boolean {
    if (count <= 0 || lo > hi) return false
    if (lo < 0L && hi > Long.MAX_VALUE + lo) return false
    return count.toLong() - 1L >= hi - lo
}
