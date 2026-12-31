package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit

// A null target asserts membership. A selection constrains its index, so reification can use
// it only if every domain value has an entry, including when both the domain and set have holes.
@InternalKlauseApi
fun CnfLowering.postSetMembership(
    x: Int,
    domain: IntDomain,
    layout: SetLayout,
    target: Int?,
    view: (Int) -> Int,
    column: (Long, Long) -> Int,
) {
    val live = layout.within(domain)
    val size = live.size
    if (size == 0) {
        if (target == null) factors.postContradiction(newBool()) else addClause(Lit.negate(target))
        return
    }
    if (target != null && domain.spanOrNull()?.size != size) {
        val matches = IntArray(size) { i ->
            val selected = reifyLinear(intArrayOf(1), intArrayOf(x), LinearOp.EQ, live.universe[i])
            tseitinAnd(listOf(selected, Lit.make(live.indicatorBoolIds[i], true)))
        }
        reifyOrOfLits(matches, target)
        return
    }
    val first = live.universe.first()
    if (size == 1) {
        val member = Lit.make(live.indicatorBoolIds.single(), true)
        if (target == null) {
            factors.add(Linear(intArrayOf(1), intArrayOf(x), LinearOp.EQ, first))
            addClause(member)
        } else {
            postEquivalence(target, member)
        }
        return
    }
    val entries = LongArray(size) { view(Lit.make(live.indicatorBoolIds[it], true)).toLong() }
    val result = target?.let(view) ?: column(1L, 1L)
    if (live.universe.last().toLong() - first == size - 1L) {
        factors.add(Element(x, result, entries, arrIsVars = true, indexOffset = first))
    } else {
        val position = column(0L, size - 1L)
        postSetPositions(x, position, live.universe)
        factors.add(Element(position, result, entries, arrIsVars = true, indexOffset = 0))
    }
}

private fun CnfLowering.postSetPositions(x: Int, position: Int, universe: IntArray) {
    // When the two-column table cannot fit in a single array, select its first column by row.
    if (universe.size > Int.MAX_VALUE / 2) {
        factors.add(Element(position, x, LongArray(universe.size) { universe[it].toLong() }, false, 0))
        return
    }
    val tuples = LongArray(universe.size * 2)
    for (i in universe.indices) {
        tuples[i * 2] = universe[i].toLong()
        tuples[i * 2 + 1] = i.toLong()
    }
    factors.add(Table(intArrayOf(x, position), tuples))
}
