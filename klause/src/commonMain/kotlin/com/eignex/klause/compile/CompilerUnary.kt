package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.selectionBounds
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.DisjunctiveExpr
import com.eignex.klause.model.DisjunctiveExprOpt
import com.eignex.klause.model.Implies
import com.eignex.klause.model.IntExpr

internal fun Lowering.assertGuardedUnary(expr: Implies): Boolean {
    val tasks = when (val body = expr.right) {
        is DisjunctiveExpr -> unaryTasks(body.starts, body.durations, emptyList())
        is DisjunctiveExprOpt -> unaryTasks(body.starts, body.durations, body.presents)
        else -> null
    } ?: return false
    val guard = lowerToLit(expr.left)
    if (tasks.starts.size >= 2) postGuardedUnary(tasks, guard)
    return true
}

internal fun Lowering.reifyUnary(starts: List<IntExpr>, durations: List<Int>, presents: List<BoolExpr>): Int? {
    val tasks = unaryTasks(starts, durations, presents) ?: return null
    if (tasks.starts.size < 2) return trueLit()
    return witnessOverlap(tasks)
}

private class UnaryTasks(val starts: IntArray, val durations: LongArray, val presents: IntArray)

private fun Lowering.unaryTasks(
    starts: List<IntExpr>,
    durations: List<Int>,
    presents: List<BoolExpr>,
): UnaryTasks? {
    val active = durations.indices.filter { durations[it] > 0 }
    if (active.size < 2) return UnaryTasks(intArrayOf(), longArrayOf(), intArrayOf())
    val terms = active.map { lift(starts[it]) }
    if (!terms.all { canMaterializeFiniteIntTerm(it) }) return null
    return UnaryTasks(
        IntArray(active.size) { materializeIntVar(terms[it]) },
        LongArray(active.size) { durations[active[it]].toLong() },
        if (presents.isEmpty()) intArrayOf() else IntArray(active.size) { lowerToLit(presents[active[it]]) },
    )
}

private fun Lowering.postGuardedUnary(tasks: UnaryTasks, gate: Int) {
    val active = IntArray(tasks.starts.size) { i ->
        if (tasks.presents.isEmpty()) gate else tseitinAnd(listOf(gate, tasks.presents[i]))
    }
    factors += Cumulative.unary(tasks.starts, tasks.durations, active)
}

// The first position that overlaps a present predecessor is unique, even when several pairs collide.
// Position zero denotes a valid schedule. Check the whole schedule in that case and the prefix before
// the witness otherwise. Differences avoid storing a potentially overflowing end time.
private fun Lowering.witnessOverlap(tasks: UnaryTasks): Int {
    val index = newIntVar(IntDomain(0L, tasks.starts.lastIndex.toLong()))
    val gate = reifySingleVar(index, 1L, LinearOp.EQ, 0L)
    val start = newIntVar(selectionBounds(tasks.starts, intDomains))
    val duration = newIntVar(IntDomain(tasks.durations.min(), tasks.durations.max()))
    val starts = LongArray(tasks.starts.size) { tasks.starts[it].toLong() }
    factors += Element(index, start, starts, arrIsVars = true, indexOffset = 0)
    factors += Element(index, duration, tasks.durations, arrIsVars = false, indexOffset = 0)

    val active = IntArray(starts.size)
    val witnesses = IntArray(starts.size)
    witnesses[0] = gate
    for (i in starts.indices) {
        val included = when (i) {
            0 -> trueLit()
            starts.lastIndex -> gate
            else -> tseitinOr(listOf(gate, reifySingleVar(index, 1L, LinearOp.GE, i + 1L)))
        }
        active[i] = if (tasks.presents.isEmpty()) included else {
            val present = tasks.presents[i]
            if (i > 0) {
                val selected = reifySingleVar(index, 1L, LinearOp.EQ, i.toLong())
                factors += Clause(intArrayOf(Lit.negate(selected), present))
            }
            tseitinAnd(listOf(included, present))
        }
        if (i < starts.lastIndex) witnesses[i + 1] = overlaps(tasks, i, start, duration, active[i])
    }
    factors += Cumulative.unary(tasks.starts, tasks.durations, active)
    factors += Clause(witnesses)
    return gate
}

private fun Lowering.overlaps(tasks: UnaryTasks, i: Int, start: Int, duration: Int, active: Int): Int {
    val left = reifyWith {
        Linear.reified(
            Lit.make(it, true), longArrayOf(1L, -1L), intArrayOf(start, tasks.starts[i]),
            LinearOp.LE, tasks.durations[i] - 1L,
        )
    }
    val right = reifyWith {
        Linear.reified(
            Lit.make(it, true), longArrayOf(1L, -1L, -1L), intArrayOf(tasks.starts[i], start, duration),
            LinearOp.LE, -1L,
        )
    }
    return tseitinAnd(listOf(active, left, right))
}
