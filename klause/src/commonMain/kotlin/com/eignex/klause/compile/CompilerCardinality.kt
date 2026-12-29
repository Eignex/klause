package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.model.GccExprOpt
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.util.numbers.BigFraction

internal fun Lowering.assertGccOpt(expr: GccExprOpt) {
    val terms = expr.xs.map { lift(it) }
    if (!terms.all { canMaterializeFiniteIntTerm(it) }) {
        factors += Clause(intArrayOf(reifyCounts(expr, terms)))
        return
    }
    factors += GlobalCardinality(
        xs = IntArray(terms.size) { materializeIntVar(terms[it]) },
        cover = LongArray(expr.cover.size) { expr.cover[it].toLong() },
        countLow = expr.low.toIntArray(),
        countHigh = expr.high.toIntArray(),
        closed = expr.closed,
        presents = lowerAllBool(expr.presents),
    )
}

internal fun Lowering.reifyGccOpt(expr: GccExprOpt): Int = reifyCounts(expr, expr.xs.map { lift(it) })

// Count over an open cover in both polarities. Closing it unconditionally would remove the very
// assignments that witness a coverage violation. Each distinct value contributes to the total once.
private fun Lowering.reifyCounts(expr: GccExprOpt, terms: List<IntExpr>): Int {
    val presents = lowerAllBool(expr.presents)
    val counts = expr.cover.distinct().associateWith { newIntVar(IntDomain(0L, terms.size.toLong())) }
    if (terms.all { canMaterializeFiniteIntTerm(it) }) {
        factors += GlobalCardinality(
            xs = IntArray(terms.size) { materializeIntVar(terms[it]) },
            cover = counts.keys.map { it.toLong() }.toLongArray(),
            countVars = counts.values.toIntArray(),
            presents = presents,
        )
    } else {
        for ((value, count) in counts) {
            val hits = IntArray(terms.size) { i ->
                val equal = reifyIntCompare(IntCompare(terms[i], IntCmpOp.EQ, IntLit(value)))
                if (presents.isEmpty()) equal else tseitinAnd(listOf(presents[i], equal))
            }
            factors += countBalance(intArrayOf(count), hits, terms.size)
        }
    }

    val checks = mutableListOf<Int>()
    for (i in expr.cover.indices) {
        val count = counts.getValue(expr.cover[i])
        val low = expr.low[i].toLong()
        val high = expr.high[i].toLong()
        if (low == high) {
            checks += reifySingleVar(count, 1L, LinearOp.EQ, low)
        } else {
            if (low > 0L) checks += reifySingleVar(count, 1L, LinearOp.GE, low)
            if (high < terms.size) checks += reifySingleVar(count, 1L, LinearOp.LE, high)
        }
    }
    if (expr.closed) {
        checks += reifyWith { countBalance(counts.values.toIntArray(), presents, terms.size, Lit.make(it, true)) }
    }
    return when (checks.size) {
        0 -> trueLit()
        1 -> checks.single()
        else -> tseitinAnd(checks)
    }
}

private fun countBalance(counts: IntArray, literals: IntArray, size: Int, gate: Int = Lit.NONE): Linear {
    val refs = IntArray(counts.size + literals.size) { i ->
        if (i < counts.size) Term.ofIntVar(counts[i]) else Term.ofLit(literals[i - counts.size])
    }
    return Linear.exact(
        refs,
        List(refs.size) { if (it < counts.size) BigFraction.ONE else BigFraction.MINUS_ONE },
        LinearOp.EQ,
        if (literals.isEmpty()) BigFraction.ofLong(size.toLong()) else BigFraction.ZERO,
        reification = if (gate == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT,
        activatorLit = gate,
    )
}
