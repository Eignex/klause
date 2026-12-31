package com.eignex.klause.compile

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.ALL_DIFFERENT_WITNESS_MIN_ARITY
import com.eignex.klause.lowering.allDifferentWindowSize
import com.eignex.klause.lowering.linearDomain
import com.eignex.klause.lowering.reifyAllDifferentWitness
import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.DisjunctiveExpr
import com.eignex.klause.model.DisjunctiveExprOpt
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.Not
import com.eignex.klause.model.Or

internal fun Lowering.reifyAllDifferent(terms: List<IntExpr>, presents: List<BoolExpr>? = null): Int {
    val presentLits = presents?.let(::lowerAllBool)
    witnessAllDifferent(terms, presentLits)?.let { return it }
    if (presents == null && terms.any { it !is IntColumn }) {
        return reifyWith { AllDifferent(distinctOperands(terms), it) }
    }
    val pairs = mutableListOf<BoolExpr>()
    for (i in terms.indices) {
        for (j in i + 1 until terms.size) {
            val distinct = IntCompare(terms[i], IntCmpOp.NE, terms[j])
            pairs += if (presents == null) distinct else Or(listOf(Not(presents[i]), Not(presents[j]), distinct))
        }
    }
    return tseitinAnd(pairs)
}

private fun Lowering.witnessAllDifferent(terms: List<IntExpr>, presentLits: IntArray?): Int? {
    val n = terms.size
    if (n < ALL_DIFFERENT_WITNESS_MIN_ARITY) return null
    var lo = Long.MAX_VALUE
    var hi = Long.MIN_VALUE
    for (term in terms) {
        val domain = if (term is IntColumn) {
            if (problemBuilder.isOpen(term.id)) return null
            intDomains[term.id]
        } else {
            if (presentLits == null) return null
            val form = affine(term).withoutZeroTerms()
            if (form.coeffs.keys.any(problemBuilder::isOpen)) return null
            linearDomain(form, intDomains) ?: return null
        }
        lo = minOf(lo, domain.min)
        hi = maxOf(hi, domain.max)
        // Each absent position takes a unique IntLit in [hi + 1, hi + n].
        if (presentLits != null && (lo < Int.MIN_VALUE || hi > Int.MAX_VALUE - n.toLong())) return null
    }
    val top = if (presentLits == null) hi else hi + n
    val size = allDifferentWindowSize(lo, top) ?: return null
    // Matching needs distinct columns. Optional operands get fresh ones for their sentinels.
    val ids = if (presentLits == null) {
        distinctColumnIdsOrNull(terms) ?: return null
    } else {
        IntArray(n) { i -> presenceSubstituted(terms[i], presentLits[i], lo, top, (hi + 1 + i).toInt()) }
    }
    return reifyAllDifferentWitness(ids, lo, size) { min, max -> newIntVar(IntDomain(min, max)) }
}

// Both directions are pinned: a free absent case would let two absent positions fake a duplicate.
private fun Lowering.presenceSubstituted(
    term: IntExpr,
    presentLit: Int,
    windowLo: Long,
    windowHi: Long,
    sentinel: Int,
): Int {
    val column = newIntVar(IntDomain(windowLo, windowHi))
    val ref = IntColumn(column)
    val isTerm = reifyIntCompare(IntCompare(ref, IntCmpOp.EQ, term))
    val isSentinel = reifyIntCompare(IntCompare(ref, IntCmpOp.EQ, IntLit(sentinel)))
    factors += Clause(intArrayOf(Lit.negate(presentLit), isTerm))
    factors += Clause(intArrayOf(presentLit, isSentinel))
    return column
}

internal fun Lowering.reifyDisjunctive(expr: DisjunctiveExpr): Int =
    reifyUnary(expr.starts, expr.durations, emptyList())
        ?: reifyPairwiseNoOverlap(expr.starts, expr.durations) { _, _, noOverlap -> noOverlap }

internal fun Lowering.reifyDisjunctiveOpt(expr: DisjunctiveExprOpt): Int =
    reifyUnary(expr.starts, expr.durations, expr.presents)
        ?: reifyPairwiseNoOverlap(expr.starts, expr.durations) { i, j, noOverlap ->
            Or(listOf(Not(expr.presents[i]), Not(expr.presents[j]), noOverlap))
        }

private inline fun Lowering.reifyPairwiseNoOverlap(
    starts: List<IntExpr>,
    durations: List<Int>,
    piece: (Int, Int, BoolExpr) -> BoolExpr,
): Int {
    val pieces = mutableListOf<BoolExpr>()
    for (i in starts.indices) {
        for (j in i + 1 until starts.size) {
            val di = durations[i]
            val dj = durations[j]
            if (di == 0 || dj == 0) continue
            pieces += piece(i, j, pairwiseNoOverlap(starts[i], di, starts[j], dj))
        }
    }
    return if (pieces.isEmpty()) trueLit() else tseitinAnd(pieces)
}

private fun pairwiseNoOverlap(si: IntExpr, di: Int, sj: IntExpr, dj: Int): BoolExpr = Or(
    listOf(
        IntCompare(IntSum(listOf(si, IntLit(di))), IntCmpOp.LE, sj),
        IntCompare(IntSum(listOf(sj, IntLit(dj))), IntCmpOp.LE, si),
    ),
)
