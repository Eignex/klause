package com.eignex.klause.compile

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.mirrored
import com.eignex.klause.lowering.toWide
import com.eignex.klause.lowering.withoutZeroTerms
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.SetCard
import com.eignex.util.numbers.BigFraction

private fun Lowering.membershipLiterals(card: SetCard): IntArray {
    val ids = materializeSet(card.set).layout.indicatorBoolIds
    return IntArray(ids.size) { Lit.make(ids[it], true) }
}

// A nested arithmetic expression still needs a column for the count.
internal fun Lowering.liftSetCard(expr: SetCard): IntColumn {
    val lits = membershipLiterals(expr)
    if (lits.isEmpty()) return IntColumn(constIntVar(0L))
    val count = IntColumn(newIntVar(IntDomain(0L, lits.size.toLong())))
    postCountRow(lits, LinearOp.EQ, false, count, Lit.NONE)
    return count
}

// Null leaves the comparison to ordinary integer lowering. An assertion needs no result literal.
internal fun Lowering.lowerSetComparison(expr: IntCompare, reified: Boolean): Int? {
    val left = expr.left as? SetCard
    val card = left ?: (expr.right as? SetCard) ?: return null
    val other = if (left != null) expr.right else expr.left
    val (operation, strict) = linearComparison(expr.op)
    val op = if (left != null) operation else operation.mirrored()
    val lits = membershipLiterals(card)
    if (other is IntLit) return compareCount(lits, op, strict, other.value.toLong(), reified)
    val gate = if (reified) Lit.make(newBoolVar(), true) else Lit.NONE
    postCountRow(lits, op, strict, other, gate)
    return gate
}

private fun Lowering.compareCount(lits: IntArray, op: LinearOp, strict: Boolean, bound: Long, reified: Boolean): Int {
    val delta = if (strict) 1L else 0L
    val lo = if (op == LinearOp.LE) 0L else bound + delta
    val hi = if (op == LinearOp.GE) lits.size.toLong() else bound - delta
    if (op == LinearOp.NE) {
        val different = Lit.negate(reifyCardinality(lits, lo, hi))
        if (reified) return different
        factors += Clause(intArrayOf(different))
    } else {
        if (reified) return reifyCardinality(lits, lo, hi)
        assertCardinality(lits, lo, hi)
    }
    return Lit.NONE
}

private fun Lowering.postCountRow(lits: IntArray, op: LinearOp, strict: Boolean, other: IntExpr, gate: Int) {
    val rhs: BigFraction
    val refs: IntArray
    val coefficients: List<BigFraction>
    if (other is SetCard) {
        val right = membershipLiterals(other)
        refs = IntArray(lits.size + right.size) { i ->
            Term.ofLit(if (i < lits.size) lits[i] else right[i - lits.size])
        }
        coefficients = List(refs.size) { if (it < lits.size) BigFraction.ONE else BigFraction.MINUS_ONE }
        rhs = BigFraction.ZERO
    } else {
        val form = affine(lift(other)).withoutZeroTerms().toWide()
        val columns = form.coeffs.keys.toIntArray()
        refs = IntArray(lits.size + columns.size) { i ->
            if (i < lits.size) Term.ofLit(lits[i]) else Term.ofIntVar(columns[i - lits.size])
        }
        coefficients = List(refs.size) { i ->
            if (i < lits.size) {
                BigFraction.ONE
            } else {
                val column = columns[i - lits.size]
                BigFraction.ofInteger(form.coeffs.getValue(column)).negated()
            }
        }
        rhs = BigFraction.ofInteger(form.constant)
    }
    factors += Linear.exact(
        refs, coefficients, op, rhs, strict,
        reification = if (gate == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT,
        activatorLit = gate,
    )
}
