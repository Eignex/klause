package com.eignex.klause.schema

import com.eignex.klause.model.BoolExpr
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntDiv
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntMod
import com.eignex.klause.model.IntMul
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.IntTerm

/** `this + other`. */
operator fun IntTerm.plus(other: IntTerm): IntExpr = flattenSum(this.toIntExpr(), other.toIntExpr())

/** `this + c`. */
operator fun IntTerm.plus(c: Int): IntExpr = flattenSum(this.toIntExpr(), IntLit(c))

/** `this + t`. */
operator fun Int.plus(t: IntTerm): IntExpr = flattenSum(IntLit(this), t.toIntExpr())

/** `this - other`. */
operator fun IntTerm.minus(other: IntTerm): IntExpr = flattenSum(this.toIntExpr(), negate(other.toIntExpr()))

/** `this - c`. */
operator fun IntTerm.minus(c: Int): IntExpr = flattenSum(this.toIntExpr(), negate(IntLit(c)))

/** `this - t`. */
operator fun Int.minus(t: IntTerm): IntExpr = flattenSum(IntLit(this), negate(t.toIntExpr()))

/** `-this`. */
operator fun IntTerm.unaryMinus(): IntExpr = negate(this.toIntExpr())

/** `c · this`. */
operator fun IntTerm.times(c: Int): IntExpr = scale(c, this.toIntExpr())

/** `this · t`. */
operator fun Int.times(t: IntTerm): IntExpr = scale(this, t.toIntExpr())

/** `this · other` — folds to a scale when either side is a constant, else a non-linear [IntMul]. */
operator fun IntTerm.times(other: IntTerm): IntExpr {
    val l = this.toIntExpr()
    val r = other.toIntExpr()
    if (l is IntLit) return scale(l.value, r)
    if (r is IntLit) return scale(r.value, l)
    return IntMul(l, r)
}

/** Integer (truncating) division `this / other`. */
operator fun IntTerm.div(other: IntTerm): IntExpr = IntDiv(toIntExpr(), other.toIntExpr())

/** Integer (truncating) division `this / c`. */
operator fun IntTerm.div(c: Int): IntExpr = IntDiv(toIntExpr(), IntLit(c))

/** Integer (truncating) division `this / t`. */
operator fun Int.div(t: IntTerm): IntExpr = IntDiv(IntLit(this), t.toIntExpr())

/** Integer remainder `this % other`. */
operator fun IntTerm.rem(other: IntTerm): IntExpr = IntMod(toIntExpr(), other.toIntExpr())

/** Integer remainder `this % c`. */
operator fun IntTerm.rem(c: Int): IntExpr = IntMod(toIntExpr(), IntLit(c))

/** Integer remainder `this % t`. */
operator fun Int.rem(t: IntTerm): IntExpr = IntMod(IntLit(this), t.toIntExpr())

/** `this ≤ other`. */
infix fun IntTerm.le(other: IntTerm): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.LE, other.toIntExpr())

/** `this ≤ c`. */
infix fun IntTerm.le(c: Int): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.LE, IntLit(c))

/** `this ≤ t`. */
infix fun Int.le(t: IntTerm): BoolExpr = IntCompare(IntLit(this), IntCmpOp.LE, t.toIntExpr())

/** `this < other`. */
infix fun IntTerm.lt(other: IntTerm): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.LT, other.toIntExpr())

/** `this < c`. */
infix fun IntTerm.lt(c: Int): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.LT, IntLit(c))

/** `this < t`. */
infix fun Int.lt(t: IntTerm): BoolExpr = IntCompare(IntLit(this), IntCmpOp.LT, t.toIntExpr())

/** `this ≥ other`. */
infix fun IntTerm.ge(other: IntTerm): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.GE, other.toIntExpr())

/** `this ≥ c`. */
infix fun IntTerm.ge(c: Int): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.GE, IntLit(c))

/** `this ≥ t`. */
infix fun Int.ge(t: IntTerm): BoolExpr = IntCompare(IntLit(this), IntCmpOp.GE, t.toIntExpr())

/** `this > other`. */
infix fun IntTerm.gt(other: IntTerm): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.GT, other.toIntExpr())

/** `this > c`. */
infix fun IntTerm.gt(c: Int): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.GT, IntLit(c))

/** `this > t`. */
infix fun Int.gt(t: IntTerm): BoolExpr = IntCompare(IntLit(this), IntCmpOp.GT, t.toIntExpr())

/** `this = other`. */
infix fun IntTerm.eq(other: IntTerm): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.EQ, other.toIntExpr())

/** `this = c`. */
infix fun IntTerm.eq(c: Int): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.EQ, IntLit(c))

/** `this = t`. */
infix fun Int.eq(t: IntTerm): BoolExpr = IntCompare(IntLit(this), IntCmpOp.EQ, t.toIntExpr())

/** `this ≠ other`. */
infix fun IntTerm.ne(other: IntTerm): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.NE, other.toIntExpr())

/** `this ≠ c`. */
infix fun IntTerm.ne(c: Int): BoolExpr = IntCompare(toIntExpr(), IntCmpOp.NE, IntLit(c))

/** `this ≠ t`. */
infix fun Int.ne(t: IntTerm): BoolExpr = IntCompare(IntLit(this), IntCmpOp.NE, t.toIntExpr())

private fun flattenSum(left: IntExpr, right: IntExpr): IntExpr {
    val first = left.summands()
    val second = right.summands()
    // A flat List cannot address more than Int.MAX_VALUE entries. Keep the two exact subexpressions.
    if (first.size > Int.MAX_VALUE - second.size) return IntSum(listOf(left, right))
    return IntSum(SumTerms(first, second))
}

private fun IntExpr.summands(): List<IntExpr> = when {
    this !is IntSum -> listOf(this)
    children is SumTerms -> children
    else -> children.toList()
}

// Each addition shares the operands. Reading the public flat list walks the tree once, even for a left fold.
private class SumTerms(private val left: List<IntExpr>, private val right: List<IntExpr>) : AbstractList<IntExpr>() {
    override val size = left.size + right.size

    private val flat by lazy {
        buildList(size) {
            val pending = ArrayDeque<List<IntExpr>>()
            pending.addLast(this@SumTerms)
            while (pending.isNotEmpty()) {
                when (val part = pending.removeLast()) {
                    is SumTerms -> {
                        pending.addLast(part.right)
                        pending.addLast(part.left)
                    }
                    else -> addAll(part)
                }
            }
        }
    }

    override fun get(index: Int): IntExpr = flat[index]
}

// `-Int.MIN_VALUE` has no Int representation, so that constant stays under an explicit `-1` scale
// rather than wrapping back to itself; lowering keeps the exact value.
private fun negate(expr: IntExpr): IntExpr = when {
    expr is IntLit && expr.value != Int.MIN_VALUE -> IntLit(-expr.value)
    expr is IntScale && expr.coeff != Int.MIN_VALUE -> IntScale(-expr.coeff, expr.child)
    else -> IntScale(-1, expr)
}

private fun scale(coeff: Int, expr: IntExpr): IntExpr {
    if (coeff == 0) return IntLit(0)
    if (coeff == 1) return expr
    return when (expr) {
        is IntLit -> IntLit(checkedIntFold(coeff.toLong() * expr.value) { "scale literal ($coeff · ${expr.value})" })

        is IntScale -> IntScale(
            checkedIntFold(coeff.toLong() * expr.coeff) { "scale coefficient ($coeff · ${expr.coeff})" },
            expr.child,
        )

        else -> IntScale(coeff, expr)
    }
}

private fun checkedIntFold(value: Long, what: () -> String): Int {
    require(value in Int.MIN_VALUE.toLong()..Int.MAX_VALUE.toLong()) {
        "Int expression overflows Int: ${what()} = $value"
    }
    return value.toInt()
}
