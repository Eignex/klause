package com.eignex.klause.lp

import com.eignex.klause.ir.ExactColumnValues
import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.ExactRowForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.complemented
import com.eignex.klause.ir.holds
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.sortedRowTerms
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.signum
import kotlin.math.abs

internal fun ExactComparison.rowsInto(rows: MutableList<ExactRationalInequality>, values: ExactColumnValues) =
    rowsInto(rows, if (op == LinearOp.NE) directionAt(values) else null)

// `direction` is read only for a `≠`. An integer disequality tightens by one; a continuous one turns
// strict, because no next value exists below a real bound.
internal fun ExactComparison.rowsInto(
    rows: MutableList<ExactRationalInequality>,
    direction: LinearOp? = null,
    retainConstant: Boolean = false,
) {
    if (ordered.isEmpty() && !retainConstant) {
        if (!op.holds(-bound.signum(), strict)) rows += exactRow(emptyMap(), BigFraction.MINUS_ONE)
        return
    }
    when (op) {
        LinearOp.LE -> rows += ordered.row(bound, strict)

        LinearOp.GE -> rows += ordered.negatedRow(bound.negated(), strict)

        LinearOp.EQ -> {
            rows += ordered.row(bound, strict = false)
            rows += ordered.negatedRow(bound.negated(), strict = false)
        }

        LinearOp.NE -> when (requireNotNull(direction) { "exact disequality direction is missing" }) {
            LinearOp.LE -> rows += ordered.row(if (hasReals) bound else bound - BigFraction.ONE, hasReals)

            LinearOp.GE -> rows += ordered.negatedRow(
                if (hasReals) bound.negated() else bound.negated() - BigFraction.ONE,
                hasReals,
            )

            else -> error("exact disequality direction must be an inequality")
        }
    }
}

internal fun ExactOrderedTerms.row(bound: BigFraction, strict: Boolean): ExactRationalInequality =
    ExactRationalInequality(columns, coefficients, bound, strict)

internal fun ExactOrderedTerms.negatedRow(bound: BigFraction, strict: Boolean): ExactRationalInequality =
    ExactRationalInequality(columns, negated().coefficients, bound, strict)

internal fun ExactRowForm.floatHintTruth(point: DoubleArray, booleanValue: (Int) -> Boolean?): Boolean? =
    floatTruth(relation, strict, point, booleanValue)

// A disequality holds only on the side that `direction` names.
internal fun ExactRowForm.floatAccepts(
    truth: Boolean,
    point: DoubleArray,
    booleanValue: (Int) -> Boolean,
    direction: LinearOp? = null,
): Boolean {
    val op = if (truth) relation else relation.complemented()
    if (op != LinearOp.NE) return floatTruth(op, if (truth) strict else !strict, point, booleanValue) == true
    val side = direction?.takeIf { it == LinearOp.LE || it == LinearOp.GE } ?: return false
    return floatTruth(side, strict = true, point, booleanValue) == true
}

private fun ExactRowForm.floatTruth(
    op: LinearOp,
    strict: Boolean,
    point: DoubleArray,
    booleanValue: (Int) -> Boolean?,
): Boolean? {
    var bound = rhs.toDouble()
    if (!bound.isFinite()) return null
    for (k in booleanLiterals.indices) {
        val literal = booleanLiterals[k]
        val value = booleanValue(Lit.variable(literal)) ?: return null
        if (value == Lit.isPositive(literal)) {
            bound -= booleanCoefficients[k].toDouble()
            if (!bound.isFinite()) return null
        }
    }
    var activity = 0.0
    var absSum = abs(bound)
    for (index in 0 until ordered.size) {
        val column = ordered.columnAt(index)
        if (column !in point.indices) return null
        val product = ordered.coefficientAt(index).toDouble() * point[column]
        if (!product.isFinite()) return null
        activity += product
        absSum += abs(product)
    }
    if (!activity.isFinite() || !absSum.isFinite()) return null
    val tight = EXACT_FACTOR_FLOAT_TIGHT_MARGIN * (1.0 + absSum)
    val margin = EXACT_FACTOR_FLOAT_SEPARATION_MARGIN * (1.0 + absSum)

    // Negation is exact in binary64, and a strict row is the complement of the reversed closed one.
    fun atMost(left: Double, right: Double): Boolean? = when {
        left <= right + tight -> true
        left > right + margin -> false
        else -> null
    }
    return when (op) {
        LinearOp.LE -> if (strict) atMost(-activity, -bound)?.not() else atMost(activity, bound)
        LinearOp.GE -> if (strict) atMost(activity, bound)?.not() else atMost(-activity, -bound)
        LinearOp.EQ -> atMost(abs(activity - bound), 0.0)
        LinearOp.NE -> atMost(abs(activity - bound), 0.0)?.not()
    }
}

internal fun exactRow(
    terms: Map<Int, BigFraction>,
    bound: BigFraction,
    strict: Boolean = false,
): ExactRationalInequality {
    val (columns, coefficients) = sortedRowTerms(terms, BigFraction::isZero)
    return ExactRationalInequality(columns, coefficients.asList(), bound, strict)
}

internal fun exactColumnLower(column: Int, bound: BigFraction): ExactRationalInequality =
    exactRow(mapOf(column to BigFraction.MINUS_ONE), bound.negated())

internal fun exactColumnUpper(column: Int, bound: BigFraction): ExactRationalInequality =
    exactRow(mapOf(column to BigFraction.ONE), bound)

internal fun BigInt.asFraction(): BigFraction = when {
    isZero() -> BigFraction.ZERO
    magnitudeBitLength() == 1 -> if (signum() > 0) BigFraction.ONE else BigFraction.MINUS_ONE
    else -> BigFraction.ofInteger(this)
}

// Every finite double is exactly a fraction.
internal fun Double.asFraction(): BigFraction = requireNotNull(BigFraction.ofDouble(this))

internal fun MutableMap<Int, BigFraction>.add(column: Int, value: BigFraction) {
    val sum = (this[column] ?: BigFraction.ZERO) + value
    if (sum.isZero) remove(column) else this[column] = sum
}
