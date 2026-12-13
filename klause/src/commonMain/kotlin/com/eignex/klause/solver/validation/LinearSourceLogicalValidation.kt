package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceExtension.Logical.holds(
    values: List<BigFraction>,
    direction: List<BigFraction>? = null,
    stopped: () -> Boolean,
): Boolean = predicateValue(values, direction, stopped) == true

internal fun LinearSourceExtension.Logical.predicateValue(
    values: List<BigFraction>,
    direction: List<BigFraction>? = null,
    stopped: () -> Boolean,
): Boolean? = predicateValue(
    stopped,
    comparison = { node, stop ->
        val atBase = node.difference.activity(values, slope = false, stop)
        val slope = if (direction == null) BigFraction.ZERO else node.difference.activity(direction, slope = true, stop)
        if (atBase == null || slope == null) null else node.relation.constantTruth(atBase.signum(), slope.signum())
    },
    distinct = { node, stop -> node.distinctTruth(values, direction, stop) },
)

internal fun LinearSourceExtension.Logical.predicateValue(
    stopped: () -> Boolean,
    comparison: (LinearSourcePredicate.Comparison, () -> Boolean) -> Boolean?,
    distinct: (LinearSourcePredicate.Distinct, () -> Boolean) -> Boolean?,
): Boolean? {
    // On a ray null records a predicate whose truth is not constant on the entire ray.
    val truth = arrayOfNulls<Boolean>(nodes.size)
    var cancelled = false
    fun stop(): Boolean {
        cancelled = cancelled || stopped()
        return cancelled
    }

    for ((index, node) in nodes.withIndex()) {
        if (stop()) return null
        truth[index] = when (node) {
            is LinearSourcePredicate.Fixed -> node.value
            is LinearSourcePredicate.Not -> truth[node.operand]?.not()
            is LinearSourcePredicate.Junction -> {
                val decisive = !node.conjunction
                var answer: Boolean? = node.conjunction
                for (operand in node.operands) {
                    if (stop()) return null
                    val value = truth[operand]
                    if (value == decisive) {
                        answer = decisive
                        break
                    }
                    if (value == null) answer = null
                }
                answer
            }
            is LinearSourcePredicate.Comparison -> comparison(node, ::stop)
            is LinearSourcePredicate.Distinct -> distinct(node, ::stop)
        }
    }
    return if (stop()) null else truth[root]
}

private fun LinearSourcePredicate.Affine.activity(
    values: List<BigFraction>,
    slope: Boolean,
    stopped: () -> Boolean,
): BigFraction? {
    var activity = if (slope) BigFraction.ZERO else constant
    for (term in terms) {
        if (stopped()) return null
        val coefficient = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator)
        activity += coefficient * values[term.column]
    }
    return activity
}

private fun PolynomialRelation.constantTruth(atBase: Int, slope: Int): Boolean? {
    val base = holds(atBase)
    if (slope == 0) return base
    if (this == PolynomialRelation.EQ || this == PolynomialRelation.NE) {
        return base.takeIf { atBase == slope }
    }
    return base.takeIf { it == holds(slope) }
}

internal fun PolynomialRelation.holds(sign: Int): Boolean = when (this) {
    PolynomialRelation.EQ -> sign == 0
    PolynomialRelation.NE -> sign != 0
    PolynomialRelation.LT -> sign < 0
    PolynomialRelation.LE -> sign <= 0
    PolynomialRelation.GT -> sign > 0
    PolynomialRelation.GE -> sign >= 0
}

private fun LinearSourcePredicate.Distinct.distinctTruth(
    values: List<BigFraction>,
    direction: List<BigFraction>?,
    stopped: () -> Boolean,
): Boolean? {
    val positions = operands.map { it.activity(values, slope = false, stopped) ?: return null }
    if (direction == null) return positions.toSet().size == positions.size
    val slopes = operands.map { it.activity(direction, slope = true, stopped) ?: return null }
    var truth: Boolean? = true
    for (first in positions.indices) {
        for (second in first + 1 until positions.size) {
            if (stopped()) return null
            val base = positions[first] - positions[second]
            val rate = slopes[first] - slopes[second]
            val unequal = PolynomialRelation.NE.constantTruth(base.signum(), rate.signum())
            if (unequal == false) return false
            if (unequal == null) truth = null
        }
    }
    return truth
}
