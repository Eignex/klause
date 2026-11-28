package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.rational
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.util.numbers.BigFraction

internal class PolynomialToleranceFormula(
    private val absolute: BigFraction,
    private val relative: BigFraction,
    private val encoding: PolynomialEncodingContext,
) {
    // Keep the original term activities separate: canonicalizing the sum can cancel terms that contribute slack.
    fun row(
        terms: List<PolynomialExpression>,
        relation: PolynomialRelation,
        bound: BigFraction,
    ): PolynomialRealFormula {
        val activity = sum(terms, encoding.cancellation)
        if (relative.isZero) return within(activity, relation, bound, constant(absolute))
        if (terms.size == 1 && relative < BigFraction.ONE) return constantRow(activity, relation, bound)
        val floor = constant(boundSlack(bound))
        if (terms.isEmpty()) return within(activity, relation, bound, floor)
        if (bound.isZero && relative >= BigFraction.ONE) return PolynomialRealFormula.Constant(true)

        // For two terms the four signed sums give affine alternatives without adding CAD coordinates.
        val magnitudes = if (terms.size == 2) {
            listOf(terms[0], negate(terms[0])).flatMap { left ->
                listOf(terms[1], negate(terms[1])).map { right -> sum(listOf(left, right)) }
            }
        } else {
            listOf(sum(terms.map(::absoluteValue), encoding.cancellation))
        }
        val dynamic = magnitudes.map { within(activity, relation, bound, scaled(it, relative)) }
        return or(listOf(within(activity, relation, bound, floor)) + dynamic)
    }

    fun constantRow(value: PolynomialExpression, bound: BigFraction): PolynomialRealFormula =
        if (relative < BigFraction.ONE) constantRow(value, PolynomialRelation.EQ, bound)
        else row(listOf(value), PolynomialRelation.EQ, bound)

    fun member(value: PolynomialExpression, bound: BigFraction): PolynomialRealFormula =
        within(value, PolynomialRelation.EQ, bound, constant(boundSlack(bound)))

    // Below unit relative tolerance, a nonzero pair must have the same sign. Each cone compares both term magnitudes
    // using (1 - relative) and (1 + relative), without making a separate signed copy of a nonlinear expression.
    fun residual(result: PolynomialExpression, value: PolynomialExpression): PolynomialRealFormula {
        if (relative >= BigFraction.ONE) return PolynomialRealFormula.Constant(true)
        val difference = sum(listOf(result, negate(value)), encoding.cancellation)
        val fixed = within(difference, PolynomialRelation.EQ, BigFraction.ZERO, constant(absolute))
        if (relative.isZero) return fixed
        val low = BigFraction.ONE - relative
        val high = BigFraction.ONE + relative
        fun cone(sign: BigFraction) = and(listOf(
            PolynomialRealFormula.Atom(scaled(result, low * sign), PolynomialRelation.LE, scaled(value, high * sign)),
            PolynomialRealFormula.Atom(scaled(value, low * sign), PolynomialRelation.LE, scaled(result, high * sign)),
        ))
        val cones = listOf(cone(BigFraction.ONE), cone(BigFraction.MINUS_ONE))
        return or(if (absolute.isZero) cones else listOf(fixed) + cones)
    }

    fun absoluteValue(value: PolynomialExpression): PolynomialExpression {
        encoding.cancellation.polynomialSourceCheckpoint(1)
        rational(value)?.let { return constant(it.magnitude()) }
        val positive = PolynomialRealFormula.Atom(value, PolynomialRelation.GE, constant(BigFraction.ZERO))
        return encoding.conditional(positive, value, negate(value))
    }

    // A single term with magnitude-based slack has fixed endpoints whenever relative is below one.
    private fun constantRow(
        value: PolynomialExpression,
        relation: PolynomialRelation,
        bound: BigFraction,
    ): PolynomialRealFormula {
        val retained = BigFraction.ONE - relative
        val scaled = bound * retained
        val extended = bound * retained.reciprocal()
        val lower = scaled.atMost(extended).atMost(bound - absolute)
        val upper = scaled.atLeast(extended).atLeast(bound + absolute)
        return sides(value, relation, constant(lower), constant(upper))
    }

    private fun within(
        value: PolynomialExpression,
        relation: PolynomialRelation,
        bound: BigFraction,
        slack: PolynomialExpression,
    ): PolynomialRealFormula = sides(value, relation,
        sum(listOf(constant(bound), negate(slack, encoding.cancellation)), encoding.cancellation),
        sum(listOf(constant(bound), slack), encoding.cancellation))

    private fun sides(
        value: PolynomialExpression,
        relation: PolynomialRelation,
        lower: PolynomialExpression,
        upper: PolynomialExpression,
    ): PolynomialRealFormula = when (relation) {
        PolynomialRelation.LE -> PolynomialRealFormula.Atom(value, PolynomialRelation.LE, upper)
        PolynomialRelation.GE -> PolynomialRealFormula.Atom(value, PolynomialRelation.GE, lower)
        PolynomialRelation.EQ -> and(listOf(
            PolynomialRealFormula.Atom(value, PolynomialRelation.GE, lower),
            PolynomialRealFormula.Atom(value, PolynomialRelation.LE, upper),
        ))
        else -> error("only an active non-strict comparison admits slack")
    }

    private fun scaled(value: PolynomialExpression, coefficient: BigFraction): PolynomialExpression =
        if (coefficient == BigFraction.ONE) value
        else product(listOf(constant(coefficient), value), encoding.cancellation)

    private fun boundSlack(bound: BigFraction): BigFraction = absolute.atLeast(relative * bound.magnitude())
}

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun BigFraction.atMost(other: BigFraction): BigFraction = if (this <= other) this else other

private fun BigFraction.atLeast(other: BigFraction): BigFraction = if (this >= other) this else other
