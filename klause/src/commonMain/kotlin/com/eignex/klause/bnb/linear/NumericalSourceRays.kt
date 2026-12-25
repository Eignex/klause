package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.AbsStorage
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.add
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.exactComparison
import com.eignex.klause.lp.exactRow
import com.eignex.klause.lp.optimization.NumericalLinearLp
import com.eignex.klause.lp.optimization.NumericalLinearLpResult
import com.eignex.klause.lp.relaxation.provesUnboundedWithinTolerance
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.ExactRealPoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round

// Straight rays along which a minimized objective descends forever over a source with nonlinear factors.
//
// At a feasible point the Booleans fix every conditional row, and holding one operand of each product makes the
// product linear in what still moves. The directions left form a cone, and a floating-point LP over its unit box
// proposes one. Only `provesUnboundedWithinTolerance` accepts it, against the source factors. A descent that needs a
// curve, such as `x * x` growing with `x`, has no ray here.
internal class NumericalSourceRays(
    private val source: Problem,
    private val objective: LinearObjective,
    private val policy: SourceTolerance,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val pinned: (Int) -> Boolean,
) {
    private val reals = source.numRealVars
    private val size = reals + source.numIntVars
    private val costs = List(size) { column ->
        if (column < reals) {
            BigFraction.ofDouble(objective.realCoefficientValues.getOrElse(column) { 0.0 }) ?: BigFraction.ZERO
        } else BigFraction.ofLong(objective.intCoefficientValues.getOrElse(column - reals) { 0L })
    }
    private val falls = BooleanArray(size) {
        if (it < reals) source.realLower[it] == Double.NEGATIVE_INFINITY
        else !source.intBounds.hasLower(it - reals) && !pinned(it - reals)
    }
    private val rises = BooleanArray(size) {
        if (it < reals) source.realUpper[it] == Double.POSITIVE_INFINITY
        else !source.intBounds.hasUpper(it - reals) && !pinned(it - reals)
    }
    private var tried: Sample? = null

    // Whether the declared bounds leave some objective term room to descend.
    val mayDescend: Boolean = costs.indices.any {
        val sign = costs[it].signum()
        (sign > 0 && falls[it]) || (sign < 0 && rises[it])
    }

    // Whether `point` differs from the last one a ray was sought from.
    fun admits(point: Sample): Boolean = tried?.let {
        it.ints.contentEquals(point.ints) && it.bools.contentEquals(point.bools) && it.reals.contentEquals(point.reals)
    } != true

    // Whether a checked ray descends from the feasible `point`.
    fun descendFrom(point: Sample, stop: ExecutionControl): Boolean {
        tried = point
        val first = cone(point, holdLarger = true, stop) ?: return false
        if (descends(first, point, stop)) return true
        val second = cone(point, holdLarger = false, stop) ?: return false
        return second != first && descends(second, point, stop)
    }

    private fun descends(cone: Cone, point: Sample, stop: ExecutionControl): Boolean {
        fun side(open: Boolean, value: Long) = ExactLpSide(ExactLpNumber.of(if (open) value else 0L))
        val columns = List(size) {
            ExactLpColumn(ExactLpBounds(side(cone.falls[it], -1L), side(cone.rises[it], 1L)), integral = false)
        }
        val budget = SourceLpBudget(onWork = { stop.charge(it.floatWork) }, lpTuning = lpTuning)
        val solved = NumericalLinearLp(columns, costs, budget).use { it.solve(cone.rows, emptyList(), stop) }
        if (solved !is NumericalLinearLpResult.Optimal || solved.bound >= 0.0) return false
        val ray = solved.point.integralRay(reals, stop) ?: return false
        return source.provesUnboundedWithinTolerance(
            objective, point, ray.take(reals), policy, stop, integers = ray.drop(reals),
        )
    }

    private class Cone(val falls: BooleanArray, val rises: BooleanArray, val rows: List<ExactRationalInequality>) {
        override fun equals(other: Any?): Boolean =
            other is Cone && falls.contentEquals(other.falls) && rises.contentEquals(other.rises)

        override fun hashCode(): Int = 31 * falls.contentHashCode() + rises.contentHashCode()
    }

    // The directions at `point` once each product holds its larger or its smaller operand.
    private fun cone(point: Sample, holdLarger: Boolean, stop: ExecutionControl): Cone? {
        val falls = falls.copyOf()
        val rises = rises.copyOf()
        val rows = ArrayList<ExactRationalInequality>()
        val values = point.exactReals ?: point.reals.map { BigFraction.ofDouble(it) ?: return null }
        val at = ExactRealPoint(point, values)
        fun moves(reference: Int) = falls[column(reference)] || rises[column(reference)]
        fun hold(reference: Int) {
            falls[column(reference)] = false
            rises[column(reference)] = false
        }

        // rate(result) = sum of the scaled operand rates
        fun follows(result: Int, vararg operands: Pair<Int, BigFraction>) {
            val terms = HashMap<Int, BigFraction>()
            terms.add(column(result), BigFraction.MINUS_ONE)
            for ((reference, scale) in operands) terms.add(column(reference), scale)
            rows += exactRow(terms, BigFraction.ZERO)
            rows += exactRow(terms.mapValues { it.value.negated() }, BigFraction.ZERO)
        }
        for (factor in source.factors) {
            if (stop.stoppedAfter()) return null
            if (factor.references().none(::moves)) continue
            when (factor) {
                is Product -> {
                    val a = at.termValue(factor.aRef)
                    val b = at.termValue(factor.bRef)
                    if (moves(factor.aRef) && moves(factor.bRef)) {
                        hold(if ((a.magnitude() >= b.magnitude()) == holdLarger) factor.aRef else factor.bRef)
                    }
                    follows(factor.resultRef, factor.aRef to b, factor.bRef to a)
                }
                is Power -> if (factor.exponent == 1) {
                    follows(factor.result.reference(), factor.base.reference() to BigFraction.ONE)
                } else {
                    hold(factor.base.reference())
                    hold(factor.result.reference())
                }
                is Abs -> {
                    val coordinates = factor.storage as? AbsStorage.Coordinates
                    if (coordinates == null) factor.references().forEach(::hold) else {
                        // The operand keeps its sign, and zero may take either.
                        val sign = at.termValue(coordinates.operandRef).signum()
                        val positive = if (sign == 0) holdLarger else sign > 0
                        val operand = column(coordinates.operandRef)
                        if (positive) falls[operand] = false else rises[operand] = false
                        follows(coordinates.resultRef,
                            coordinates.operandRef to if (positive) BigFraction.ONE else BigFraction.MINUS_ONE)
                    }
                }
                else -> if (!factor.linearRowsInto(rows, at)) factor.references().forEach(::hold)
            }
        }
        return Cone(falls, rises, rows)
    }

    // The homogeneous rows the point satisfies, or false when the factor states no equivalent linear form.
    private fun Factor.linearRowsInto(rows: MutableList<ExactRationalInequality>, at: ExactRealPoint): Boolean {
        val form = if (this is Linear && isImplied) {
            if (!Lit.evaluate(activatorLit, at.truth(Lit.variable(activatorLit)))) return true
            guardedForm
        } else linearForm
        if (form == null || form is LinearForm.Relaxation) return false
        val comparisons = form.rows.map { row ->
            row.exactComparison(reals, row.activator == LinearRow.ALWAYS || at.truth(row.activator), at::truth)
        }
        val stated = ArrayList<ExactRationalInequality>()
        if (form is LinearForm.Disjunction) {
            (comparisons.firstOrNull { it.holdsAt(at) } ?: return false).rowsInto(stated, at)
        } else for (comparison in comparisons) comparison.rowsInto(stated, at)
        stated.mapTo(rows) { ExactRationalInequality(it.columns, it.coefficients, BigFraction.ZERO) }
        return true
    }

    private fun Factor.references(): List<Int> =
        variables.reals.map(Term::ofRealVar) + intVars.map(Term::ofIntVar)

    private fun column(reference: Int): Int =
        if (Term.isReal(reference)) Term.realVar(reference) else reals + Term.intVar(reference)
}

private fun Power.Coordinate.reference(): Int = when (this) {
    is Power.Coordinate.Integer -> Term.ofIntVar(id.index)
    is Power.Coordinate.Real -> Term.ofRealVar(id.index)
}

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

// This binary64 ray scaled so that every column from `reals` on takes an integral step.
//
// A step such as 3/7 has no binary64 value, so each rate is read as the simplest fraction within rounding of it and the
// ray is multiplied by their common denominator. Null when the ray is not finite or the solve stops. The result is a
// proposal that still needs a check against the source.
internal fun DoubleArray.integralRay(reals: Int, stop: ExecutionControl): List<BigFraction>? {
    val largest = maxOfOrNull { abs(it) } ?: return null
    if (!largest.isFinite() || largest == 0.0) return null
    var scale = BigFraction.ONE
    val steps = List(size - reals) { index ->
        val fraction = simplestFraction(this[reals + index] / largest, stop) ?: return null
        scale *= BigFraction.of((fraction * scale).den, BIG_ONE)
        fraction
    }
    return List(size) { column ->
        if (column >= reals) return@List steps[column - reals] * scale
        val step = (BigFraction.ofDouble(this[column] / largest) ?: return null) * scale
        val value = step.toDouble()
        val nearest = round(value)
        if (abs(value - nearest) <= RAY_RATE_TOL * maxOf(1.0, abs(value))) BigFraction.ofDouble(nearest) ?: step
        else step
    }
}

// The first continued fraction convergent of `value` within rounding of it, or null when the solve stops.
private fun simplestFraction(value: Double, stop: ExecutionControl): BigFraction? {
    val target = abs(value)
    if (target <= RAY_RATE_TOL) return BigFraction.ZERO
    var rest = target
    var numerator = 1.0
    var denominator = 0.0
    var previousNumerator = 0.0
    var previousDenominator = 1.0
    while (true) {
        if (stop.stoppedAfter()) return null
        val whole = floor(rest)
        val nextNumerator = whole * numerator + previousNumerator
        val nextDenominator = whole * denominator + previousDenominator
        val remainder = rest - whole
        if (remainder == 0.0 || abs(target - nextNumerator / nextDenominator) <= RAY_RATE_TOL * target) {
            val top = BigFraction.ofDouble(if (value < 0.0) -nextNumerator else nextNumerator) ?: return null
            return top * (BigFraction.ofDouble(nextDenominator) ?: return null).reciprocal()
        }
        previousNumerator = numerator
        previousDenominator = denominator
        numerator = nextNumerator
        denominator = nextDenominator
        rest = 1.0 / remainder
    }
}
