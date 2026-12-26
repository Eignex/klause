package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.AbsStorage
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.lp.relaxation.provesNumericalUnboundedWithinTolerance
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.mulExactOrNull
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round

// Straight rays along which a minimized objective descends forever over a source with nonlinear factors.
//
// At a feasible point the Booleans fix every conditional row, and holding one operand of each product makes the
// product linear in what still moves. The directions left form a cone, and a floating-point LP over its unit box
// proposes one. Only `provesNumericalUnboundedWithinTolerance` accepts it, against the source factors in binary64.
// A descent that needs a curve, such as `x * x` growing with `x`, has no ray here.
internal class NumericalSourceRays(
    private val source: Problem,
    private val objective: LinearObjective,
    private val policy: SourceTolerance,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val pinned: (Int) -> Boolean,
) {
    private val reals = source.numRealVars
    private val size = reals + source.numIntVars
    private val costs = DoubleArray(size) { column ->
        if (column < reals) {
            objective.realCoefficientValues.getOrElse(column) { 0.0 }
        } else {
            objective.intCoefficientValues.getOrElse(column - reals) { 0L }.toDouble()
        }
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
        val c = costs[it]
        c.isFinite() && ((c > 0.0 && falls[it]) || (c < 0.0 && rises[it]))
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

    @Suppress("ReturnCount")
    private fun descends(cone: Cone, point: Sample, stop: ExecutionControl): Boolean {
        if (costs.any { !it.isFinite() }) return false
        val builder = LpBuilder()
        for (column in 0 until size) {
            builder.addRealVar(
                lower = if (cone.falls[column]) -1.0 else 0.0,
                upper = if (cone.rises[column]) 1.0 else 0.0,
                cost = costs[column],
            )
        }
        for (row in cone.rows) {
            if (stop.stoppedAfter()) return false
            builder.addRealRow(row.columns, row.coefficients, row.relation, 0.0)
        }
        val model = builder.build(Sense.MINIMIZE)
        val feasibilityTolerance = policy.simplexFeasibilityTolerance()
        val result = newLpSolver(
            model,
            cancellation = stop,
            numericalDeductions = true,
            feasibilityTolerance = feasibilityTolerance,
            tuning = lpTuning.engine,
        ).use { solver ->
            val solved = solver.solve()
            stop.charge(solver.lastMetrics.workOps)
            solved
        } ?: return false
        if (!result.optimal || !result.objective.isFinite() || result.objective >= 0.0) return false
        val ray = result.primal.integralRay(reals, stop) ?: return false
        return source.provesNumericalUnboundedWithinTolerance(
            objective, point, ray.reals, policy, stop, integers = ray.integers,
        )
    }

    private class HomogeneousRow(
        val columns: IntArray,
        val coefficients: DoubleArray,
        val relation: Relation,
    )

    private class Cone(val falls: BooleanArray, val rises: BooleanArray, val rows: List<HomogeneousRow>) {
        override fun equals(other: Any?): Boolean =
            other is Cone && falls.contentEquals(other.falls) && rises.contentEquals(other.rises)

        override fun hashCode(): Int = 31 * falls.contentHashCode() + rises.contentHashCode()
    }

    // The directions at `point` once each product holds its larger or its smaller operand.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun cone(point: Sample, holdLarger: Boolean, stop: ExecutionControl): Cone? {
        if (point.reals.any { !it.isFinite() }) return null
        val falls = falls.copyOf()
        val rises = rises.copyOf()
        val rows = ArrayList<HomogeneousRow>()
        val absTol = policy.absolute.toDouble().takeIf { it.isFinite() } ?: 0.0
        val relTol = policy.relative.toDouble().takeIf { it.isFinite() } ?: 0.0
        fun moves(reference: Int) = falls[column(reference)] || rises[column(reference)]
        fun hold(reference: Int) {
            falls[column(reference)] = false
            rises[column(reference)] = false
        }

        fun termValue(reference: Int): Double = when {
            Term.isReal(reference) -> point.reals[Term.realVar(reference)]
            Term.isInt(reference) -> point.intValue(Term.intVar(reference)).toDouble()
            else -> if (Lit.evaluate(Term.lit(reference), point.boolValue(Lit.variable(Term.lit(reference))))) 1.0
            else 0.0
        }

        // rate(result) = sum of the scaled operand rates
        fun follows(result: Int, vararg operands: Pair<Int, Double>): Boolean {
            val terms = LinkedHashMap<Int, Double>()
            terms[column(result)] = -1.0
            for ((reference, scale) in operands) {
                if (!scale.isFinite()) return false
                val col = column(reference)
                terms[col] = (terms[col] ?: 0.0) + scale
            }
            val cols = IntArray(terms.size)
            val coeffs = DoubleArray(terms.size)
            var count = 0
            for ((col, coeff) in terms) {
                if (!coeff.isFinite()) return false
                if (coeff == 0.0) continue
                cols[count] = col
                coeffs[count] = coeff
                count++
            }
            if (count > 0) {
                rows += HomogeneousRow(cols.copyOf(count), coeffs.copyOf(count), Relation.EQ)
            }
            return true
        }

        for (factor in source.factors) {
            if (stop.stoppedAfter()) return null
            if (factor.references().none(::moves)) continue
            when (factor) {
                is Product -> {
                    val a = termValue(factor.aRef)
                    val b = termValue(factor.bRef)
                    if (!a.isFinite() || !b.isFinite()) {
                        factor.references().forEach(::hold)
                        continue
                    }
                    if (moves(factor.aRef) && moves(factor.bRef)) {
                        hold(if ((abs(a) >= abs(b)) == holdLarger) factor.aRef else factor.bRef)
                    }
                    if (!follows(factor.resultRef, factor.aRef to b, factor.bRef to a)) {
                        factor.references().forEach(::hold)
                    }
                }
                is Power -> if (factor.exponent == 1) {
                    if (!follows(factor.result.reference(), factor.base.reference() to 1.0)) {
                        factor.references().forEach(::hold)
                    }
                } else {
                    hold(factor.base.reference())
                    hold(factor.result.reference())
                }
                is Abs -> {
                    val coordinates = factor.storage as? AbsStorage.Coordinates
                    if (coordinates == null) factor.references().forEach(::hold) else {
                        // The operand keeps its sign, and zero may take either.
                        val value = termValue(coordinates.operandRef)
                        val positive = if (value == 0.0) holdLarger else value > 0.0
                        val operand = column(coordinates.operandRef)
                        if (positive) falls[operand] = false else rises[operand] = false
                        if (!follows(coordinates.resultRef, coordinates.operandRef to if (positive) 1.0 else -1.0)) {
                            factor.references().forEach(::hold)
                        }
                    }
                }
                else -> if (!factor.linearRowsInto(rows, point, ::termValue, absTol, relTol)) {
                    factor.references().forEach(::hold)
                }
            }
        }
        return Cone(falls, rises, rows)
    }

    // The homogeneous rows the point satisfies, or false when the factor states no equivalent linear form.
    @Suppress("ReturnCount")
    private fun Factor.linearRowsInto(
        rows: MutableList<HomogeneousRow>,
        point: Sample,
        termValue: (Int) -> Double,
        absTol: Double,
        relTol: Double,
    ): Boolean {
        val form = if (this is Linear && isImplied) {
            if (!Lit.evaluate(activatorLit, point.boolValue(Lit.variable(activatorLit)))) return true
            guardedForm
        } else linearForm
        if (form == null || form is LinearForm.Relaxation) return false
        val comparisons = form.rows.map { row ->
            row.numericalComparison(point, termValue) ?: return false
        }
        if (form is LinearForm.Disjunction) {
            val active = comparisons.firstOrNull { it.holdsWithin(absTol, relTol) } ?: return false
            active.addHomogeneous(rows)
        } else {
            for (comparison in comparisons) comparison.addHomogeneous(rows)
        }
        return true
    }

    private class NumericalComparison(
        val columns: IntArray,
        val coefficients: DoubleArray,
        val relation: LinearOp,
        val strict: Boolean,
        val bound: Double,
        val activity: Double,
        val magnitude: Double,
        val maxAbsCoeff: Double,
    ) {
        fun holdsWithin(absTol: Double, relTol: Double): Boolean {
            if (!activity.isFinite() || !bound.isFinite()) return false
            val slack = if (strict || relation == LinearOp.NE) {
                0.0
            } else {
                val equil = absTol * maxOf(1.0, 2.0 * maxAbsCoeff)
                val rel = relTol * maxOf(abs(bound), magnitude)
                maxOf(equil, rel) + (columns.size + 4) * UNIT_ROUNDOFF * (magnitude + abs(bound))
            }
            return when (relation) {
                LinearOp.LE -> if (strict) activity < bound else activity <= bound + slack
                LinearOp.GE -> if (strict) activity > bound else activity >= bound - slack
                LinearOp.EQ -> abs(activity - bound) <= slack
                LinearOp.NE -> activity != bound
            }
        }

        fun addHomogeneous(rows: MutableList<HomogeneousRow>) {
            if (columns.isEmpty()) return
            val rel = when (relation) {
                LinearOp.LE -> Relation.LE
                LinearOp.GE -> Relation.GE
                LinearOp.EQ, LinearOp.NE -> Relation.EQ
            }
            rows += HomogeneousRow(columns, coefficients, rel)
        }
    }

    @Suppress("ReturnCount")
    private fun LinearRow.numericalComparison(
        point: Sample,
        termValue: (Int) -> Double,
    ): NumericalComparison? {
        val truth = activator == LinearRow.ALWAYS || point.boolValue(activator)
        val op = if (truth) relation else relation.complemented()
        val strictSide = if (truth) strict else !strict
        val boundD: Double
        val c = constants
        val terms = LinkedHashMap<Int, Double>()
        var activity = 0.0
        var magnitude = 0.0
        var maxAbsCoeff = 0.0
        when (c) {
            is IntegerConstants -> {
                boundD = c.bound.toDouble()
                for (k in 0 until size) {
                    val coeff = c.coeff(k).toDouble()
                    val r = ref(k)
                    val value = termValue(r)
                    val prod = coeff * value
                    if (!prod.isFinite()) return null
                    activity += prod
                    magnitude += abs(prod)
                    maxAbsCoeff = maxOf(maxAbsCoeff, abs(coeff))
                    if (Term.isReal(r) || Term.isInt(r)) {
                        val col = column(r)
                        terms[col] = (terms[col] ?: 0.0) + coeff
                    }
                }
            }
            is RealConstants -> {
                boundD = c.bound
                if (!boundD.isFinite()) return null
                for (k in 0 until size) {
                    val rc = c.coefficientsAt(k)
                    val local = c.localIndex(k)
                    val start = rc.sourceStart(local)
                    val end = if (local + 1 < rc.size) rc.sourceStart(local + 1) else rc.sourceSize
                    val r = ref(k)
                    val value = termValue(r)
                    for (pos in start until end) {
                        val coeff = rc.sourceAt(pos)
                        if (!coeff.isFinite()) return null
                        val prod = coeff * value
                        if (!prod.isFinite()) return null
                        activity += prod
                        magnitude += abs(prod)
                        maxAbsCoeff = maxOf(maxAbsCoeff, abs(coeff))
                        if (Term.isReal(r) || Term.isInt(r)) {
                            val col = column(r)
                            terms[col] = (terms[col] ?: 0.0) + coeff
                        }
                    }
                }
            }
            else -> return null
        }
        val cols = IntArray(terms.size)
        val coeffs = DoubleArray(terms.size)
        var count = 0
        for ((col, coeff) in terms) {
            if (!coeff.isFinite()) return null
            if (coeff == 0.0) continue
            cols[count] = col
            coeffs[count] = coeff
            count++
        }
        return NumericalComparison(
            cols.copyOf(count), coeffs.copyOf(count), op, strictSide, boundD, activity, magnitude, maxAbsCoeff,
        )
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

internal class ScaledNumericalRay(val reals: DoubleArray, val integers: LongArray) {
    fun toDoubleList(): List<Double> = reals.toList() + integers.map { it.toDouble() }
}

// This binary64 ray scaled so that every column from `reals` on takes a 64-bit integral step.
//
// A step such as 3/7 has no binary64 value, so each rate is read as the simplest bounded-denominator
// fraction within rounding of it and the ray is multiplied by their least common denominator in `Long`.
// Null when the ray is not finite, overflows 64-bit scaling, or the solve stops.
@Suppress("ReturnCount")
internal fun DoubleArray.integralRay(reals: Int, stop: ExecutionControl): ScaledNumericalRay? {
    val largest = maxOfOrNull { abs(it) } ?: return null
    if (!largest.isFinite() || largest == 0.0) return null
    val intCount = size - reals
    val numerators = LongArray(intCount)
    val denominators = LongArray(intCount)
    var scale = 1L
    for (index in 0 until intCount) {
        val fraction = simplestLongFraction(this[reals + index] / largest, stop) ?: return null
        numerators[index] = fraction.first
        denominators[index] = fraction.second
        val g = gcdLong(scale, fraction.second)
        scale = mulExactOrNull(scale / g, fraction.second) ?: return null
    }
    val intSteps = LongArray(intCount) { index ->
        mulExactOrNull(numerators[index], scale / denominators[index]) ?: return null
    }
    val scaleD = scale.toDouble()
    val realSteps = DoubleArray(reals) { column ->
        val step = (this[column] / largest) * scaleD
        if (!step.isFinite()) return null
        val nearest = round(step)
        if (abs(step - nearest) <= RAY_RATE_TOL * maxOf(1.0, abs(step))) nearest else step
    }
    return ScaledNumericalRay(realSteps, intSteps)
}

// The first continued fraction convergent of `value` within rounding of it in 64-bit integers, or null
// when it leaves exact binary64 integer precision or the solve stops.
@Suppress("ReturnCount")
private fun simplestLongFraction(value: Double, stop: ExecutionControl): Pair<Long, Long>? {
    if (!value.isFinite()) return null
    val target = abs(value)
    if (target <= RAY_RATE_TOL) return 0L to 1L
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
        if (!nextNumerator.isFinite() || !nextDenominator.isFinite() ||
            nextNumerator >= INTEGRAL_DOUBLE_LIMIT || nextDenominator >= INTEGRAL_DOUBLE_LIMIT
        ) {
            return null
        }
        val remainder = rest - whole
        if (remainder == 0.0 || abs(target - nextNumerator / nextDenominator) <= RAY_RATE_TOL * target) {
            val num = nextNumerator.toLong()
            val den = nextDenominator.toLong()
            if (den <= 0L) return null
            val g = gcdLong(num, den)
            val signed = if (value < 0.0) -(num / g) else num / g
            return signed to (den / g)
        }
        previousNumerator = numerator
        previousDenominator = denominator
        numerator = nextNumerator
        denominator = nextDenominator
        rest = 1.0 / remainder
    }
}

private fun gcdLong(left: Long, right: Long): Long {
    var a = abs(left)
    var b = abs(right)
    while (b != 0L) {
        val next = a % b
        a = b
        b = next
    }
    return a
}
