package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.AbsStorage
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.ProductChoices
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.reference
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.lp.engine.ExactDoubleArithmetic
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.exactly
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.rows.ToleranceRowScale
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.subExactOrNull
import kotlin.math.abs
import kotlin.math.sign

// direction moves only reals, so integrality holds along the ray. Reads the factors, not an LP built from
// them: every real bound and factor over a moved real must hold exactly at point and along point + t·direction
// for all t ≥ 0, and the objective must strictly decrease. An unreadable factor over a moved real declines.
// Discrete-only factors are not re-checked: point is a leaf assignment the search found consistent.
@InternalKlauseApi
fun Problem.provesUnbounded(objective: LinearObjective, point: Sample, direction: List<BigFraction>): Boolean {
    val reals = point.exactReals ?: return false
    if (reals.size != numRealVars || direction.size != numRealVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars) return false
    if (reals.indices.any { !within(reals[it], realLower[it], realUpper[it]) }) return false
    val ray = RationalSourceRay(point, direction)
    return descends(objective, ray) && keepsFactors(ray)
}

private sealed class SourceRay(val point: Sample) {
    abstract fun moves(factor: Factor): Boolean
    abstract fun fixed(reference: Int): Boolean
    abstract fun matches(reference: Int, value: Double): Boolean
    abstract fun follows(result: Int, operand: Int): Boolean
    abstract fun keepsAbsolute(coordinates: AbsStorage.Coordinates): Boolean
    abstract fun keepsProduct(factor: Product): Boolean
    abstract fun keepsExtremum(factor: ArrayMinMax, tolerant: Boolean): Boolean
}

// A step along a ray: a rational rate for every real and an integral one for every integer. Booleans never move, and an
// empty integer part keeps every integer fixed.
private class RationalSourceRay(
    point: Sample,
    val reals: List<BigFraction>,
    val integers: List<BigFraction> = emptyList(),
    val slack: BigFraction = BigFraction.ZERO,
) : SourceRay(point) {
    fun integer(id: Int): BigFraction = if (integers.isEmpty()) BigFraction.ZERO else integers[id]

    fun rate(reference: Int): BigFraction = when {
        Term.isReal(reference) -> reals[Term.realVar(reference)]
        Term.isInt(reference) -> integer(Term.intVar(reference))
        else -> BigFraction.ZERO
    }

    override fun moves(factor: Factor): Boolean = factor.variables.reals.any { !reals[it].isZero } ||
        (integers.isNotEmpty() && factor.intVars.any { !integers[it].isZero })

    override fun fixed(reference: Int): Boolean = rate(reference).isZero
    override fun matches(reference: Int, value: Double): Boolean =
        point.exactValue(reference) == BigFraction.ofDouble(value)
    override fun follows(result: Int, operand: Int): Boolean =
        point.exactValue(result) == point.exactValue(operand) && rate(result) == rate(operand)

    override fun keepsAbsolute(coordinates: AbsStorage.Coordinates): Boolean {
        val operand = point.exactValue(coordinates.operandRef)
        val slope = rate(coordinates.operandRef)
        return operand.signum() * slope.signum() >= 0 && rate(coordinates.resultRef) == slope.abs()
    }

    override fun keepsProduct(factor: Product): Boolean {
        val a = point.exactValue(factor.aRef)
        val b = point.exactValue(factor.bRef)
        val da = rate(factor.aRef)
        val db = rate(factor.bRef)
        return a * b == point.exactValue(factor.resultRef) && (da * db).isZero &&
            rate(factor.resultRef) == da * b + a * db
    }

    override fun keepsExtremum(factor: ArrayMinMax, tolerant: Boolean): Boolean = if (factor.isReal) {
        factor.keepsExtremum(checkNotNull(point.exactReals)::get, reals::get, if (tolerant) slack else BigFraction.ZERO)
    } else {
        factor.keepsExtremum({ point.exactValue(Term.ofIntVar(it)) }, ::integer, BigFraction.ZERO)
    }
}

// point must hold every relation within the absolute slack alone, and moving along direction must never grow a
// residual: a row's activity moves only toward its bound side, an absolute value keeps its operand's sign along
// the ray, a finite membership does not move. A non-strict row slope within the rounding of its binary64 sum reads as
// level. A relation this check cannot read is read exactly. A float point without exact coordinates is read at its
// binary64 values. Integers move by the integral steps in `integers`, and a relation over integers alone is always read
// exactly, so its slope gets no rounding.
@InternalKlauseApi
fun Problem.provesUnboundedWithinTolerance(
    objective: LinearObjective,
    point: Sample,
    direction: List<BigFraction>,
    policy: SourceTolerance,
    cancellation: ExecutionControl = ExecutionControl.Never,
    integers: List<BigFraction> = emptyList(),
    rowScaleOverride: ToleranceRowScale? = null,
): Boolean {
    if (policy.isExact) return false
    if (integers.isNotEmpty() && (integers.size != numIntVars || integers.any { !it.isInteger })) return false
    val located = if (point.exactReals == null) point.exactly() ?: return false else point
    val reals = checkNotNull(located.exactReals)
    if (reals.size != numRealVars || direction.size != numRealVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars) return false
    val ray = RationalSourceRay(located, direction, integers, policy.absolute.fraction())
    return descends(objective, ray) && keepsWithinTolerance(ray, policy, cancellation, rowScaleOverride)
}

private fun Problem.keepsWithinTolerance(
    ray: SourceRay,
    policy: SourceTolerance,
    cancellation: ExecutionControl,
    rowScaleOverride: ToleranceRowScale? = null,
): Boolean {
    val scope = RealToleranceScope.of(this)
    val base = scope.verify(
        this, ray.point, SourceTolerance(policy.absolute), cancellation, integerRows = true,
        rowScaleOverride = rowScaleOverride,
    )
    if (base !is Verification.Accepted || (ray is NumericalSourceRay && !ray.slack.isFinite())) return false
    return keepsFactors(ray, scope)
}

private inline fun Problem.staysInBounds(
    integers: IntRange,
    integerSign: (Int) -> Int,
    realSign: (Int) -> Int,
): Boolean {
    for (i in integers) {
        val sign = integerSign(i)
        if ((sign < 0 && intBounds.hasLower(i)) || (sign > 0 && intBounds.hasUpper(i))) return false
    }
    for (r in 0 until numRealVars) {
        val sign = realSign(r)
        if (sign < 0 && realLower[r] != Double.NEGATIVE_INFINITY) return false
        if (sign > 0 && realUpper[r] != Double.POSITIVE_INFINITY) return false
    }
    return true
}

// Also requires the direction to move no coordinate toward a declared bound.
private fun Problem.descends(objective: LinearObjective, ray: RationalSourceRay): Boolean {
    val direction = ray.reals
    if (direction.all { it.isZero } && ray.integers.all { it.isZero }) return false
    if (!staysInBounds(ray.integers.indices, { ray.integers[it].signum() }, { direction[it].signum() })) return false
    var descent = BigFraction.ZERO
    for (r in 0 until minOf(objective.realCoefficientValues.size, numRealVars)) {
        val coefficient = BigFraction.ofDouble(objective.realCoefficientValues[r]) ?: return false
        descent += coefficient * direction[r]
    }
    for (i in 0 until minOf(objective.intCoefficientValues.size, ray.integers.size)) {
        descent += BigFraction.ofLong(objective.intCoefficientValues[i]) * ray.integers[i]
    }
    return descent.signum() < 0
}

private fun Sample.holds(literal: Int): Boolean = Lit.evaluate(literal, boolValue(Lit.variable(literal)))

private fun Sample.exactValue(reference: Int): BigFraction = when {
    Term.isReal(reference) -> checkNotNull(exactReals)[Term.realVar(reference)]
    Term.isInt(reference) -> BigFraction.ofInteger(exactIntValue(Term.intVar(reference)))
    holds(Term.lit(reference)) -> BigFraction.ONE
    else -> BigFraction.ZERO
}

private fun within(value: BigFraction, lower: Double, upper: Double): Boolean {
    val lo = if (lower == Double.NEGATIVE_INFINITY) null else BigFraction.ofDouble(lower) ?: return false
    val hi = if (upper == Double.POSITIVE_INFINITY) null else BigFraction.ofDouble(upper) ?: return false
    return (lo == null || value >= lo) && (hi == null || value <= hi)
}

private fun Problem.keepsFactors(ray: SourceRay, scope: RealToleranceScope? = null): Boolean =
    factors.all { !ray.moves(it) || ray.keeps(it, scope) }

@Suppress("ReturnCount", "CyclomaticComplexMethod")
private fun SourceRay.keeps(factor: Factor, scope: RealToleranceScope?): Boolean {
    return when {
        factor is Linear -> (factor.isImplied && !point.holds(factor.activatorLit)) ||
            (factor.linearForm ?: checkNotNull(factor.guardedForm)).rows.all {
                keepsRow(it, sided = scope == null, linear = factor)
            }
        factor is Abs && scope != null -> keepsAbsolute(factor.storage as? AbsStorage.Coordinates ?: return false)
        factor is RealFiniteDomain && scope != null -> fixed(Term.ofRealVar(factor.variable))
        factor is AllDifferent && this is RationalSourceRay -> factor.isAffine && factor.keeps(this)
        factor is Power -> {
            val result = factor.result.reference()
            when (factor.exponent) {
                0 -> matches(result, 1.0) && fixed(result)
                1 -> follows(result, factor.base.reference())
                else -> false
            }
        }
        factor is Product -> {
            val choices = factor.finiteChoices
            if (choices != null) {
                val operand = Term.ofRealVar(choices.operand)
                if (!fixed(operand) || !choices.admit(point) { matches(operand, it) }) return false
            }
            keepsProduct(factor)
        }
        factor is ArrayMinMax -> keepsExtremum(factor, factor.isReal && scope != null && !scope.isExact(factor.result))
        factor is Element -> {
            if (!factor.isReal || !fixed(Term.ofIntVar(factor.idx))) return false
            val position = factor.position(point.intValue(factor.idx)) ?: return false
            val result = Term.ofRealVar(factor.result)
            if (factor.arrIsVars) follows(result, Term.ofRealVar(factor.realEntries[position]))
            else fixed(result) && matches(result, factor.realConstants[position])
        }
        else -> when (val form = factor.linearForm) {
            is LinearForm.Conjunction -> form.rows.all { keepsRow(it, sided = true) }
            is LinearForm.Disjunction -> form.rows.any { keepsRow(it, sided = true) }
            is LinearForm.Relaxation, null -> false
        }
    }
}

// Whether the operand takes a listed value and each guard says which one.
private inline fun ProductChoices.admit(point: Sample, matches: (Double) -> Boolean): Boolean {
    var admitted = false
    for (index in 0 until size) {
        val taken = matches(valueAt(index))
        admitted = admitted || taken
        if (hasGuards && point.holds(literalAt(index)) != taken) return false
    }
    return admitted
}

// Every operand stays on the envelope side within the slack, and one keeps the same slope as the result.
private fun ArrayMinMax.keepsExtremum(
    valueOf: (Int) -> BigFraction,
    rateOf: (Int) -> BigFraction,
    slack: BigFraction,
): Boolean {
    val value = valueOf(result)
    val slope = rateOf(result)
    val lowerSlack = slack.negated()
    var attaining = false
    fun admits(operand: BigFraction, operandRate: BigFraction): Boolean {
        val offset = if (max) value - operand else operand - value
        val rate = if (max) slope.compareTo(operandRate) else operandRate.compareTo(slope)
        if (rate == 0 && offset <= slack) attaining = true
        return rate >= 0 && offset >= lowerSlack
    }
    realConstant?.let { if (!admits(checkNotNull(BigFraction.ofDouble(it)), BigFraction.ZERO)) return false }
    for (operand in xs) if (!admits(valueOf(operand), rateOf(operand))) return false
    return attaining
}

// The sign of a row slope summed from `terms` products of a ray, with any slope within the rounding of their binary64
// sum read as level: tolerance semantics take the engine's reading of its own rows, and a ray the engine computed in
// binary64 levels a row only to that rounding.
private fun BigFraction.roundedSign(magnitude: BigFraction, terms: Int): Int {
    val rounding = magnitude * (BigFraction.ofDouble((terms + 4) * UNIT_ROUNDOFF) ?: return signum())
    return if (abs() <= rounding) 0 else signum()
}

// Only a non-strict real row can rely on the base-point check for its side. A false activator
// requires the complementary side, except for integral constants in the rational check.
private fun SourceRay.keepsRow(row: LinearRow, sided: Boolean, linear: Linear? = null): Boolean {
    val integral = row.constants is IntegralConstants
    if (this is RationalSourceRay && !integral && (linear == null || linear.boolLits.isNotEmpty())) return false
    val truth = row.activator == LinearRow.ALWAYS || point.boolValue(row.activator)
    val comparison = if (truth) row.relation else row.relation.complemented()
    val strict = if (truth) row.strict else !row.strict
    val freeIfReal = !sided && !strict && comparison != LinearOp.NE &&
        (truth || (this is RationalSourceRay && integral))
    return when (this) {
        is RationalSourceRay -> row.keepsRational(this, comparison, strict, freeIfReal)
        is NumericalSourceRay -> row.keepsNumerical(this, comparison, strict, freeIfReal)
    }
}

private fun LinearRow.keepsRational(
    ray: RationalSourceRay,
    comparison: LinearOp,
    strictSide: Boolean,
    freeIfReal: Boolean,
): Boolean {
    val point = ray.point
    val constants = constants
    var activity = BigFraction.ZERO
    var movement = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    var moving = 0
    var overReals = false
    for (index in 0 until size) {
        val reference = ref(index)
        val real = Term.isReal(reference)
        val slope = ray.rate(reference)
        val coefficient = when (constants) {
            is IntegralConstants -> BigFraction.ofInteger(constants.exactCoeff(index))
            is RealConstants -> constants.exactCoeff(index) ?: return false
        }
        val rate = coefficient * slope
        activity += coefficient * point.exactValue(reference)
        movement += rate
        magnitude += if (constants is RealConstants && real) {
            val source = constants.realCoefficients.exactMagnitudeAt(constants.localIndex(index)) ?: return false
            source * slope.abs()
        } else {
            rate.abs()
        }
        if ((real && constants is IntegralConstants) || (!real && !rate.isZero)) moving++
        overReals = overReals || real
    }
    val bound = when (constants) {
        is IntegralConstants -> BigFraction.ofInteger(constants.exactBound)

        is RealConstants -> {
            moving += constants.realCoefficients.sourceSize
            BigFraction.ofDouble(constants.bound) ?: return false
        }
    }
    val free = freeIfReal && overReals
    val sign = if (free) movement.roundedSign(magnitude, moving) else movement.signum()
    return comparison.keeps(activity.compareTo(bound), sign, strictSide, free)
}

// `side` is the sign of activity minus bound, `movement` that of its rate. A free row is read for its movement alone.
private fun LinearOp.keeps(side: Int, movement: Int, strict: Boolean, free: Boolean = false): Boolean = when (this) {
    LinearOp.LE -> (free || (if (strict) side < 0 else side <= 0)) && movement <= 0

    LinearOp.GE -> (free || (if (strict) side > 0 else side >= 0)) && movement >= 0

    LinearOp.EQ -> (free || side == 0) && movement == 0

    // A row that moves away from the excluded value never meets it.
    LinearOp.NE -> side != 0 && (movement == 0 || movement == side)
}

private fun AllDifferent.keeps(ray: RationalSourceRay): Boolean {
    val point = ray.point
    val reals = point.exactReals ?: return false
    val values = operands.map { it.value(point::exactIntValue, point::boolValue, reals::get) }
    val rates = operands.map { it.value({ id -> ray.integer(id).num }, { false }, ray.reals::get) - it.constant }
    val wanted = activator == LinearRow.ALWAYS || point.boolValue(activator)
    for (first in values.indices) {
        for (second in first + 1 until values.size) {
            val difference = values[first] - values[second]
            val rate = rates[first] - rates[second]
            if (wanted) {
                if (difference.isZero || (!rate.isZero && rate.signum() != difference.signum())) return false
            } else {
                // A finite set of affine collisions covers a ray only if a collision is permanent.
                if (difference.isZero && rate.isZero) return true
            }
        }
    }
    return wanted
}

// Pure binary64 / 64-bit integer counterpart of `provesUnboundedWithinTolerance`: verifies the base point under
// binary64 `MeasuredReal` tolerance semantics and checks every moved factor without exact rational arithmetic.
@Suppress("ReturnCount")
@InternalKlauseApi
fun Problem.provesNumericalUnboundedWithinTolerance(
    objective: LinearObjective,
    point: Sample,
    direction: DoubleArray,
    policy: SourceTolerance,
    cancellation: ExecutionControl = ExecutionControl.Never,
    integers: LongArray = LongArray(0),
): Boolean {
    if (policy.isExact) return false
    if (direction.size != numRealVars) return false
    if (integers.isNotEmpty() && integers.size != numIntVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars || point.numRealVars != numRealVars) {
        return false
    }
    if (direction.indices.any { !point.approximateRealValue(it).isFinite() || !direction[it].isFinite() }) return false
    val ray = NumericalSourceRay(point, direction, integers, policy.absolute.toDouble())
    return descendsNumerical(objective, ray) && keepsWithinTolerance(ray, policy, cancellation)
}

private class NumericalSourceRay(
    point: Sample,
    val reals: DoubleArray,
    val integers: LongArray,
    val slack: Double,
) : SourceRay(point) {
    fun integer(id: Int): Long = if (integers.isEmpty()) 0L else integers[id]

    fun rateD(reference: Int): Double = when {
        Term.isReal(reference) -> reals[Term.realVar(reference)]
        Term.isInt(reference) -> integer(Term.intVar(reference)).toDouble()
        else -> 0.0
    }

    override fun moves(factor: Factor): Boolean = factor.variables.reals.any { reals[it] != 0.0 } ||
        (integers.isNotEmpty() && factor.intVars.any { integers[it] != 0L })

    override fun fixed(reference: Int): Boolean = rateD(reference) == 0.0
    override fun matches(reference: Int, value: Double): Boolean = point.numericalValue(reference) == value
    override fun follows(result: Int, operand: Int): Boolean =
        point.numericalValue(result) == point.numericalValue(operand) && rateD(result) == rateD(operand)

    override fun keepsAbsolute(coordinates: AbsStorage.Coordinates): Boolean {
        val operand = point.numericalValue(coordinates.operandRef)
        val slope = rateD(coordinates.operandRef)
        return operand.sign * slope.sign >= 0.0 && rateD(coordinates.resultRef) == abs(slope)
    }

    override fun keepsProduct(factor: Product): Boolean {
        return if (factor.isInteger) {
            val a = point.intValue(factor.a)
            val b = point.intValue(factor.b)
            val r = point.intValue(factor.result)
            val da = integer(factor.a)
            val db = integer(factor.b)
            val dr = integer(factor.result)
            val prod = mulExactOrNull(a, b) ?: return false
            val t1 = mulExactOrNull(da, b) ?: return false
            val t2 = mulExactOrNull(a, db) ?: return false
            val sum = addExactOrNull(t1, t2) ?: return false
            prod == r && (da == 0L || db == 0L) && dr == sum
        } else {
            val a = point.numericalValue(factor.aRef)
            val b = point.numericalValue(factor.bRef)
            val r = point.numericalValue(factor.resultRef)
            val da = rateD(factor.aRef)
            val db = rateD(factor.bRef)
            val dr = rateD(factor.resultRef)
            if (da != 0.0 && db != 0.0) return false
            val arithmetic = ExactDoubleArithmetic()
            val prod = arithmetic.product(a, b)
            val productExact = !arithmetic.rounded && prod == r
            arithmetic.reset()
            val rate = arithmetic.sum(arithmetic.product(da, b), arithmetic.product(a, db))
            productExact && !arithmetic.rounded && dr == rate
        }
    }

    override fun keepsExtremum(factor: ArrayMinMax, tolerant: Boolean): Boolean = if (factor.isReal) {
        factor.keepsExtremumNumerical(this, if (tolerant) slack else 0.0)
    } else {
        factor.keepsIntExtremumNumerical(this)
    }
}

@Suppress("ReturnCount")
private fun Problem.descendsNumerical(objective: LinearObjective, ray: NumericalSourceRay): Boolean {
    val direction = ray.reals
    if (direction.all { it == 0.0 } && ray.integers.all { it == 0L }) return false
    if (!staysInBounds(ray.integers.indices, { ray.integers[it].sign }, { direction[it].sign.toInt() })) return false
    var descent = 0.0
    var magnitude = 0.0
    var terms = 0
    for (r in 0 until minOf(objective.realCoefficientValues.size, numRealVars)) {
        val coefficient = objective.realCoefficientValues[r]
        if (!coefficient.isFinite()) return false
        val term = coefficient * direction[r]
        if (!term.isFinite()) return false
        descent += term
        magnitude += abs(term)
        if (term != 0.0) terms++
    }
    for (i in 0 until minOf(objective.intCoefficientValues.size, ray.integers.size)) {
        val term = objective.intCoefficientValues[i].toDouble() * ray.integers[i].toDouble()
        if (!term.isFinite()) return false
        descent += term
        magnitude += abs(term)
        if (term != 0.0) terms++
    }
    return descent.isFinite() && magnitude.isFinite() &&
        descent < -(terms + 4) * UNIT_ROUNDOFF * magnitude - terms * Double.MIN_VALUE
}

@InternalKlauseApi
fun Sample.numericalValue(reference: Int): Double = when {
    Term.isReal(reference) -> approximateRealValue(Term.realVar(reference))
    Term.isInt(reference) -> intValue(Term.intVar(reference)).toDouble()
    holds(Term.lit(reference)) -> 1.0
    else -> 0.0
}

private fun ArrayMinMax.keepsExtremumNumerical(ray: NumericalSourceRay, slack: Double): Boolean {
    val value = ray.point.approximateRealValue(result)
    val slope = ray.reals[result]
    var attaining = false
    fun checkOperand(opVal: Double, opRate: Double): Boolean {
        val offset = if (max) value - opVal else opVal - value
        val rate = if (max) slope - opRate else opRate - slope
        val err = 4.0 * UNIT_ROUNDOFF * (abs(value) + abs(opVal))
        if (rate < 0.0 || offset < -slack - err) return false
        if (rate == 0.0 && offset + err <= slack) attaining = true
        return true
    }
    realConstant?.let { if (!checkOperand(it, 0.0)) return false }
    for (operand in xs) if (!checkOperand(ray.point.approximateRealValue(operand), ray.reals[operand])) return false
    return attaining
}

private fun ArrayMinMax.keepsIntExtremumNumerical(ray: NumericalSourceRay): Boolean {
    val value = ray.point.intValue(result)
    val slope = ray.integer(result)
    var attaining = false
    for (operand in xs) {
        val opVal = ray.point.intValue(operand)
        val opRate = ray.integer(operand)
        val offset = (if (max) subExactOrNull(value, opVal) else subExactOrNull(opVal, value)) ?: return false
        val rate = (if (max) subExactOrNull(slope, opRate) else subExactOrNull(opRate, slope)) ?: return false
        if (rate < 0L || offset < 0L) return false
        if (rate == 0L && offset == 0L) attaining = true
    }
    return attaining
}

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private fun LinearRow.keepsNumerical(
    ray: NumericalSourceRay,
    comparison: LinearOp,
    strictSide: Boolean,
    freeIfReal: Boolean,
): Boolean {
    val point = ray.point
    when (val c = constants) {
        is IntegerConstants -> {
            var overReals = false
            for (k in 0 until size) {
                if (Term.isReal(ref(k))) {
                    overReals = true
                    break
                }
            }
            if (!overReals) {
                var activity = 0L
                var movement = 0L
                for (k in 0 until size) {
                    val coeff = c.coeff(k)
                    val r = ref(k)
                    val value = when {
                        Term.isInt(r) -> point.intValue(Term.intVar(r))
                        point.holds(Term.lit(r)) -> 1L
                        else -> 0L
                    }
                    val rate = if (Term.isInt(r)) ray.integer(Term.intVar(r)) else 0L
                    val term = mulExactOrNull(coeff, value) ?: return false
                    activity = addExactOrNull(activity, term) ?: return false
                    val move = mulExactOrNull(coeff, rate) ?: return false
                    movement = addExactOrNull(movement, move) ?: return false
                }
                return comparison.keeps(activity.compareTo(c.bound), movement.sign, strictSide)
            }
            return keepsRealRowNumerical(
                ray, comparison, strictSide, freeIfReal, c.bound.toDouble(),
                termCount = size,
            ) { emit ->
                for (k in 0 until size) emit(ref(k), c.coeff(k).toDouble())
            }
        }
        is RealConstants -> {
            if (!c.bound.isFinite()) return false
            return keepsRealRowNumerical(
                ray, comparison, strictSide, freeIfReal, c.bound,
                termCount = c.sourceSize,
            ) { emit ->
                for (k in 0 until size) {
                    val r = ref(k)
                    c.forEachSource(k) { emit(r, it) }
                }
            }
        }
        else -> return false
    }
}

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private inline fun keepsRealRowNumerical(
    ray: NumericalSourceRay,
    comparison: LinearOp,
    strictSide: Boolean,
    freeIfReal: Boolean,
    bound: Double,
    termCount: Int,
    forEachContribution: ((Int, Double) -> Unit) -> Unit,
): Boolean {
    var activity = 0.0
    var actMag = abs(bound)
    var slope = 0.0
    var slopeMag = 0.0
    var nonzeroSlopeTerms = 0
    var lastNonzeroSlopeSign = 0
    var slopeUnderflow = false
    var overReals = false
    var valid = true
    forEachContribution { r, coeff ->
        if (!valid) return@forEachContribution
        if (!coeff.isFinite()) {
            valid = false
            return@forEachContribution
        }
        val valTerm = coeff * ray.point.numericalValue(r)
        val rate = ray.rateD(r)
        val rateTerm = coeff * rate
        if (!valTerm.isFinite() || !rateTerm.isFinite()) {
            valid = false
            return@forEachContribution
        }
        activity += valTerm
        actMag += abs(valTerm)
        slope += rateTerm
        slopeMag += abs(rateTerm)
        if (coeff != 0.0 && rate != 0.0) {
            nonzeroSlopeTerms++
            lastNonzeroSlopeSign = if ((coeff > 0.0) == (rate > 0.0)) 1 else -1
            if (abs(rateTerm) < MIN_NORMAL) slopeUnderflow = true
        }
        if (Term.isReal(r)) overReals = true
    }
    if (!valid || !activity.isFinite() || !actMag.isFinite() || !slope.isFinite() || !slopeMag.isFinite()) return false
    val free = freeIfReal && overReals
    val slopeErr = (termCount + 4) * UNIT_ROUNDOFF * slopeMag
    val actErr = (termCount + 4) * UNIT_ROUNDOFF * actMag + termCount * Double.MIN_VALUE
    if (!slopeErr.isFinite() || !actErr.isFinite()) return false
    val sign = when {
        nonzeroSlopeTerms == 0 -> 0
        nonzeroSlopeTerms == 1 -> lastNonzeroSlopeSign
        slopeUnderflow -> return false
        free -> if (abs(slope) <= slopeErr) 0 else slope.sign.toInt()
        abs(slope) > slopeErr + termCount * Double.MIN_VALUE -> slope.sign.toInt()
        else -> return false
    }
    return when (comparison) {
        LinearOp.LE -> (free || if (strictSide) activity + actErr < bound else activity + actErr <= bound) && sign <= 0
        LinearOp.GE -> (free || if (strictSide) activity - actErr > bound else activity - actErr >= bound) && sign >= 0
        LinearOp.EQ -> (free || (activity == bound && actErr == 0.0)) && sign == 0
        LinearOp.NE -> (activity + actErr < bound && sign <= 0) || (activity - actErr > bound && sign >= 0)
    }
}
