package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.AbsStorage
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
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
import com.eignex.klause.ir.RealConsts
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
import com.eignex.util.numbers.BIG_ONE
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
internal fun Problem.provesUnbounded(objective: LinearObjective, point: Sample, direction: List<BigFraction>): Boolean {
    val reals = point.exactReals ?: return false
    if (reals.size != numRealVars || direction.size != numRealVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars) return false
    if (reals.indices.any { !within(reals[it], realLower[it], realUpper[it]) }) return false
    val ray = SourceRay(direction)
    if (!descends(objective, ray)) return false
    return factors.all { factor -> !ray.moves(factor) || keeps(factor, point, ray) }
}

// A step along a ray: a rational rate for every real and an integral one for every integer. Booleans never move, and an
// empty integer part keeps every integer fixed.
private class SourceRay(val reals: List<BigFraction>, val integers: List<BigFraction> = emptyList()) {
    fun integer(id: Int): BigFraction = if (integers.isEmpty()) BigFraction.ZERO else integers[id]

    fun rate(reference: Int): BigFraction = when {
        Term.isReal(reference) -> reals[Term.realVar(reference)]
        Term.isInt(reference) -> integer(Term.intVar(reference))
        else -> BigFraction.ZERO
    }

    fun moves(factor: Factor): Boolean = factor.variables.reals.any { !reals[it].isZero } ||
        (integers.isNotEmpty() && factor.intVars.any { !integers[it].isZero })
}

// point must hold every relation within the absolute slack alone, and moving along direction must never grow a
// residual: a row's activity moves only toward its bound side, an absolute value keeps its operand's sign along
// the ray, a finite membership does not move. A non-strict row slope within the rounding of its binary64 sum reads as
// level. A relation this check cannot read is read exactly. A float point without exact coordinates is read at its
// binary64 values. Integers move by the integral steps in `integers`, and a relation over integers alone is always read
// exactly, so its slope gets no rounding.
internal fun Problem.provesUnboundedWithinTolerance(
    objective: LinearObjective,
    point: Sample,
    direction: List<BigFraction>,
    policy: SourceTolerance,
    cancellation: ExecutionControl = ExecutionControl.Never,
    integers: List<BigFraction> = emptyList(),
): Boolean {
    if (policy.isExact) return false
    if (integers.isNotEmpty() && (integers.size != numIntVars || integers.any { !it.isInteger })) return false
    val located = if (point.exactReals == null) point.exactly() ?: return false else point
    val reals = checkNotNull(located.exactReals)
    if (reals.size != numRealVars || direction.size != numRealVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars) return false
    val ray = SourceRay(direction, integers)
    if (!descends(objective, ray)) return false
    val scope = RealToleranceScope.of(this)
    val base = scope.verify(this, located, SourceTolerance(policy.absolute), cancellation, integerRows = true)
    if (base !is Verification.Accepted) return false
    val slack = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    return factors.all { factor ->
        when {
            !ray.moves(factor) -> true
            factor is ArrayMinMax && factor.isReal -> factor.keepsExtremum(
                reals::get, direction::get, if (scope.isExact(factor.result)) BigFraction.ZERO else slack,
            )
            else -> keepsWithinTolerance(factor, located, ray)
        }
    }
}

// Also requires the direction to move no coordinate toward a declared bound.
private fun Problem.descends(objective: LinearObjective, ray: SourceRay): Boolean {
    val direction = ray.reals
    if (direction.all { it.isZero } && ray.integers.all { it.isZero }) return false
    for (i in ray.integers.indices) {
        val sign = ray.integers[i].signum()
        if ((sign < 0 && intBounds.hasLower(i)) || (sign > 0 && intBounds.hasUpper(i))) return false
    }
    for (r in 0 until numRealVars) {
        if (direction[r].signum() < 0 && realLower[r] != Double.NEGATIVE_INFINITY) return false
        if (direction[r].signum() > 0 && realUpper[r] != Double.POSITIVE_INFINITY) return false
    }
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

private fun Sample.exactValue(reference: Int): BigFraction = when {
    Term.isReal(reference) -> checkNotNull(exactReals)[Term.realVar(reference)]
    Term.isInt(reference) -> BigFraction.of(exactIntValue(Term.intVar(reference)), BIG_ONE)
    Lit.evaluate(Term.lit(reference), boolValue(Lit.variable(Term.lit(reference)))) -> BigFraction.ONE
    else -> BigFraction.ZERO
}

private fun keepsWithinTolerance(factor: Factor, point: Sample, ray: SourceRay): Boolean {
    return when (factor) {
        is Linear -> factor.keepsLinear(point, ray, sided = false)
        is Abs -> {
            val coordinates = factor.storage as? AbsStorage.Coordinates ?: return false
            val operand = point.exactValue(coordinates.operandRef)
            val slope = ray.rate(coordinates.operandRef)
            val sign = when {
                operand.signum() >= 0 && slope.signum() >= 0 -> BigFraction.ONE
                operand.signum() <= 0 && slope.signum() <= 0 -> BigFraction.MINUS_ONE
                else -> return false
            }
            ray.rate(coordinates.resultRef) == sign * slope
        }
        is RealFiniteDomain -> ray.reals[factor.variable].isZero
        else -> keeps(factor, point, ray)
    }
}

private fun within(value: BigFraction, lower: Double, upper: Double): Boolean {
    val lo = if (lower == Double.NEGATIVE_INFINITY) null else BigFraction.ofDouble(lower) ?: return false
    val hi = if (upper == Double.POSITIVE_INFINITY) null else BigFraction.ofDouble(upper) ?: return false
    return (lo == null || value >= lo) && (hi == null || value <= hi)
}

private fun keeps(factor: Factor, point: Sample, ray: SourceRay): Boolean {
    val reals = checkNotNull(point.exactReals)
    val direction = ray.reals
    return when (factor) {
        is AllDifferent -> factor.isAffine && factor.keeps(point, ray)
        is Linear -> factor.keepsLinear(point, ray, sided = true)

        is Power -> {
            val base = factor.base.reference()
            val result = factor.result.reference()
            when (factor.exponent) {
                0 -> point.exactValue(result) == BigFraction.ONE && ray.rate(result).isZero
                1 -> point.exactValue(result) == point.exactValue(base) && ray.rate(result) == ray.rate(base)
                else -> false
            }
        }

        is Product -> {
            val choices = factor.finiteChoices
            if (choices != null) {
                if (!direction[choices.operand].isZero) return false
                var admitted = false
                for (index in 0 until choices.size) {
                    val matches = reals[choices.operand] == BigFraction.ofDouble(choices.valueAt(index))
                    admitted = admitted || matches
                    if (choices.hasGuards) {
                        val literal = choices.literalAt(index)
                        if (Lit.evaluate(literal, point.boolValue(Lit.variable(literal))) != matches) return false
                    }
                }
                if (!admitted) return false
            }
            val a = point.exactValue(factor.aRef)
            val b = point.exactValue(factor.bRef)
            val da = ray.rate(factor.aRef)
            val db = ray.rate(factor.bRef)
            a * b == point.exactValue(factor.resultRef) && (da * db).isZero &&
                ray.rate(factor.resultRef) == da * b + a * db
        }

        is ArrayMinMax -> if (factor.isReal) {
            factor.keepsExtremum(reals::get, direction::get, BigFraction.ZERO)
        } else {
            factor.keepsExtremum({ point.exactValue(Term.ofIntVar(it)) }, ray::integer, BigFraction.ZERO)
        }

        is Element -> {
            if (!factor.isReal) return false
            val position = factor.position(point.intValue(factor.idx)) ?: return false
            val selected = if (factor.arrIsVars) reals[factor.realEntries[position]]
            else BigFraction.ofDouble(factor.realConstants[position]) ?: return false
            val slope = if (factor.arrIsVars) direction[factor.realEntries[position]] else BigFraction.ZERO
            // The selected entry changes with the index.
            ray.integer(factor.idx).isZero &&
                reals[factor.result] == selected && direction[factor.result] == slope
        }

        else -> when (val form = factor.linearForm) {
            is LinearForm.Conjunction -> form.rows.all { it.keeps(point, ray) }
            is LinearForm.Disjunction -> form.rows.any { it.keeps(point, ray) }
            is LinearForm.Relaxation, null -> false
        }
    }
}

private fun Power.Coordinate.reference(): Int = when (this) {
    is Power.Coordinate.Integer -> Term.ofIntVar(id.index)
    is Power.Coordinate.Real -> Term.ofRealVar(id.index)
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
    realConstant?.let {
        val literal = checkNotNull(BigFraction.ofDouble(it))
        val offset = if (max) value - literal else literal - value
        val rate = if (max) slope.signum() else -slope.signum()
        if (rate < 0 || offset < lowerSlack) return false
        if (rate == 0 && offset <= slack) attaining = true
    }
    for (operand in xs) {
        val offset = if (max) value - valueOf(operand) else valueOf(operand) - value
        val rate = if (max) slope.compareTo(rateOf(operand)) else rateOf(operand).compareTo(slope)
        if (rate < 0 || offset < lowerSlack) return false
        if (rate == 0 && offset <= slack) attaining = true
    }
    return attaining
}

private fun rowKeeps(
    intVars: IntArray,
    intCoefficients: RealConsts,
    realVars: IntArray,
    realCoefficients: RealConsts,
    op: LinearOp,
    bound: Double,
    strict: Boolean,
    point: Sample,
    ray: SourceRay,
    sided: Boolean = true,
): Boolean {
    val reals = checkNotNull(point.exactReals)
    val direction = ray.reals
    var activity = BigFraction.ZERO
    var slope = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    var movingIntegers = 0
    for (i in intVars.indices) {
        val coefficient = intCoefficients.exactAt(i) ?: return false
        val rate = coefficient * ray.integer(intVars[i])
        activity += coefficient * BigFraction.of(point.exactIntValue(intVars[i]), BIG_ONE)
        slope += rate
        magnitude += rate.magnitude()
        if (!rate.isZero) movingIntegers++
    }
    for (j in realVars.indices) {
        val coefficient = realCoefficients.exactAt(j) ?: return false
        val rate = coefficient * direction[realVars[j]]
        activity += coefficient * reals[realVars[j]]
        slope += rate
        magnitude += if (realCoefficients.sourceSize != realCoefficients.size) {
            val sourceMagnitude = realCoefficients.exactMagnitudeAt(j) ?: return false
            sourceMagnitude * direction[realVars[j]].magnitude()
        } else {
            rate.magnitude()
        }
    }
    val rhs = BigFraction.ofDouble(bound) ?: return false
    val side = activity.compareTo(rhs)
    // Unsided, a non-strict row is read for its movement alone; strict rows and disequalities hold exactly.
    val free = !sided && !strict && realVars.isNotEmpty()
    val sign = if (free) slope.roundedSign(magnitude, movingIntegers + realCoefficients.sourceSize) else slope.signum()
    return when (op) {
        LinearOp.LE -> (free || (if (strict) side < 0 else side <= 0)) && sign <= 0
        LinearOp.GE -> (free || (if (strict) side > 0 else side >= 0)) && sign >= 0
        LinearOp.EQ -> (free || side == 0) && sign == 0
        LinearOp.NE -> side != 0 && (slope.isZero || slope.signum() == side)
    }
}

// The sign of a row slope summed from `terms` products of a ray, with any slope within the rounding of their binary64
// sum read as level: tolerance semantics take the engine's reading of its own rows, and a ray the engine computed in
// binary64 levels a row only to that rounding.
private fun BigFraction.roundedSign(magnitude: BigFraction, terms: Int): Int {
    val rounding = magnitude * (BigFraction.ofDouble((terms + 4) * UNIT_ROUNDOFF) ?: return signum())
    return if (magnitude() <= rounding) 0 else signum()
}

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun Linear.keepsLinear(point: Sample, ray: SourceRay, sided: Boolean): Boolean {
    if (isImplied && !Lit.evaluate(activatorLit, point.boolValue(Lit.variable(activatorLit)))) return true
    val rows = (linearForm ?: checkNotNull(guardedForm)).rows
    return rows.all { row ->
        when (val c = row.constants) {
            is IntegralConstants -> row.keeps(point, ray, sided)
            is RealConstants -> {
                if (boolLits.isNotEmpty()) return false
                val truth = row.activator == LinearRow.ALWAYS || point.boolValue(row.activator)
                val op = if (truth) row.relation else row.relation.complemented()
                val strictSide = if (truth) c.strict else !c.strict
                val rowSided = sided || (row.activator != LinearRow.ALWAYS && !truth)
                rowKeeps(
                    vars, c.intCoefficients, realVars, c.realCoefficients,
                    op, c.bound, strictSide, point, ray, rowSided,
                )
            }
        }
    }
}

private fun LinearRow.keeps(point: Sample, ray: SourceRay, sided: Boolean = true): Boolean {
    val constants = constants as? IntegralConstants ?: return false
    var activity = BigFraction.ZERO
    var movement = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    var moving = 0
    var overReals = false
    if (point.exactReals == null) return false
    for (index in 0 until size) {
        val coefficient = BigFraction.of(constants.exactCoeff(index), BIG_ONE)
        val reference = ref(index)
        val rate = coefficient * ray.rate(reference)
        activity += coefficient * point.exactValue(reference)
        movement += rate
        magnitude += rate.magnitude()
        if (Term.isReal(reference) || !rate.isZero) moving++
        overReals = overReals || Term.isReal(reference)
    }
    val bound = BigFraction.of(constants.exactBound, BIG_ONE)
    val truth = activator == LinearRow.ALWAYS || point.boolValue(activator)
    val comparison = if (truth) relation else relation.complemented()
    val strictSide = if (truth) strict else !strict
    val free = !sided && !strictSide && overReals
    val sign = if (free) movement.roundedSign(magnitude, moving) else movement.signum()
    return when (comparison) {
        LinearOp.LE -> (free || (if (strictSide) activity < bound else activity <= bound)) && sign <= 0
        LinearOp.GE -> (free || (if (strictSide) activity > bound else activity >= bound)) && sign >= 0
        LinearOp.EQ -> (free || activity == bound) && sign == 0
        // A row that moves away from the excluded value never meets it.
        LinearOp.NE -> activity != bound &&
            (movement.isZero || movement.signum() == activity.compareTo(bound))
    }
}

private fun AllDifferent.keeps(point: Sample, ray: SourceRay): Boolean {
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
internal fun Problem.provesNumericalUnboundedWithinTolerance(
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
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars || point.reals.size != numRealVars) {
        return false
    }
    if (point.reals.any { !it.isFinite() } || direction.any { !it.isFinite() }) return false
    val ray = NumericalSourceRay(direction, integers)
    if (!descendsNumerical(objective, ray)) return false
    val scope = RealToleranceScope.of(this)
    val base = scope.verify(this, point, SourceTolerance(policy.absolute), cancellation, integerRows = true)
    if (base !is Verification.Accepted) return false
    val slack = policy.absolute.toDouble()
    if (!slack.isFinite()) return false
    return factors.all { factor ->
        when {
            !ray.moves(factor) -> true
            factor is ArrayMinMax && factor.isReal -> factor.keepsExtremumNumerical(
                point.reals::get, direction::get, if (scope.isExact(factor.result)) 0.0 else slack,
            )
            else -> keepsNumericalWithinTolerance(factor, point, ray)
        }
    }
}

private class NumericalSourceRay(val reals: DoubleArray, val integers: LongArray = LongArray(0)) {
    fun integer(id: Int): Long = if (integers.isEmpty()) 0L else integers[id]

    fun rateD(reference: Int): Double = when {
        Term.isReal(reference) -> reals[Term.realVar(reference)]
        Term.isInt(reference) -> integer(Term.intVar(reference)).toDouble()
        else -> 0.0
    }

    fun moves(factor: Factor): Boolean = factor.variables.reals.any { reals[it] != 0.0 } ||
        (integers.isNotEmpty() && factor.intVars.any { integers[it] != 0L })
}

@Suppress("ReturnCount")
private fun Problem.descendsNumerical(objective: LinearObjective, ray: NumericalSourceRay): Boolean {
    val direction = ray.reals
    if (direction.all { it == 0.0 } && ray.integers.all { it == 0L }) return false
    for (i in ray.integers.indices) {
        val step = ray.integers[i]
        if ((step < 0L && intBounds.hasLower(i)) || (step > 0L && intBounds.hasUpper(i))) return false
    }
    for (r in 0 until numRealVars) {
        if (direction[r] < 0.0 && realLower[r] != Double.NEGATIVE_INFINITY) return false
        if (direction[r] > 0.0 && realUpper[r] != Double.POSITIVE_INFINITY) return false
    }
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

private fun Sample.numericalValue(reference: Int): Double = when {
    Term.isReal(reference) -> reals[Term.realVar(reference)]
    Term.isInt(reference) -> intValue(Term.intVar(reference)).toDouble()
    Lit.evaluate(Term.lit(reference), boolValue(Lit.variable(Term.lit(reference)))) -> 1.0
    else -> 0.0
}

@Suppress("ReturnCount", "CyclomaticComplexMethod")
private fun keepsNumericalWithinTolerance(factor: Factor, point: Sample, ray: NumericalSourceRay): Boolean =
    when (factor) {
        is Linear -> factor.keepsLinearNumerical(point, ray, sided = false)
        is Abs -> {
            val coordinates = factor.storage as? AbsStorage.Coordinates ?: return false
            val operand = point.numericalValue(coordinates.operandRef)
            val slope = ray.rateD(coordinates.operandRef)
            val sign = when {
                operand >= 0.0 && slope >= 0.0 -> 1.0
                operand <= 0.0 && slope <= 0.0 -> -1.0
                else -> return false
            }
            ray.rateD(coordinates.resultRef) == sign * slope
        }
        is RealFiniteDomain -> ray.reals[factor.variable] == 0.0
        else -> keepsNumericalExact(factor, point, ray)
    }

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private fun keepsNumericalExact(factor: Factor, point: Sample, ray: NumericalSourceRay): Boolean = when (factor) {
    is Linear -> factor.keepsLinearNumerical(point, ray, sided = true)
    is Power -> {
        val base = factor.base.reference()
        val result = factor.result.reference()
        when (factor.exponent) {
            0 -> point.numericalValue(result) == 1.0 && ray.rateD(result) == 0.0
            1 -> point.numericalValue(result) == point.numericalValue(base) && ray.rateD(result) == ray.rateD(base)
            else -> false
        }
    }
    is Product -> {
        val choices = factor.finiteChoices
        if (choices != null) {
            if (ray.reals[choices.operand] != 0.0) return false
            var admitted = false
            for (index in 0 until choices.size) {
                val matches = point.reals[choices.operand] == choices.valueAt(index)
                admitted = admitted || matches
                if (choices.hasGuards) {
                    val literal = choices.literalAt(index)
                    if (Lit.evaluate(literal, point.boolValue(Lit.variable(literal))) != matches) return false
                }
            }
            if (!admitted) return false
        }
        if (factor.isInteger) {
            val a = point.intValue(factor.a)
            val b = point.intValue(factor.b)
            val r = point.intValue(factor.result)
            val da = ray.integer(factor.a)
            val db = ray.integer(factor.b)
            val dr = ray.integer(factor.result)
            val prod = mulExactOrNull(a, b) ?: return false
            val t1 = mulExactOrNull(da, b) ?: return false
            val t2 = mulExactOrNull(a, db) ?: return false
            val sum = addExactOrNull(t1, t2) ?: return false
            prod == r && (da == 0L || db == 0L) && dr == sum
        } else {
            val a = point.numericalValue(factor.aRef)
            val b = point.numericalValue(factor.bRef)
            val r = point.numericalValue(factor.resultRef)
            val da = ray.rateD(factor.aRef)
            val db = ray.rateD(factor.bRef)
            val dr = ray.rateD(factor.resultRef)
            if (da != 0.0 && db != 0.0) return false
            val arithmetic = ExactDoubleArithmetic()
            val prod = arithmetic.product(a, b)
            val productExact = !arithmetic.rounded && prod == r
            arithmetic.reset()
            val rate = arithmetic.sum(arithmetic.product(da, b), arithmetic.product(a, db))
            productExact && !arithmetic.rounded && dr == rate
        }
    }
    is ArrayMinMax -> if (factor.isReal) {
        factor.keepsExtremumNumerical(point.reals::get, ray.reals::get, 0.0)
    } else {
        factor.keepsIntExtremumNumerical(point::intValue, ray::integer)
    }
    is Element -> {
        if (!factor.isReal) return false
        val position = factor.position(point.intValue(factor.idx)) ?: return false
        val selected = if (factor.arrIsVars) point.reals[factor.realEntries[position]]
        else factor.realConstants[position]
        val slope = if (factor.arrIsVars) ray.reals[factor.realEntries[position]] else 0.0
        ray.integer(factor.idx) == 0L && point.reals[factor.result] == selected && ray.reals[factor.result] == slope
    }
    else -> when (val form = factor.linearForm) {
        is LinearForm.Conjunction -> form.rows.all { it.keepsNumerical(point, ray) }
        is LinearForm.Disjunction -> form.rows.any { it.keepsNumerical(point, ray) }
        is LinearForm.Relaxation, null -> false
    }
}

private fun ArrayMinMax.keepsExtremumNumerical(
    valueOf: (Int) -> Double,
    rateOf: (Int) -> Double,
    slack: Double,
): Boolean {
    val value = valueOf(result)
    val slope = rateOf(result)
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
    for (operand in xs) if (!checkOperand(valueOf(operand), rateOf(operand))) return false
    return attaining
}

private fun ArrayMinMax.keepsIntExtremumNumerical(
    valueOf: (Int) -> Long,
    rateOf: (Int) -> Long,
): Boolean {
    val value = valueOf(result)
    val slope = rateOf(result)
    var attaining = false
    for (operand in xs) {
        val opVal = valueOf(operand)
        val opRate = rateOf(operand)
        val offset = (if (max) subExactOrNull(value, opVal) else subExactOrNull(opVal, value)) ?: return false
        val rate = (if (max) subExactOrNull(slope, opRate) else subExactOrNull(opRate, slope)) ?: return false
        if (rate < 0L || offset < 0L) return false
        if (rate == 0L && offset == 0L) attaining = true
    }
    return attaining
}

private fun Linear.keepsLinearNumerical(point: Sample, ray: NumericalSourceRay, sided: Boolean): Boolean {
    if (isImplied && !Lit.evaluate(activatorLit, point.boolValue(Lit.variable(activatorLit)))) return true
    val rows = (linearForm ?: checkNotNull(guardedForm)).rows
    return rows.all { row -> row.keepsNumerical(point, ray, sided) }
}

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private fun LinearRow.keepsNumerical(
    point: Sample,
    ray: NumericalSourceRay,
    sided: Boolean = true,
): Boolean {
    val truth = activator == LinearRow.ALWAYS || point.boolValue(activator)
    val comparison = if (truth) relation else relation.complemented()
    val strictSide = if (truth) strict else !strict
    val rowSided = sided || (activator != LinearRow.ALWAYS && !truth)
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
                        Lit.evaluate(Term.lit(r), point.boolValue(Lit.variable(Term.lit(r)))) -> 1L
                        else -> 0L
                    }
                    val rate = if (Term.isInt(r)) ray.integer(Term.intVar(r)) else 0L
                    val term = mulExactOrNull(coeff, value) ?: return false
                    activity = addExactOrNull(activity, term) ?: return false
                    val move = mulExactOrNull(coeff, rate) ?: return false
                    movement = addExactOrNull(movement, move) ?: return false
                }
                val side = activity.compareTo(c.bound)
                val moveSign = movement.sign
                return when (comparison) {
                    LinearOp.LE -> (if (strictSide) side < 0 else side <= 0) && moveSign <= 0
                    LinearOp.GE -> (if (strictSide) side > 0 else side >= 0) && moveSign >= 0
                    LinearOp.EQ -> side == 0 && moveSign == 0
                    LinearOp.NE -> side != 0 && (moveSign == 0 || moveSign == side.sign)
                }
            }
            return keepsRealRowNumerical(
                point, ray, comparison, strictSide, rowSided, c.bound.toDouble(),
                termCount = size,
            ) { emit ->
                for (k in 0 until size) emit(ref(k), c.coeff(k).toDouble())
            }
        }
        is RealConstants -> {
            if (!c.bound.isFinite()) return false
            return keepsRealRowNumerical(
                point, ray, comparison, strictSide, rowSided, c.bound,
                termCount = c.sourceSize,
            ) { emit ->
                for (k in 0 until size) {
                    val rc = c.coefficientsAt(k)
                    val local = c.localIndex(k)
                    val start = rc.sourceStart(local)
                    val end = if (local + 1 < rc.size) rc.sourceStart(local + 1) else rc.sourceSize
                    val r = ref(k)
                    for (pos in start until end) emit(r, rc.sourceAt(pos))
                }
            }
        }
        else -> return false
    }
}

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private inline fun keepsRealRowNumerical(
    point: Sample,
    ray: NumericalSourceRay,
    comparison: LinearOp,
    strictSide: Boolean,
    rowSided: Boolean,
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
        val valTerm = coeff * point.numericalValue(r)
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
    val free = !rowSided && !strictSide && comparison != LinearOp.NE && overReals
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
