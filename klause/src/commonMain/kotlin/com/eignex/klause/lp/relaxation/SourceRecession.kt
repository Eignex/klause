package com.eignex.klause.lp.relaxation

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFiniteDomain
import com.eignex.klause.factor.arithmetic.RealLinearInterval
import com.eignex.klause.factor.arithmetic.ReifiedRealLinear
import com.eignex.klause.factor.arithmetic.indicatedLinearForm
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.complemented
import com.eignex.klause.lp.engine.UNIT_ROUNDOFF
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

// direction moves only reals, so integrality holds along the ray. Reads the factors, not an LP built from
// them: every real bound and factor over a moved real must hold exactly at point and along point + t·direction
// for all t ≥ 0, and the objective must strictly decrease. An unreadable factor over a moved real declines.
// Discrete-only factors are not re-checked: point is a leaf assignment the search found consistent.
internal fun Problem.provesUnbounded(objective: LinearObjective, point: Sample, direction: List<BigFraction>): Boolean {
    val reals = point.exactReals ?: return false
    if (reals.size != numRealVars || direction.size != numRealVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars) return false
    if (reals.indices.any { !within(reals[it], realLower[it], realUpper[it]) }) return false
    if (!descends(objective, direction)) return false
    return factors.all { factor ->
        factor.variables.reals.all { direction[it].isZero } || keeps(factor, point, direction)
    }
}

// point must hold every relation within the absolute slack alone, and moving along direction must never grow a
// residual: a row's activity moves only toward its bound side, an absolute value keeps its operand's sign along
// the ray, a finite membership does not move. A non-strict row slope within the rounding of its binary64 sum reads as
// level. A relation this check cannot read is read exactly. A float point without exact coordinates is read at its
// binary64 values.
internal fun Problem.provesUnboundedWithinTolerance(
    objective: LinearObjective,
    point: Sample,
    direction: List<BigFraction>,
    policy: SourceTolerance,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Boolean {
    if (policy.isExact) return false
    val reals = point.exactReals ?: point.reals.map { BigFraction.ofDouble(it) ?: return false }
    val located = if (point.exactReals == null) point.copy(exactReals = reals) else point
    if (reals.size != numRealVars || direction.size != numRealVars) return false
    if (point.numIntVars != numIntVars || point.numBoolVars != numBoolVars) return false
    if (!descends(objective, direction)) return false
    val scope = RealToleranceScope.of(this)
    val base = scope.verify(this, located, SourceTolerance(policy.absolute), cancellation, integerRows = true)
    if (base !is Verification.Accepted) return false
    val slack = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    return factors.all { factor ->
        when {
            factor.variables.reals.all { direction[it].isZero } -> true
            factor is ArrayMinMax && factor.isReal -> factor.keepsExtremum(
                reals, direction, if (scope.isExact(factor.result)) BigFraction.ZERO else slack,
            )
            else -> keepsWithinTolerance(factor, located, direction)
        }
    }
}

// Also requires the direction to move no real toward a declared bound.
private fun Problem.descends(objective: LinearObjective, direction: List<BigFraction>): Boolean {
    if (direction.all { it.isZero }) return false
    for (r in 0 until numRealVars) {
        if (direction[r].signum() < 0 && realLower[r] != Double.NEGATIVE_INFINITY) return false
        if (direction[r].signum() > 0 && realUpper[r] != Double.POSITIVE_INFINITY) return false
    }
    var descent = BigFraction.ZERO
    for (r in 0 until minOf(objective.realCoefficientValues.size, numRealVars)) {
        val coefficient = BigFraction.ofDouble(objective.realCoefficientValues[r]) ?: return false
        descent += coefficient * direction[r]
    }
    return descent.signum() < 0
}

private fun keepsWithinTolerance(factor: Factor, point: Sample, direction: List<BigFraction>): Boolean {
    val reals = checkNotNull(point.exactReals)
    factor.indicatedLinearForm?.let { indicator ->
        return point.exactIntValue(indicator.indicator) != bigIntOf(indicator.trigger) ||
            indicator.form.rows.all { it.keeps(point, direction, sided = false) }
    }
    return when (factor) {
        is ExactLinear -> factor.keeps(point, direction, sided = false)
        is ExactLinearInterval -> factor.linearForm.rows.all { it.keeps(point, direction, sided = false) }
        is RealLinearInterval -> factor.keeps(point, direction, sided = false)
        is Linear -> factor.keepsLinear(point, direction, sided = false)
        is Abs -> {
            if (!factor.isReal) return false
            val operand = reals[factor.operand]
            val slope = direction[factor.operand]
            val sign = when {
                operand.signum() >= 0 && slope.signum() >= 0 -> BigFraction.ONE
                operand.signum() <= 0 && slope.signum() <= 0 -> BigFraction.MINUS_ONE
                else -> return false
            }
            direction[factor.result] == sign * slope
        }
        is RealFiniteDomain -> direction[factor.variable].isZero
        else -> keeps(factor, point, direction)
    }
}

private fun within(value: BigFraction, lower: Double, upper: Double): Boolean {
    val lo = if (lower == Double.NEGATIVE_INFINITY) null else BigFraction.ofDouble(lower) ?: return false
    val hi = if (upper == Double.POSITIVE_INFINITY) null else BigFraction.ofDouble(upper) ?: return false
    return (lo == null || value >= lo) && (hi == null || value <= hi)
}

private fun keeps(factor: Factor, point: Sample, direction: List<BigFraction>): Boolean {
    val reals = checkNotNull(point.exactReals)
    factor.indicatedLinearForm?.let { indicator ->
        return point.exactIntValue(indicator.indicator) != bigIntOf(indicator.trigger) ||
            indicator.form.rows.all { it.keeps(point, direction) }
    }
    return when (factor) {
        is AllDifferent -> factor.isAffine && factor.keeps(point, direction)
        is ExactLinear -> factor.keeps(point, direction)
        is ExactLinearInterval -> factor.linearForm.rows.all { it.keeps(point, direction) }
        is RealLinearInterval -> factor.keeps(point, direction, sided = true)
        is Linear -> factor.keepsLinear(point, direction, sided = true)

        // The Boolean's pin selects the atom or its exact complement, which flips the side and the strictness.
        is ReifiedRealLinear -> {
            val holds = point.boolValue(factor.aux)
            val op = when {
                holds -> factor.op
                factor.op == LinearOp.LE -> LinearOp.GE
                else -> LinearOp.LE
            }
            rowKeeps(
                factor.vars, factor.constants.intCoefficients, factor.realVars, factor.constants.realCoefficients,
                op, factor.bound, if (holds) factor.strict else !factor.strict, point, direction,
            )
        }

        is Power -> {
            val base = factor.base as? Power.Coordinate.Real ?: return false
            val result = factor.result as Power.Coordinate.Real
            when (factor.exponent) {
                0 -> reals[result.id.index] == BigFraction.ONE && direction[result.id.index].isZero
                1 -> reals[result.id.index] == reals[base.id.index] &&
                    direction[result.id.index] == direction[base.id.index]
                else -> false
            }
        }

        is Product -> if (factor.isInteger) false else {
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
            val a = if (Term.isInt(factor.aRef)) BigFraction.of(point.exactIntValue(factor.a), BIG_ONE)
            else reals[factor.a]
            val b = reals[factor.b]
            val da = if (Term.isInt(factor.aRef)) BigFraction.ZERO else direction[factor.a]
            val db = direction[factor.b]
            a * b == reals[factor.result] && (da * db).isZero &&
                direction[factor.result] == da * b + a * db
        }

        is ArrayMinMax -> factor.isReal && factor.keepsExtremum(reals, direction, BigFraction.ZERO)

        is Element -> {
            if (!factor.isReal) return false
            val position = factor.position(point.intValue(factor.idx)) ?: return false
            val selected = if (factor.arrIsVars) reals[factor.realEntries[position]]
            else BigFraction.ofDouble(factor.realConstants[position]) ?: return false
            val slope = if (factor.arrIsVars) direction[factor.realEntries[position]] else BigFraction.ZERO
            reals[factor.result] == selected && direction[factor.result] == slope
        }

        else -> false
    }
}

// Every operand stays on the envelope side within the slack, and one keeps the same slope as the result.
private fun ArrayMinMax.keepsExtremum(
    reals: List<BigFraction>,
    direction: List<BigFraction>,
    slack: BigFraction,
): Boolean {
    val value = reals[result]
    val slope = direction[result]
    val lowerSlack = slack.negated()
    var attaining = false
    for (operand in xs) {
        val offset = if (max) value - reals[operand] else reals[operand] - value
        val rate = if (max) slope.compareTo(direction[operand]) else direction[operand].compareTo(slope)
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
    direction: List<BigFraction>,
    sided: Boolean = true,
): Boolean {
    val reals = checkNotNull(point.exactReals)
    var activity = BigFraction.ZERO
    var slope = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    for (i in intVars.indices) {
        val coefficient = intCoefficients.exactAt(i) ?: return false
        activity += coefficient * BigFraction.ofLong(point.intValue(intVars[i]))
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
    val free = !sided && !strict
    val sign = if (free) slope.roundedSign(magnitude, realCoefficients.sourceSize) else slope.signum()
    return when (op) {
        LinearOp.LE -> (free || (if (strict) side < 0 else side <= 0)) && sign <= 0
        LinearOp.GE -> (free || (if (strict) side > 0 else side >= 0)) && sign >= 0
        LinearOp.EQ -> (free || side == 0) && sign == 0
        LinearOp.NE -> side != 0 && slope.isZero
    }
}

// The sign of a row slope summed from [terms] products of a ray, with any slope within the rounding of their binary64
// sum read as level: tolerance semantics take the engine's reading of its own rows, and a ray the engine computed in
// binary64 levels a row only to that rounding.
private fun BigFraction.roundedSign(magnitude: BigFraction, terms: Int): Int {
    val rounding = magnitude * (BigFraction.ofDouble((terms + 4) * UNIT_ROUNDOFF) ?: return signum())
    return if (magnitude() <= rounding) 0 else signum()
}

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun Linear.keepsLinear(point: Sample, direction: List<BigFraction>, sided: Boolean): Boolean {
    if (isImplied && !Lit.evaluate(activatorLit, point.boolValue(Lit.variable(activatorLit)))) return true
    val rows = (linearForm ?: checkNotNull(guardedForm)).rows
    return rows.all { row ->
        when (val c = row.constants) {
            is IntegralConstants -> row.keeps(point, direction, sided)
            is RealConstants -> {
                if (boolLits.isNotEmpty()) return false
                val truth = row.activator == LinearRow.ALWAYS || point.boolValue(row.activator)
                val op = if (truth) row.relation else row.relation.complemented()
                val strictSide = if (truth) c.strict else !c.strict
                rowKeeps(
                    vars, c.intCoefficients, realVars, c.realCoefficients,
                    op, c.bound, strictSide, point, direction, sided,
                )
            }
        }
    }
}

private fun RealLinearInterval.keeps(point: Sample, direction: List<BigFraction>, sided: Boolean): Boolean =
    linearForm.rows.all { row ->
        val constants = row.constants as RealConstants
        rowKeeps(
            intArrayOf(), constants.intCoefficients, realVars, constants.realCoefficients,
            row.relation, constants.bound, constants.strict, point, direction, sided,
        )
    }

private fun LinearRow.keeps(point: Sample, direction: List<BigFraction>, sided: Boolean = true): Boolean {
    val constants = constants as? IntegralConstants ?: return false
    var activity = BigFraction.ZERO
    var movement = BigFraction.ZERO
    var magnitude = BigFraction.ZERO
    var moving = 0
    val reals = point.exactReals ?: return false
    for (index in 0 until size) {
        val coefficient = BigFraction.of(constants.exactCoeff(index), BIG_ONE)
        val reference = ref(index)
        if (Term.isInt(reference)) {
            activity += coefficient * BigFraction.of(point.exactIntValue(Term.intVar(reference)), BIG_ONE)
        } else {
            val id = Term.realVar(reference)
            val rate = coefficient * direction[id]
            activity += coefficient * reals[id]
            movement += rate
            magnitude += rate.magnitude()
            moving++
        }
    }
    val bound = BigFraction.of(constants.exactBound, BIG_ONE)
    val truth = activator == LinearRow.ALWAYS || point.boolValue(activator)
    val comparison = if (truth) relation else relation.complemented()
    val strictSide = if (truth) strict else !strict
    val free = !sided && !strictSide
    val sign = if (free) movement.roundedSign(magnitude, moving) else movement.signum()
    return when (comparison) {
        LinearOp.LE -> (free || (if (strictSide) activity < bound else activity <= bound)) && sign <= 0
        LinearOp.GE -> (free || (if (strictSide) activity > bound else activity >= bound)) && sign >= 0
        LinearOp.EQ -> (free || activity == bound) && sign == 0
        LinearOp.NE -> activity != bound && movement.isZero
    }
}

private fun AllDifferent.keeps(point: Sample, direction: List<BigFraction>): Boolean {
    val reals = point.exactReals ?: return false
    val values = operands.map { it.value(point::exactIntValue, point::boolValue, reals::get) }
    val rates = operands.map { it.value({ BIG_ZERO }, { false }, direction::get) - it.constant }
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
