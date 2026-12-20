package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.RealDomainInvalid
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal fun compareSourceWitnessObjectives(
    point: LinearSourceWitness,
    old: LinearSourceWitness,
    stop: ExecutionControl,
): Int? = try {
    val first = point.objective
    val second = old.objective
    if (first != null && second != null) first.compareTo(second) else {
        val arithmetic = GraphSourceArithmetic(stop)
        val a = point.symbolicObjective?.value ?: point.algebraicObjective?.let(arithmetic::scalar)
            ?: first?.let(arithmetic::rational)
        val b = old.symbolicObjective?.value ?: old.algebraicObjective?.let(arithmetic::scalar)
            ?: second?.let(arithmetic::rational)
        if (a == null || b == null) null else arithmetic.compare(a, b)
    }
} catch (_: PolynomialInterrupted) {
    null
} catch (_: PolynomialResourceLimit) {
    null
} catch (_: TranscendentalInterrupted) {
    null
} catch (_: TranscendentalResourceLimit) {
    null
} catch (_: RealCertificationUnavailable) {
    null
}

internal fun checkNonlinearSourceWitness(
    source: QuadraticSourceProblem,
    originals: List<BigFraction>,
    stop: ExecutionControl,
): LinearSourceCheck = try {
    NonlinearSourcePoint(source, originals, stop).check()
} catch (_: PolynomialInterrupted) {
    LinearSourceCheck.Declined
} catch (_: PolynomialResourceLimit) {
    LinearSourceCheck.Declined
} catch (_: TranscendentalInterrupted) {
    LinearSourceCheck.Declined
} catch (_: TranscendentalResourceLimit) {
    LinearSourceCheck.Declined
} catch (_: RealCertificationUnavailable) {
    LinearSourceCheck.Declined
} catch (_: RealDomainInvalid) {
    LinearSourceCheck.Rejected
}

// Numerical search supplies the original coordinates. This evaluator only checks that point against its source.
private class NonlinearSourcePoint(
    private val quadratic: QuadraticSourceProblem,
    private val originals: List<BigFraction>,
    private val stop: ExecutionControl,
) {
    private val source = quadratic.linearized
    private val arithmetic = GraphSourceArithmetic(stop)
    private val coordinates = originals.mapTo(ArrayList(originals.size), arithmetic::rational)
    private val zero = arithmetic.rational(BigFraction.ZERO)
    private val one = arithmetic.rational(BigFraction.ONE)
    private val tolerance = checkNotNull(source.semantics.effective.feasibilityTolerance)
    private val absoluteFraction = tolerance.absolute.fraction()
    private val relativeFraction = tolerance.relative.fraction()
    private val absolute = arithmetic.rational(absoluteFraction)
    private val relative = arithmetic.rational(relativeFraction)
    private var violation = BigFraction.ZERO

    fun check(): LinearSourceCheck {
        buildGraph()?.let { return it }
        val scale = source.toleranceRowScale(stop) ?: return LinearSourceCheck.Declined
        for ((id, variable) in quadratic.affine.variableValues.withIndex()) {
            if (stop()) return LinearSourceCheck.Declined
            val base = originals[id]
            if (variable.integer && base.den != BIG_ONE) return LinearSourceCheck.Rejected
            if (id in source.binaryColumns && base != BigFraction.ZERO && base != BigFraction.ONE) {
                return LinearSourceCheck.Rejected
            }
            if (checkBand(coordinates[id], variable.lower, variable.upper, zero, absolute) == null) {
                return LinearSourceCheck.Rejected
            }
        }
        val scaledRows = LinkedHashMap<Int, Int>()
        for ((id, row) in source.rowValues.withIndex()) {
            if (stop()) return LinearSourceCheck.Declined
            val guard = row.indicator
            if (guard != null && arithmetic.compare(coordinates[guard.column], if (guard.whenOne) one else zero) != 0) {
                continue
            }
            var value = zero
            var magnitude = zero
            for (term in row.termValues) {
                val part = termValue(term)
                value = arithmetic.add(value, part)
                magnitude = arithmetic.add(magnitude, magnitudeLower(part))
            }
            val exponent = scale.exponent(id)
            val slack = arithmetic.rational(scale.absoluteSlack(absoluteFraction, exponent))
            val missed = checkBand(value, row.lower, row.upper, magnitude, slack) ?: return LinearSourceCheck.Rejected
            if (missed > absoluteFraction) scaledRows[id] = exponent
        }
        for (extension in source.extensions) {
            if (stop()) return LinearSourceCheck.Declined
            when (extension) {
                is LinearSourceExtension.Logical -> when (predicate(extension)) {
                    true -> Unit
                    false -> return LinearSourceCheck.Rejected
                    null -> return LinearSourceCheck.Declined
                }
                is LinearSourceExtension.Complementarity -> if (!complementarity(extension)) {
                    return LinearSourceCheck.Rejected
                }
                else -> {
                    if (extension !in quadratic.affine.extensions) return LinearSourceCheck.Declined
                    val missed = extension.pointViolation(originals, absoluteFraction, relativeFraction, stop::invoke)
                        ?: return if (stop()) LinearSourceCheck.Declined else LinearSourceCheck.Rejected
                    violation = maximum(violation, missed)
                }
            }
        }
        checkSourceFunctionWitnesses(quadratic.functions, originals, absoluteFraction, relativeFraction,
            stop, {
                stop.charge(1L)
                stop()
            }) { missed ->
            violation = maximum(violation, missed)
        }?.let { return it }
        val cost = source.objective?.let { affine(it.termValues, it.constant.fraction()) }
        val algebraic = cost?.let(arithmetic::narrow)
        val symbolic = cost?.takeIf { it.algebraic == null }?.let {
            CheckedSymbolicObjective(it, arithmetic.bounds(it))
        }
        if (stop()) return LinearSourceCheck.Declined
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            quadratic.affine, originals, algebraic?.rational, violation.isZero, violation,
            scaledRows, quadratic, algebraic?.takeIf { it.rational == null }, symbolic,
        ))
    }

    private fun buildGraph(): LinearSourceCheck? {
        for (definition in quadratic.definitions) {
            if (definition.result >= source.variableValues.size) break
            if (stop()) return LinearSourceCheck.Declined
            check(definition.result == coordinates.size)
            coordinates += when (definition) {
                is QuadraticSourceDefinition.Product ->
                    arithmetic.multiply(coordinates[definition.left], coordinates[definition.right])
                is QuadraticSourceDefinition.Affine -> affine(definition.terms, definition.constant.fraction())
                is QuadraticSourceDefinition.PrincipalRoot ->
                    arithmetic.principalRoot(coordinates[definition.radicand]) ?: return LinearSourceCheck.Rejected
                is QuadraticSourceDefinition.Exponential ->
                    arithmetic.exponential(coordinates[definition.argument])
                is QuadraticSourceDefinition.Logarithm ->
                    arithmetic.logarithm(coordinates[definition.argument])
                is QuadraticSourceDefinition.Circular ->
                    arithmetic.circular(definition.function, coordinates[definition.argument])
                is QuadraticSourceDefinition.Elementary ->
                    evaluateElementary(definition.function, coordinates[definition.argument])
                        ?: return LinearSourceCheck.Rejected
                is QuadraticSourceDefinition.Atan2 -> {
                    fun negativeZero(column: Int?): Boolean = column != null && arithmetic.sign(coordinates[column]) > 0
                    arithmetic.atan2(coordinates[definition.ordinate], coordinates[definition.abscissa],
                        { negativeZero(definition.negativeZeroOrdinate) },
                        { negativeZero(definition.negativeZeroAbscissa) })
                }
                is QuadraticSourceDefinition.Reciprocal -> {
                    val argument = coordinates[definition.argument]
                    if (arithmetic.sign(argument) == 0) return LinearSourceCheck.Rejected
                    arithmetic.reciprocal(argument)
                }
                is QuadraticSourceDefinition.Selection -> {
                    val selected = predicate(definition.condition) ?: return LinearSourceCheck.Declined
                    coordinates[if (selected) definition.whenTrue else definition.whenFalse]
                }
                is QuadraticSourceDefinition.Extremum -> {
                    val operands = definition.operands.map(coordinates::get)
                    val comparison = Comparator(arithmetic::compare)
                    checkNotNull(if (definition.maximum) operands.maxWithOrNull(comparison)
                    else operands.minWithOrNull(comparison))
                }
            }
        }
        return null
    }

    private fun predicate(extension: LinearSourceExtension.Logical): Boolean? = extension.predicateValue(
        stop::invoke,
        comparison = { node, _ ->
            val difference = affine(node.difference.terms, node.difference.constant)
            arithmetic.compareOrNull(difference, zero)?.let(node.relation::holds)
        },
        distinct = { node, _ ->
            try {
                val ordered = node.operands.map { affine(it.terms, it.constant) }
                    .sortedWith(Comparator(arithmetic::compare))
                ordered.indices.drop(1).all { arithmetic.compare(ordered[it - 1], ordered[it]) != 0 }
            } catch (_: RealCertificationUnavailable) {
                null
            }
        },
    )

    private fun termValue(term: LinearSourceTerm): ExactRealValue =
        arithmetic.multiply(arithmetic.rational(term.coefficient.fraction()), coordinates[term.column])

    private fun evaluateElementary(function: SourceElementaryFunction, arg: ExactRealValue): ExactRealValue? {
        val one = arithmetic.rational(BigFraction.ONE)
        val half = arithmetic.rational(BigFraction.of(BIG_ONE, com.eignex.util.numbers.BIG_TWO))
        val two = arithmetic.rational(BigFraction.ofLong(2L))
        return when (function) {
            SourceElementaryFunction.LOGISTIC -> {
                if (arithmetic.sign(arg) >= 0) {
                    val decay = arithmetic.exponential(arithmetic.negate(arg))
                    arithmetic.reciprocal(arithmetic.add(one, decay))
                } else {
                    val e = arithmetic.exponential(arg)
                    arithmetic.multiply(e, arithmetic.reciprocal(arithmetic.add(one, e)))
                }
            }
            SourceElementaryFunction.SINH -> {
                val pos = arithmetic.exponential(arg)
                val neg = arithmetic.exponential(arithmetic.negate(arg))
                arithmetic.multiply(half, arithmetic.subtract(pos, neg))
            }
            SourceElementaryFunction.COSH -> {
                val pos = arithmetic.exponential(arg)
                val neg = arithmetic.exponential(arithmetic.negate(arg))
                arithmetic.multiply(half, arithmetic.add(pos, neg))
            }
            SourceElementaryFunction.TANH -> {
                val nonneg = arithmetic.sign(arg) >= 0
                val mag = if (nonneg) arg else arithmetic.negate(arg)
                val decay = arithmetic.exponential(arithmetic.negate(arithmetic.multiply(two, mag)))
                val ratio = arithmetic.multiply(
                    arithmetic.subtract(one, decay),
                    arithmetic.reciprocal(arithmetic.add(one, decay)),
                )
                if (nonneg) ratio else arithmetic.negate(ratio)
            }
            SourceElementaryFunction.ASINH -> {
                val nonneg = arithmetic.sign(arg) >= 0
                val mag = if (nonneg) arg else arithmetic.negate(arg)
                val sq = arithmetic.multiply(mag, mag)
                val root = arithmetic.principalRoot(arithmetic.add(sq, one)) ?: return null
                val logged = arithmetic.logarithm(arithmetic.add(mag, root))
                if (nonneg) logged else arithmetic.negate(logged)
            }
            SourceElementaryFunction.ACOSH -> {
                if (arithmetic.compare(arg, one) < 0) return null
                val sq = arithmetic.multiply(arg, arg)
                val root = arithmetic.principalRoot(arithmetic.subtract(sq, one)) ?: return null
                arithmetic.logarithm(arithmetic.add(arg, root))
            }
            SourceElementaryFunction.ATANH -> {
                val num = arithmetic.add(one, arg)
                val den = arithmetic.subtract(one, arg)
                if (arithmetic.sign(num) <= 0 || arithmetic.sign(den) <= 0) return null
                arithmetic.multiply(half, arithmetic.subtract(arithmetic.logarithm(num), arithmetic.logarithm(den)))
            }
        }
    }

    private fun affine(terms: List<LinearSourceTerm>, constant: BigFraction): ExactRealValue =
        terms.fold(arithmetic.rational(constant)) { value, term -> arithmetic.add(value, termValue(term)) }

    private fun checkBand(
        value: ExactRealValue,
        lower: SemanticRational?,
        upper: SemanticRational?,
        magnitude: ExactRealValue,
        floor: ExactRealValue,
    ): BigFraction? {
        val lowerBound = lower?.let { arithmetic.rational(it.fraction()) }
        val upperBound = upper?.let { arithmetic.rational(it.fraction()) }
        val lowMiss = lowerBound?.let {
            checkedMiss(arithmetic.subtract(it, value), slack(it, magnitude, floor)) ?: return null
        } ?: BigFraction.ZERO
        val highMiss = upperBound?.let {
            checkedMiss(arithmetic.subtract(value, it), slack(it, magnitude, floor)) ?: return null
        } ?: BigFraction.ZERO
        val missed = maximum(lowMiss, highMiss)
        violation = maximum(violation, missed)
        return missed
    }

    private fun checkedMiss(value: ExactRealValue, allowance: ExactRealValue): BigFraction? {
        if (arithmetic.compare(value, allowance) > 0) return null
        return nonnegativeUpper(value, arithmetic.bounds(allowance).upper)
    }

    private fun slack(bound: ExactRealValue, magnitude: ExactRealValue, floor: ExactRealValue): ExactRealValue = try {
        val allowed = maximumLower(floor, arithmetic.multiply(relative, maximumLower(magnitudeLower(bound), magnitude)))
        // A checked allowance has a finite upper bound even when a tighter residual enclosure declines.
        if (allowed.algebraic != null) allowed
        else arithmetic.rational(maximum(arithmetic.bounds(floor).lower, arithmetic.bounds(allowed).lower))
    } catch (_: RealCertificationUnavailable) {
        floor
    }

    private fun complementarity(extension: LinearSourceExtension.Complementarity): Boolean {
        val activity = coordinates[extension.body]
        val point = coordinates[extension.column]
        val belowUnitRelative = arithmetic.compare(relative, one) < 0
        var best: BigFraction? = null
        fun admit(bound: ExactRealValue, endpoint: ExactRealValue, vararg signMisses: ExactRealValue) {
            val endpointMiss = checkedMiss(endpoint, slack(bound, zero, absolute)) ?: return
            if (belowUnitRelative && signMisses.any { (arithmetic.compareOrNull(it, absolute) ?: 1) > 0 }) return
            val signCap = absoluteFraction.takeIf { belowUnitRelative }
            val miss = signMisses.fold(endpointMiss) { upper, sign ->
                maximum(upper, nonnegativeUpper(sign, signCap))
            }
            if (best?.let { miss < it } != false) best = miss
        }
        admit(zero, zero, activity, arithmetic.negate(activity))
        extension.lower?.let {
            val bound = arithmetic.rational(it.fraction())
            admit(bound, arithmetic.subtract(point, bound), arithmetic.negate(activity))
        }
        extension.upper?.let {
            val bound = arithmetic.rational(it.fraction())
            admit(bound, arithmetic.subtract(bound, point), activity)
        }
        violation = maximum(violation, best ?: return false)
        return true
    }

    private fun maximum(left: BigFraction, right: BigFraction): BigFraction = if (left >= right) left else right

    private fun maximumLower(left: ExactRealValue, right: ExactRealValue): ExactRealValue {
        val order = arithmetic.compareOrNull(left, right)
        if (order != null) return if (order >= 0) left else right
        return arithmetic.rational(maximum(arithmetic.bounds(left).lower, arithmetic.bounds(right).lower))
    }

    private fun nonnegativeUpper(value: ExactRealValue, cap: BigFraction?): BigFraction {
        if (value.algebraic != null && arithmetic.sign(value) <= 0) return BigFraction.ZERO
        val upper = try {
            maximum(BigFraction.ZERO, arithmetic.bounds(value).upper)
        } catch (failure: RealCertificationUnavailable) {
            return cap ?: throw failure
        } catch (failure: TranscendentalResourceLimit) {
            return cap ?: throw failure
        }
        return if (cap != null && cap < upper) cap else upper
    }

    private fun magnitudeLower(value: ExactRealValue): ExactRealValue {
        val sign = arithmetic.compareOrNull(value, zero)
        if (sign != null) return if (sign < 0) arithmetic.negate(value) else value
        val bounds = arithmetic.bounds(value)
        return arithmetic.rational(maximum(BigFraction.ZERO, maximum(bounds.lower, bounds.upper.negated())))
    }
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
