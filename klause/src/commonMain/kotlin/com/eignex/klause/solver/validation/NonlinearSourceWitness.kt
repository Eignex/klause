package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.real.RealCertificationUnavailable
import com.eignex.klause.arithmetic.real.certifiedOr
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun compareSourceWitnessObjectives(
    point: LinearSourceWitness,
    old: LinearSourceWitness,
    stop: ExecutionControl,
): Int? = certifiedOr(null) {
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
}

internal fun checkNonlinearSourceWitness(
    source: QuadraticSourceProblem,
    originals: List<BigFraction>,
    stop: ExecutionControl,
): LinearSourceCheck = certifiedOr(LinearSourceCheck.Declined, invalid = LinearSourceCheck.Rejected) {
    NonlinearSourcePoint(source, originals, stop, GraphSourceArithmetic(stop)).check()
}

// Numerical search supplies the original coordinates. This evaluator only checks that point against its source.
private class NonlinearSourcePoint(
    private val lifted: QuadraticSourceProblem,
    private val originals: List<BigFraction>,
    stop: ExecutionControl,
    private val arithmetic: GraphSourceArithmetic,
) : SourcePointCheck<ExactRealValue>(
    lifted.linearized, originals.mapTo(ArrayList(originals.size), arithmetic::rational), stop, lifted,
) {
    override val zero = arithmetic.rational(BigFraction.ZERO)
    private val one = arithmetic.rational(BigFraction.ONE)
    private val tolerance = checkNotNull(lifted.linearized.semantics.effective.feasibilityTolerance)
    private val absoluteFraction = tolerance.absolute.fraction()
    private val relativeFraction = tolerance.relative.fraction()
    override val absolute = arithmetic.rational(absoluteFraction)
    private val relative = arithmetic.rational(relativeFraction)
    private var violation = BigFraction.ZERO

    // Reads the extensions over original coordinates, whose steps this check leaves uncharged.
    private val rational by lazy(LazyThreadSafetyMode.NONE) {
        RationalSourcePoint(source, originals, ExecutionControl(Cancellation { stop() }))
    }

    override fun decide(): LinearSourceCheck {
        evaluateGraph()
        val scale = source.toleranceRowScale(stop) ?: decline()
        checkDeclarations(lifted.affine.variableValues)
        val scaledRows = checkRows(scale)
        checkExtensions()
        checkSourceFunctionWitnesses(lifted.functions, originals, absoluteFraction, relativeFraction,
            stop, {
                stop.charge(1L)
                stop()
            }) { missed ->
            violation = maximum(violation, missed)
        }?.let { return it }
        val cost = source.objective?.let { affine(it.termValues, it.constant) }
        val algebraic = cost?.let(arithmetic::narrow)
        val symbolic = cost?.takeIf { it.algebraic == null }?.let {
            CheckedSymbolicObjective(it, arithmetic.bounds(it))
        }
        if (stop()) decline()
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            lifted.affine, originals, algebraic?.rational, violation.isZero, violation,
            scaledRows, lifted, algebraic?.takeIf { it.rational == null }, symbolic,
        ))
    }

    override fun visit() {
        if (stop()) decline()
    }

    override fun reject(): Nothing = throw SourceCheckEnded(LinearSourceCheck.Rejected)

    override fun product(left: ExactRealValue, right: ExactRealValue): ExactRealValue =
        arithmetic.multiply(left, right)

    override fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): ExactRealValue =
        affine(terms, constant.fraction())

    override fun reciprocal(value: ExactRealValue): ExactRealValue =
        if (arithmetic.sign(value) == 0) reject() else arithmetic.reciprocal(value)

    override fun irrational(definition: QuadraticSourceDefinition.Irrational): ExactRealValue = when (definition) {
        is QuadraticSourceDefinition.PrincipalRoot ->
            arithmetic.principalRoot(coordinates[definition.radicand]) ?: reject()
        is QuadraticSourceDefinition.Exponential -> arithmetic.exponential(coordinates[definition.argument])
        is QuadraticSourceDefinition.Logarithm -> arithmetic.logarithm(coordinates[definition.argument])
        is QuadraticSourceDefinition.Circular ->
            arithmetic.circular(definition.function, coordinates[definition.argument])
        is QuadraticSourceDefinition.Elementary ->
            evaluateElementary(definition.function, coordinates[definition.argument]) ?: reject()
        is QuadraticSourceDefinition.Atan2 -> {
            fun negativeZero(column: Int?): Boolean = column != null && arithmetic.sign(coordinates[column]) > 0
            arithmetic.atan2(coordinates[definition.ordinate], coordinates[definition.abscissa],
                { negativeZero(definition.negativeZeroOrdinate) },
                { negativeZero(definition.negativeZeroAbscissa) })
        }
    }

    override fun extremum(values: List<ExactRealValue>, maximum: Boolean): ExactRealValue {
        val comparison = Comparator(arithmetic::compare)
        return checkNotNull(if (maximum) values.maxWithOrNull(comparison) else values.minWithOrNull(comparison))
    }

    override fun sign(value: ExactRealValue): Int? = arithmetic.compareOrNull(value, zero)

    override fun comparand(value: LinearSourcePredicate.Affine): ExactRealValue = affine(value.terms, value.constant)

    override fun distinct(node: LinearSourcePredicate.Distinct): Boolean? = try {
        val ordered = node.operands.map { comparand(it) }.sortedWith(Comparator(arithmetic::compare))
        ordered.indices.drop(1).all { arithmetic.compare(ordered[it - 1], ordered[it]) != 0 }
    } catch (_: RealCertificationUnavailable) {
        null
    }

    override fun matches(value: ExactRealValue, one: Boolean): Boolean =
        arithmetic.compare(value, if (one) this.one else zero) == 0

    override fun isDeclaredInteger(id: Int, binary: Boolean): Boolean = originals[id].isDeclaredInteger(binary)

    override fun measure(row: LinearSourceRow, needParts: Boolean): RowMeasurement<ExactRealValue> {
        var activity = zero
        var magnitude = zero
        var positive = zero
        var negative = zero
        for (term in row.termValues) {
            val part = termValue(term)
            activity = arithmetic.add(activity, part)
            magnitude = arithmetic.add(magnitude, magnitudeLower(part))
            if (needParts) {
                val sign = arithmetic.compareOrNull(part, zero)
                if (sign != null) {
                    if (sign > 0) positive = arithmetic.add(positive, part)
                    else if (sign < 0) negative = arithmetic.add(negative, arithmetic.negate(part))
                } else {
                    val bounds = arithmetic.bounds(part)
                    if (bounds.lower.signum() > 0) {
                        positive = arithmetic.add(positive, arithmetic.rational(bounds.lower))
                    }
                    if (bounds.upper.signum() < 0) {
                        negative = arithmetic.add(negative, arithmetic.rational(bounds.upper.negated()))
                    }
                }
            }
        }
        return RowMeasurement(activity, magnitude, if (needParts) maximumLower(positive, negative) else null)
    }

    override fun rowSlack(exponent: Int): ExactRealValue =
        arithmetic.rational(absoluteRowSlack(absoluteFraction, exponent))

    override fun checkExtension(extension: LinearSourceExtension) {
        when (extension) {
            is LinearSourceExtension.Logical -> if (!holds(extension)) reject()
            is LinearSourceExtension.Complementarity -> complementarity(extension)
            else -> {
                if (extension !in lifted.affine.extensions) decline()
                violation = maximum(violation, rational.extensionMiss(extension))
            }
        }
    }

    private fun termValue(term: LinearSourceTerm): ExactRealValue =
        arithmetic.multiply(arithmetic.rational(term.coefficient.fraction()), coordinates[term.column])

    private fun evaluateElementary(function: SourceElementaryFunction, arg: ExactRealValue): ExactRealValue? {
        val one = arithmetic.rational(BigFraction.ONE)
        val half = arithmetic.rational(BigFraction.of(1L, 2L))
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

    override fun checkBand(
        value: ExactRealValue,
        lower: SemanticRational?,
        upper: SemanticRational?,
        magnitude: ExactRealValue,
        floor: ExactRealValue,
        partScale: ExactRealValue?,
    ): Boolean {
        val lowerBound = lower?.let { arithmetic.rational(it.fraction()) }
        val upperBound = upper?.let { arithmetic.rational(it.fraction()) }
        val lowMiss = lowerBound?.let {
            checkedMiss(arithmetic.subtract(it, value), slack(it, magnitude, effectiveFloor(it, floor, partScale)))
                ?: reject()
        } ?: BigFraction.ZERO
        val highMiss = upperBound?.let {
            checkedMiss(arithmetic.subtract(value, it), slack(it, magnitude, effectiveFloor(it, floor, partScale)))
                ?: reject()
        } ?: BigFraction.ZERO
        val missed = maximum(lowMiss, highMiss)
        violation = maximum(violation, missed)
        return missed > absoluteFraction
    }

    private fun effectiveFloor(
        bound: ExactRealValue,
        floor: ExactRealValue,
        partScale: ExactRealValue?,
    ): ExactRealValue {
        if (partScale == null) return floor
        return try {
            val evaluatedScale = maximumLower(one, maximumLower(magnitudeLower(bound), partScale))
            minimumLower(floor, arithmetic.multiply(absolute, evaluatedScale))
        } catch (_: RealCertificationUnavailable) {
            absolute
        }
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

    private fun complementarity(extension: LinearSourceExtension.Complementarity) {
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
        violation = maximum(violation, best ?: reject())
    }

    private fun maximum(left: BigFraction, right: BigFraction): BigFraction = if (left >= right) left else right

    private fun maximumLower(left: ExactRealValue, right: ExactRealValue): ExactRealValue {
        val order = arithmetic.compareOrNull(left, right)
        if (order != null) return if (order >= 0) left else right
        return arithmetic.rational(maximum(arithmetic.bounds(left).lower, arithmetic.bounds(right).lower))
    }

    private fun minimumLower(left: ExactRealValue, right: ExactRealValue): ExactRealValue {
        val order = arithmetic.compareOrNull(left, right)
        if (order != null) return if (order <= 0) left else right
        val a = arithmetic.bounds(left).lower
        val b = arithmetic.bounds(right).lower
        return arithmetic.rational(if (a <= b) a else b)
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
