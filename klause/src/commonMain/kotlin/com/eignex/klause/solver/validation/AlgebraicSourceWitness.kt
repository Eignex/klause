package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.narrowToNearestDoubles
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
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
        val arithmetic = AlgebraicArithmetic(PolynomialArithmetic(stop))
        val a = point.algebraicObjective ?: first?.let(arithmetic::rational)
        val b = old.algebraicObjective ?: second?.let(arithmetic::rational)
        if (a == null || b == null) null else arithmetic.compare(a, b)
    }
} catch (_: PolynomialInterrupted) {
    null
} catch (_: PolynomialResourceLimit) {
    null
}

internal fun checkAlgebraicSourceWitness(
    source: QuadraticSourceProblem,
    originals: List<BigFraction>,
    stop: ExecutionControl,
): LinearSourceCheck = try {
    AlgebraicSourcePoint(source, originals, stop).check()
} catch (_: PolynomialInterrupted) {
    LinearSourceCheck.Declined
} catch (_: PolynomialResourceLimit) {
    LinearSourceCheck.Declined
}

// Numerical search supplies the original coordinates. This evaluator only checks that point against its source.
private class AlgebraicSourcePoint(
    private val quadratic: QuadraticSourceProblem,
    private val originals: List<BigFraction>,
    private val stop: ExecutionControl,
) {
    private val source = quadratic.linearized
    private val arithmetic = AlgebraicArithmetic(PolynomialArithmetic(stop))
    private val coordinates = originals.mapTo(ArrayList(originals.size), arithmetic::rational)
    private val zero = arithmetic.rational(BigFraction.ZERO)
    private val one = arithmetic.rational(BigFraction.ONE)
    private val tolerance = checkNotNull(source.semantics.effective.feasibilityTolerance)
    private val absolute = arithmetic.rational(tolerance.absolute.fraction())
    private val relative = arithmetic.rational(tolerance.relative.fraction())
    private var violation = zero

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
            if (!checkBand(coordinates[id], variable.lower, variable.upper, zero, absolute)) {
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
                magnitude = arithmetic.add(magnitude, absoluteValue(part))
            }
            val exponent = scale.exponent(id)
            val slack = arithmetic.rational(scale.absoluteSlack(tolerance.absolute.fraction(), exponent))
            if (!checkBand(value, row.lower, row.upper, magnitude, slack)) return LinearSourceCheck.Rejected
            if (arithmetic.compare(miss(value, row.lower, row.upper), absolute) > 0) scaledRows[id] = exponent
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
                else -> return LinearSourceCheck.Declined
            }
        }
        val cost = source.objective?.let {
            narrowToNearestDoubles(listOf(affine(it.termValues, it.constant.fraction())), stop).single()
        }
        if (stop()) return LinearSourceCheck.Declined
        val exact = arithmetic.sign(violation) == 0
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            quadratic.affine, originals, cost?.rational, exact, if (exact) BigFraction.ZERO else violation.upperBound,
            scaledRows, quadratic, cost?.takeIf { it.rational == null },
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
                is QuadraticSourceDefinition.Exponential -> return LinearSourceCheck.Declined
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
            node.relation.holds(arithmetic.sign(affine(node.difference.terms, node.difference.constant)))
        },
        distinct = { node, _ ->
            val ordered = node.operands.map { affine(it.terms, it.constant) }
                .sortedWith(Comparator(arithmetic::compare))
            ordered.indices.drop(1).all { arithmetic.compare(ordered[it - 1], ordered[it]) != 0 }
        },
    )

    private fun termValue(term: LinearSourceTerm): AlgebraicReal =
        arithmetic.multiply(arithmetic.rational(term.coefficient.fraction()), coordinates[term.column])

    private fun affine(terms: List<LinearSourceTerm>, constant: BigFraction): AlgebraicReal =
        terms.fold(arithmetic.rational(constant)) { value, term -> arithmetic.add(value, termValue(term)) }

    private fun checkBand(
        value: AlgebraicReal,
        lower: SemanticRational?,
        upper: SemanticRational?,
        magnitude: AlgebraicReal,
        floor: AlgebraicReal,
    ): Boolean {
        val lowerBound = lower?.let { arithmetic.rational(it.fraction()) }
        val upperBound = upper?.let { arithmetic.rational(it.fraction()) }
        if (lowerBound != null && arithmetic.compare(arithmetic.subtract(lowerBound, value),
                slack(lowerBound, magnitude, floor)) > 0
        ) return false
        if (upperBound != null && arithmetic.compare(arithmetic.subtract(value, upperBound),
                slack(upperBound, magnitude, floor)) > 0
        ) return false
        violation = maximum(violation, miss(value, lower, upper))
        return true
    }

    private fun miss(value: AlgebraicReal, lower: SemanticRational?, upper: SemanticRational?): AlgebraicReal {
        val lo = lower?.let { arithmetic.subtract(arithmetic.rational(it.fraction()), value) } ?: zero
        val hi = upper?.let { arithmetic.subtract(value, arithmetic.rational(it.fraction())) } ?: zero
        return maximum(zero, maximum(lo, hi))
    }

    private fun slack(bound: AlgebraicReal, magnitude: AlgebraicReal, floor: AlgebraicReal): AlgebraicReal =
        maximum(floor, arithmetic.multiply(relative, maximum(absoluteValue(bound), magnitude)))

    private fun complementarity(extension: LinearSourceExtension.Complementarity): Boolean {
        val activity = coordinates[extension.body]
        val point = coordinates[extension.column]
        var best: AlgebraicReal? = null
        fun admit(bound: AlgebraicReal, endpoint: AlgebraicReal, signMiss: AlgebraicReal) {
            if (arithmetic.compare(endpoint, slack(bound, zero, absolute)) > 0 ||
                (arithmetic.compare(signMiss, absolute) > 0 && arithmetic.compare(relative, one) < 0)
            ) return
            val miss = maximum(endpoint, signMiss)
            if (best?.let { arithmetic.compare(miss, it) < 0 } != false) best = miss
        }
        admit(zero, zero, absoluteValue(activity))
        extension.lower?.let {
            val bound = arithmetic.rational(it.fraction())
            admit(bound, maximum(zero, arithmetic.subtract(point, bound)), maximum(zero, arithmetic.negate(activity)))
        }
        extension.upper?.let {
            val bound = arithmetic.rational(it.fraction())
            admit(bound, maximum(zero, arithmetic.subtract(bound, point)), maximum(zero, activity))
        }
        violation = maximum(violation, best ?: return false)
        return true
    }

    private fun maximum(left: AlgebraicReal, right: AlgebraicReal): AlgebraicReal =
        if (arithmetic.compare(left, right) >= 0) left else right

    private fun absoluteValue(value: AlgebraicReal): AlgebraicReal =
        if (arithmetic.sign(value) < 0) arithmetic.negate(value) else value
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
