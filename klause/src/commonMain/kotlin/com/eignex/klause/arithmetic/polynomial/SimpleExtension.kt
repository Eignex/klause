package com.eignex.klause.arithmetic.polynomial

import com.eignex.util.numbers.BigFraction

// Owned simple algebraic extension Q(primitive) expressing a set of irrational roots as univariate
// rational polynomials in a single primitive element (Loos, "Computing in algebraic extensions", 1982).
internal class SimpleExtension(
    val primitive: AlgebraicReal,
    val expressions: List<RationalPolynomial>,
)

private class GeneratorBinding(var generator: Int, var expression: RationalPolynomial)
private class AdjoinResult(
    val primitive: AlgebraicReal,
    val firstExpression: RationalPolynomial,
    val secondExpression: RationalPolynomial,
)

private class ExtensionBuilder(
    bases: List<AlgebraicReal>,
    private val algebraic: AlgebraicArithmetic,
) {
    private val arithmetic = algebraic.arithmetic
    private val univariate = RationalPolynomialArithmetic(arithmetic)
    private val generators = bases.toMutableList()
    private val bindings = MutableList(bases.size) { index -> GeneratorBinding(index, RationalPolynomial.X) }
    private val attemptedLifts = HashSet<Pair<AlgebraicReal, AlgebraicReal>>()

    fun build(): SimpleExtension? {
        collapseEquivalentGenerators()
        collapseLiftedGenerators()
        if (!adjoinRemainingGenerators()) return null
        val primitive = generators.single()
        val modulus = primitive.definingPolynomial
        val reduced = bindings.map { binding ->
            arithmetic.step()
            univariate.divide(binding.expression, modulus).second
        }
        return SimpleExtension(primitive, reduced)
    }

    private fun remapGenerator(
        removed: Int,
        target: Int,
        replacement: RationalPolynomial,
        modulus: RationalPolynomial,
    ) {
        for (binding in bindings) {
            arithmetic.step()
            when {
                binding.generator == removed -> {
                    binding.generator = target
                    binding.expression = univariate.compose(binding.expression, replacement, modulus)
                }
                binding.generator > removed -> binding.generator--
            }
        }
        generators.removeAt(removed)
    }

    private fun collapseEquivalentGenerators() {
        var i = 0
        while (i < generators.size) {
            var j = i + 1
            while (j < generators.size) {
                arithmetic.step()
                val relation = equivalenceRelation(generators[i], generators[j])
                if (relation == null) {
                    j++
                    continue
                }
                val keepLeft = generators[i].definingPolynomial.degree <= generators[j].definingPolynomial.degree
                val keep = if (keepLeft) i else j
                val drop = if (keepLeft) j else i
                val adjustedKeep = if (keep > drop) keep - 1 else keep
                remapGenerator(drop, adjustedKeep, relation, generators[keep].definingPolynomial)
                if (!keepLeft) {
                    i--
                    break
                }
            }
            i++
        }
    }

    private fun equivalenceRelation(left: AlgebraicReal, right: AlgebraicReal): RationalPolynomial? {
        if (intervalsOverlap(left.interval, right.interval) && algebraic.compare(left, right) == 0) {
            return RationalPolynomial.X
        }
        if (intervalsOverlap(left.interval, negateInterval(right.interval)) &&
            algebraic.compare(left, algebraic.negate(right)) == 0
        ) {
            return NEGATIVE_X
        }
        return null
    }

    private fun collapseLiftedGenerators() {
        while (generators.size > 1 && mergeOneLift(attemptedLifts)) {
            arithmetic.step()
        }
    }

    private fun mergeOneLift(attempted: MutableSet<Pair<AlgebraicReal, AlgebraicReal>>): Boolean {
        for (liftedIdx in generators.indices) {
            val lifted = generators[liftedIdx]
            val lift = lifted.lift ?: continue
            for (baseIdx in generators.indices) {
                if (baseIdx == liftedIdx) continue
                arithmetic.step()
                val base = generators[baseIdx]
                if (!algebraic.sameIndexedRoot(lift.base, base) || !attempted.add(base to lifted)) continue
                val (updatedLifted, baseExpr) = backSubstitute(base, lifted, lift.relation, algebraic) ?: continue
                generators[liftedIdx] = updatedLifted
                val modulus = updatedLifted.definingPolynomial
                for (binding in bindings) {
                    arithmetic.step()
                    if (binding.generator == liftedIdx) {
                        binding.expression = univariate.divide(binding.expression, modulus).second
                    }
                }
                val adjustedTarget = if (liftedIdx > baseIdx) liftedIdx - 1 else liftedIdx
                remapGenerator(baseIdx, adjustedTarget, baseExpr, modulus)
                return true
            }
        }
        return false
    }

    private fun adjoinRemainingGenerators(): Boolean {
        while (generators.size > 1) {
            arithmetic.step()
            val (firstIdx, secondIdx) = lowestDegreePair()
            val adjoined = adjoinPrimitive(generators[firstIdx], generators[secondIdx], algebraic) ?: return false
            val keep = minOf(firstIdx, secondIdx)
            val drop = maxOf(firstIdx, secondIdx)
            val keepExpr = if (keep == firstIdx) adjoined.firstExpression else adjoined.secondExpression
            val dropExpr = if (drop == firstIdx) adjoined.firstExpression else adjoined.secondExpression
            val modulus = adjoined.primitive.definingPolynomial
            generators[keep] = adjoined.primitive
            for (binding in bindings) {
                arithmetic.step()
                when {
                    binding.generator == keep -> {
                        binding.expression = univariate.compose(binding.expression, keepExpr, modulus)
                    }
                    binding.generator == drop -> {
                        binding.generator = keep
                        binding.expression = univariate.compose(binding.expression, dropExpr, modulus)
                    }
                    binding.generator > drop -> binding.generator--
                }
            }
            generators.removeAt(drop)
            collapseEquivalentGenerators()
            collapseLiftedGenerators()
        }
        return true
    }

    private fun lowestDegreePair(): Pair<Int, Int> {
        var firstIdx = 0
        var secondIdx = 1
        if (generators[secondIdx].definingPolynomial.degree < generators[firstIdx].definingPolynomial.degree) {
            firstIdx = 1
            secondIdx = 0
        }
        for (idx in 2 until generators.size) {
            arithmetic.step()
            val degree = generators[idx].definingPolynomial.degree
            if (degree < generators[firstIdx].definingPolynomial.degree) {
                secondIdx = firstIdx
                firstIdx = idx
            } else if (degree < generators[secondIdx].definingPolynomial.degree) {
                secondIdx = idx
            }
        }
        return firstIdx to secondIdx
    }
}

internal fun buildSimpleExtension(
    bases: List<AlgebraicReal>,
    algebraic: AlgebraicArithmetic,
): SimpleExtension? {
    val arithmetic = algebraic.arithmetic
    for (base in bases) {
        if (base.definingPolynomial.sparse) return null
        arithmetic.denseSize(base.definingPolynomial.degree)
    }
    return ExtensionBuilder(bases, algebraic).build()
}

private fun backSubstitute(
    base: AlgebraicReal,
    lifted: AlgebraicReal,
    relation: List<RationalPolynomial>,
    algebraic: AlgebraicArithmetic,
): Pair<AlgebraicReal, RationalPolynomial>? {
    val arithmetic = algebraic.arithmetic
    val univariate = RationalPolynomialArithmetic(arithmetic)
    var maxBaseDegree = -1
    for (coefficient in relation) {
        arithmetic.step()
        if (coefficient.degree > maxBaseDegree) maxBaseDegree = coefficient.degree
    }
    if (maxBaseDegree <= 0) return null
    arithmetic.denseSize(maxBaseDegree)
    arithmetic.denseSize(base.definingPolynomial.degree)
    val field = AlgebraicRootField(algebraic, lifted, lifted.definingPolynomial)
    val xPolyRelation = List(maxBaseDegree + 1) { exponent ->
        arithmetic.step()
        val yCoefficients = List(relation.size) { degree ->
            arithmetic.step()
            relation[degree][exponent]
        }
        field.reduce(RationalPolynomial(yCoefficients))
    }
    val xPolyBase = base.definingPolynomial.coefficients.map { coefficient ->
        arithmetic.step()
        RationalPolynomial(listOf(coefficient))
    }
    val common = field.gcd(xPolyBase, xPolyRelation)
    if (common.size != 2) return null
    val baseExpression = field.linearRoot(common[0], common[1])
    val modulus = field.currentModulus
    val updated = if (modulus.degree < lifted.definingPolynomial.degree) {
        algebraic.narrowDefiningPolynomial(lifted, modulus)
    } else lifted
    val reduced = univariate.divide(baseExpression, updated.definingPolynomial).second
    return updated to reduced
}

private fun adjoinPrimitive(
    alpha: AlgebraicReal,
    beta: AlgebraicReal,
    algebraic: AlgebraicArithmetic,
): AdjoinResult? {
    val arithmetic = algebraic.arithmetic
    val univariate = RationalPolynomialArithmetic(arithmetic)
    var step = 1L
    var sign = 1L
    while (true) {
        arithmetic.step()
        val t = step * sign
        if (sign > 0L) sign = -1L else {
            sign = 1L
            step++
        }
        val replacement = Polynomial.of(
            listOf(
                PolynomialTerm(Monomial.of(mapOf(1 to 1)), BigFraction.ONE),
                PolynomialTerm(Monomial.of(mapOf(0 to 1)), BigFraction.ofLong(-t)),
            ),
        )
        val substituted = arithmetic.substitute(algebraic.liftPolynomial(alpha.definingPolynomial, 0), 0, replacement)
        val resultant = arithmetic.resultant(substituted, algebraic.liftPolynomial(beta.definingPolynomial, 0), 0)
        val annihilator = algebraic.extractPolynomial(resultant, 1)
        if (annihilator.sparse) return null
        arithmetic.denseSize(annihilator.degree)
        if (univariate.gcd(annihilator, univariate.derivative(annihilator)).degree > 0) continue

        val gamma = selectLinearCombination(annihilator, alpha, beta, t, algebraic)
        if (gamma.rational != null) continue
        return extractAdjoinedExpressions(gamma, substituted, beta, t, algebraic) ?: continue
    }
}

private fun selectLinearCombination(
    annihilator: RationalPolynomial,
    alpha: AlgebraicReal,
    beta: AlgebraicReal,
    scaleFactor: Long,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    val scale = BigFraction.ofLong(scaleFactor)
    var a = alpha
    var b = beta
    return algebraic.selectSquareFree(annihilator) {
        val scaled = scaleInterval(b.interval, scale)
        val enclosure = RationalInterval(a.interval.lower + scaled.lower, a.interval.upper + scaled.upper)
        a = algebraic.refine(a)
        b = algebraic.refine(b)
        enclosure
    }
}

private fun extractAdjoinedExpressions(
    gamma: AlgebraicReal,
    substitutedAlpha: Polynomial,
    beta: AlgebraicReal,
    scaleFactor: Long,
    algebraic: AlgebraicArithmetic,
): AdjoinResult? {
    val arithmetic = algebraic.arithmetic
    val univariate = RationalPolynomialArithmetic(arithmetic)
    val field = AlgebraicRootField(algebraic, gamma, gamma.definingPolynomial)
    val yCoefficients = arithmetic.coefficients(substitutedAlpha, 0)
    val yPolyAlpha = yCoefficients.map { coefficient ->
        arithmetic.step()
        field.reduce(algebraic.extractPolynomial(coefficient, 1))
    }
    val yPolyBeta = beta.definingPolynomial.coefficients.map { coefficient ->
        arithmetic.step()
        RationalPolynomial(listOf(coefficient))
    }
    val common = field.gcd(yPolyAlpha, yPolyBeta)
    if (common.size != 2) return null
    val betaExpr = field.linearRoot(common[0], common[1])
    val modulus = field.currentModulus
    val narrowedGamma = if (modulus.degree < gamma.definingPolynomial.degree) {
        algebraic.narrowDefiningPolynomial(gamma, modulus)
    } else gamma
    val reducedBeta = univariate.divide(betaExpr, narrowedGamma.definingPolynomial).second
    val alphaExpr = univariate.divide(
        univariate.add(RationalPolynomial.X, univariate.scale(reducedBeta, BigFraction.ofLong(-scaleFactor))),
        narrowedGamma.definingPolynomial,
    ).second
    return AdjoinResult(narrowedGamma, alphaExpr, reducedBeta)
}

private val NEGATIVE_X = RationalPolynomial(listOf(BigFraction.ZERO, BigFraction.MINUS_ONE))

private fun intervalsOverlap(left: RationalInterval, right: RationalInterval): Boolean =
    left.lower <= right.upper && right.lower <= left.upper

private fun negateInterval(interval: RationalInterval): RationalInterval =
    RationalInterval(interval.upper.negated(), interval.lower.negated())

private fun scaleInterval(interval: RationalInterval, scale: BigFraction): RationalInterval =
    if (scale.signum() >= 0) {
        RationalInterval(interval.lower * scale, interval.upper * scale)
    } else {
        RationalInterval(interval.upper * scale, interval.lower * scale)
    }
