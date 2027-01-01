package com.eignex.klause.theory.qfnra

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.util.real.SparseCoefficients
import com.eignex.klause.util.real.forEachStored
import com.eignex.klause.util.work.awaitResult

@InternalKlauseApi
class ProjectionSubresultantCache(
    private val maxEntries: Int? = null,
) {
    private data class SelfKey(val polynomial: Polynomial, val variable: Int)
    private data class PairKey(val first: Polynomial, val second: Polynomial, val variable: Int)

    private val discriminants = HashMap<SelfKey, List<Polynomial>>()
    private val pairs = HashMap<PairKey, List<Polynomial>>()
    private val selfResultants = HashMap<SelfKey, Polynomial>()
    private val pairResultants = HashMap<PairKey, Polynomial>()

    val size: Int get() = discriminants.size + pairs.size + selfResultants.size + pairResultants.size

    fun getDiscriminant(polynomial: Polynomial, variable: Int): List<Polynomial>? =
        discriminants[SelfKey(polynomial, variable)]

    fun putDiscriminant(polynomial: Polynomial, variable: Int, result: List<Polynomial>) =
        discriminants.store(SelfKey(polynomial, variable), result)

    fun getSelfResultant(polynomial: Polynomial, variable: Int): Polynomial? {
        val key = SelfKey(polynomial, variable)
        return selfResultants[key] ?: discriminants[key]?.firstOrNull()
    }

    fun putSelfResultant(polynomial: Polynomial, variable: Int, result: Polynomial) =
        selfResultants.store(SelfKey(polynomial, variable), result)

    fun getPair(first: Polynomial, second: Polynomial, variable: Int): List<Polynomial>? =
        pairs[PairKey(first, second, variable)] ?: pairs[PairKey(second, first, variable)]

    fun putPair(first: Polynomial, second: Polynomial, variable: Int, result: List<Polynomial>) =
        pairs.store(PairKey(first, second, variable), result)

    fun getPairResultant(first: Polynomial, second: Polynomial, variable: Int): Polynomial? {
        val forward = PairKey(first, second, variable)
        pairResultants[forward]?.let { return it }
        pairs[forward]?.firstOrNull()?.let { return it }
        val reverse = PairKey(second, first, variable)
        return pairResultants[reverse] ?: pairs[reverse]?.firstOrNull()
    }

    fun putPairResultant(first: Polynomial, second: Polynomial, variable: Int, result: Polynomial) =
        pairResultants.store(PairKey(first, second, variable), result)

    private fun <K, V> HashMap<K, V>.store(key: K, value: V) {
        if (maxEntries == null || key in this || this@ProjectionSubresultantCache.size < maxEntries) this[key] = value
    }

    fun clear() {
        discriminants.clear()
        pairs.clear()
        selfResultants.clear()
        pairResultants.clear()
    }
}

// The polynomials whose real roots bound the cells of each coordinate, level `v` over the coordinates below `v`.
internal class PolynomialProjection private constructor(private val levels: Array<List<Polynomial>>) {
    val polynomialCount: Long get() = levels.sumOf { it.size.toLong() }

    fun polynomials(level: Int): List<Polynomial> = levels[level].toList()

    companion object {
        fun prepare(
            polynomials: List<Polynomial>,
            variableCount: Int,
            arithmetic: PolynomialArithmetic,
        ): Iterator<PolynomialProjection?> = sequence {
            require(variableCount >= 0)
            arithmetic.step()
            for (polynomial in polynomials) {
                arithmetic.step()
                require(polynomial.variables.all { it < variableCount })
            }
            val levels = Array(variableCount) { emptyList<Polynomial>() }
            var pending = boundaryFamily(polynomials, arithmetic)
            for (variable in variableCount - 1 downTo 0) {
                arithmetic.step()
                val top = mutableListOf<Polynomial>()
                val lower = mutableListOf<Polynomial>()
                for (polynomial in pending) {
                    arithmetic.step()
                    if (variable in polynomial.variables) top.add(polynomial) else lower.add(polynomial)
                }
                levels[variable] = top
                if (variable == 0) break
                val independent = top.all { polynomial ->
                    arithmetic.step()
                    polynomial.variables.all { it == variable }
                }
                if (independent) {
                    // Rational univariate boundaries contribute no lower-coordinate projection.
                    pending = boundaryFamily(lower, arithmetic)
                    yield(null)
                } else {
                    pending = boundaryFamily(lower + awaitResult(eliminate(top, variable, arithmetic)), arithmetic)
                }
            }
            yield(PolynomialProjection(levels))
        }.iterator()
    }
}

private fun projectionFamily(values: List<Polynomial>, arithmetic: PolynomialArithmetic): List<Polynomial> {
    val distinct = LinkedHashSet<Polynomial>()
    for (polynomial in values) {
        arithmetic.step()
        if (polynomial.mainVariable == null) continue
        distinct.add(arithmetic.scale(polynomial, polynomial.terms.last().coefficient.reciprocal()))
    }
    return distinct.toList()
}

private fun boundaryFamily(values: List<Polynomial>, arithmetic: PolynomialArithmetic): List<Polynomial> {
    val distinct = LinkedHashSet<Polynomial>()
    for (polynomial in projectionFamily(values, arithmetic)) {
        arithmetic.step()
        val terms = polynomial.terms
        val factor = commonMonomial(terms, arithmetic)
        if (factor == null) {
            distinct.add(polynomial)
            continue
        }
        // Separate boundaries preserve product signs and zero fibres.
        for (variable in factor.variables) {
            arithmetic.step()
            distinct.add(Polynomial.variable(variable))
        }
        val primitive = Polynomial.of(terms.map { term ->
            arithmetic.step()
            PolynomialTerm(checkNotNull(term.monomial.quotient(factor)), term.coefficient)
        })
        if (primitive.mainVariable != null) distinct.add(primitive)
    }
    return distinct.toList()
}

private fun commonMonomial(terms: List<PolynomialTerm>, arithmetic: PolynomialArithmetic): Monomial? {
    val first = terms.first().monomial
    val powers = HashMap<Int, Int>()
    for (variable in first.variables) {
        arithmetic.step()
        powers[variable] = first.exponent(variable)
    }
    if (powers.isEmpty()) return null
    for (index in 1 until terms.size) {
        arithmetic.step()
        if (powers.isEmpty()) return null
        val term = terms[index]
        for (variable in powers.keys.toList()) {
            arithmetic.step()
            val degree = minOf(powers.getValue(variable), term.monomial.exponent(variable))
            if (degree == 0) powers.remove(variable) else powers[variable] = degree
        }
    }
    return if (powers.isEmpty()) null else Monomial.of(powers)
}

private fun eliminate(
    polynomials: List<Polynomial>,
    variable: Int,
    arithmetic: PolynomialArithmetic,
): Iterator<List<Polynomial>?> = sequence<List<Polynomial>?> {
    val projected = mutableListOf<Polynomial>()
    val families = mutableListOf<List<Polynomial>>()
    for (polynomial in polynomials) {
        arithmetic.step()
        val coefficients = arithmetic.coefficients(polynomial, variable)
        if (coefficients is SparseCoefficients<*>) {
            coefficients.forEachStored { _, coefficient ->
                arithmetic.step()
                projected.add(coefficient)
            }
        } else projected.addAll(coefficients)
        val reducta = reducta(polynomial, coefficients, variable, arithmetic)
        families.add(reducta)
        for (reductum in reducta) {
            arithmetic.step()
            projected.addAll(awaitResult(arithmetic.preparePrincipalSubresultants(
                reductum, arithmetic.derivative(reductum, variable), variable,
            )))
            yield(null)
        }
    }
    for (left in families.indices) {
        for (right in left + 1 until families.size) {
            arithmetic.step()
            for (a in families[left]) {
                for (b in families[right]) {
                    arithmetic.step()
                    projected.addAll(awaitResult(arithmetic.preparePrincipalSubresultants(a, b, variable)))
                    yield(null)
                }
            }
        }
    }
    yield(projected)
}.iterator()

private fun reducta(
    polynomial: Polynomial,
    coefficients: List<Polynomial>,
    variable: Int,
    arithmetic: PolynomialArithmetic,
): List<Polynomial> {
    val result = mutableListOf<Polynomial>()
    var remaining = polynomial
    val degrees = if (coefficients is SparseCoefficients<*>) {
        (coefficients.storedCount - 1 downTo 0).asSequence().map(coefficients::degreeAt)
    } else (coefficients.lastIndex downTo 1).asSequence()
    for (degree in degrees) {
        if (degree == 0) break
        arithmetic.step()
        val coefficient = coefficients[degree]
        if (coefficient.isZero) continue
        result.add(remaining)
        // A nonzero rational leading coefficient preserves this degree on every base cell.
        if (coefficient.mainVariable == null) break
        val leading = arithmetic.multiply(coefficient, arithmetic.power(Polynomial.variable(variable), degree))
        remaining = arithmetic.subtract(remaining, leading)
    }
    return result
}
