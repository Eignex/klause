package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.util.SparseCoefficients
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.complete
import com.eignex.klause.util.forEachStored

internal class PolynomialRootSection(val variable: Int, val polynomial: Polynomial, val degree: Int)

internal class ProjectionSubresultantCache(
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

    fun putDiscriminant(polynomial: Polynomial, variable: Int, result: List<Polynomial>) {
        val key = SelfKey(polynomial, variable)
        if (maxEntries != null && key !in discriminants && size >= maxEntries) return
        discriminants[key] = result
    }

    fun getSelfResultant(polynomial: Polynomial, variable: Int): Polynomial? {
        val key = SelfKey(polynomial, variable)
        return selfResultants[key] ?: discriminants[key]?.firstOrNull()
    }

    fun putSelfResultant(polynomial: Polynomial, variable: Int, result: Polynomial) {
        val key = SelfKey(polynomial, variable)
        if (maxEntries != null && key !in selfResultants && size >= maxEntries) return
        selfResultants[key] = result
    }

    fun getPair(first: Polynomial, second: Polynomial, variable: Int): List<Polynomial>? =
        pairs[PairKey(first, second, variable)] ?: pairs[PairKey(second, first, variable)]

    fun putPair(first: Polynomial, second: Polynomial, variable: Int, result: List<Polynomial>) {
        val key = PairKey(first, second, variable)
        if (maxEntries != null && key !in pairs && size >= maxEntries) return
        pairs[key] = result
    }

    fun getPairResultant(first: Polynomial, second: Polynomial, variable: Int): Polynomial? {
        val forward = PairKey(first, second, variable)
        pairResultants[forward]?.let { return it }
        pairs[forward]?.firstOrNull()?.let { return it }
        val reverse = PairKey(second, first, variable)
        return pairResultants[reverse] ?: pairs[reverse]?.firstOrNull()
    }

    fun putPairResultant(first: Polynomial, second: Polynomial, variable: Int, result: Polynomial) {
        val key = PairKey(first, second, variable)
        if (maxEntries != null && key !in pairResultants && size >= maxEntries) return
        pairResultants[key] = result
    }

    fun clear() {
        discriminants.clear()
        pairs.clear()
        selfResultants.clear()
        pairResultants.clear()
    }
}

internal class PolynomialProjection private constructor(
    private val levels: Array<List<Polynomial>>,
    private val variables: IntArray,
    private val sections: Array<Polynomial?>,
    private val rootSections: Array<PolynomialRootSection?>,
    arithmetic: PolynomialArithmetic,
    val inconsistentEquations: Boolean = false,
    val equationalSections: Int = 0,
) {
    private val ranks = IntArray(variables.size).also { ranks ->
        for (level in variables.indices) {
            arithmetic.step()
            ranks[variables[level]] = level
        }
    }
    val variableCount: Int get() = levels.size
    val polynomialCount: Long get() = levels.sumOf { it.size.toLong() }

    fun variable(level: Int): Int = variables[level]
    fun level(variable: Int): Int = ranks[variable]
    fun section(level: Int): Polynomial? = sections[level]
    fun rootSection(level: Int): PolynomialRootSection? = rootSections[level]
    fun polynomials(level: Int): List<Polynomial> {
        check(!inconsistentEquations)
        return levels[level].toList()
    }

    companion object {
        fun compute(
            polynomials: List<Polynomial>,
            variableCount: Int,
            arithmetic: PolynomialArithmetic,
            requiredZeroes: List<Polynomial> = emptyList(),
            preferredOrder: IntArray? = null,
            nonzeroVariables: Set<Int> = emptySet(),
            nonzeroPolynomials: List<Polynomial> = emptyList(),
        ): PolynomialProjection = prepare(polynomials, variableCount, arithmetic,
            requiredZeroes, preferredOrder, nonzeroVariables, nonzeroPolynomials).complete()

        fun prepare(
            polynomials: List<Polynomial>,
            variableCount: Int,
            arithmetic: PolynomialArithmetic,
            requiredZeroes: List<Polynomial> = emptyList(),
            preferredOrder: IntArray? = null,
            nonzeroVariables: Set<Int> = emptySet(),
            nonzeroPolynomials: List<Polynomial> = emptyList(),
            onElimination: ((Int, List<Polynomial>, Polynomial?) -> Unit)? = null,
            onRootSection: () -> Unit = {},
            subresultantCache: ProjectionSubresultantCache? = null,
            onSection: () -> Unit = {},
        ): Iterator<PolynomialProjection?> = sequence {
            require(variableCount >= 0)
            arithmetic.step()
            for (polynomial in polynomials) {
                arithmetic.step()
                require(polynomial.variables.all { it < variableCount })
            }
            val levels = Array(variableCount) {
                arithmetic.step()
                emptyList<Polynomial>()
            }
            val variables = IntArray(variableCount) { it }
            val sections = arrayOfNulls<Polynomial>(variableCount)
            val roots = arrayOfNulls<PolynomialRootSection>(variableCount)
            val available = BooleanArray(variableCount) { true }
            val order = preferredOrder?.copyOf() ?: IntArray(variableCount) { it }
            require(order.size == variableCount)
            val seen = BooleanArray(variableCount)
            val preference = IntArray(variableCount)
            for ((rank, variable) in order.withIndex()) {
                arithmetic.step()
                require(variable in 0 until variableCount && !seen[variable])
                seen[variable] = true
                preference[variable] = rank
            }
            val nonzero = nonzeroVariables.toMutableSet()
            for (variable in nonzero) {
                arithmetic.step()
                require(variable in 0 until variableCount)
            }
            val inputs = HashSet<Polynomial>()
            if (requiredZeroes.isNotEmpty() || nonzeroPolynomials.isNotEmpty()) for (polynomial in polynomials) {
                arithmetic.step()
                inputs.add(polynomial)
            }
            for (equation in requiredZeroes) {
                arithmetic.step()
                require(equation in inputs) { "A required zero must belong to the input family" }
            }
            for (polynomial in nonzeroPolynomials) {
                arithmetic.step()
                require(polynomial in inputs) { "A required nonzero must belong to the input family" }
            }
            var equations = requiredZeroes
            var exclusions = nonzeroFamily(nonzeroPolynomials, nonzero, arithmetic)
            var pending = boundaryFamily(polynomials, equations + exclusions.orEmpty(), arithmetic)
            var fallback = variableCount - 1
            var sectionCount = 0
            for (level in variableCount - 1 downTo 0) {
                arithmetic.step()
                if (exclusions == null || inconsistentEquations(equations, arithmetic)) {
                    yield(PolynomialProjection(Array(variableCount) { emptyList() },
                        IntArray(variableCount) { it }, arrayOfNulls(variableCount),
                        arrayOfNulls(variableCount), arithmetic, true, sectionCount))
                    return@sequence
                }
                equations = projectionFamily(equations, arithmetic)
                val section = equationalSection(equations, pending, arithmetic)
                if (section != null && section.variable in nonzero && section.replacement.isZero) {
                    yield(PolynomialProjection(Array(variableCount) { emptyList() },
                        IntArray(variableCount) { it }, arrayOfNulls(variableCount),
                        arrayOfNulls(variableCount), arithmetic, true, sectionCount))
                    return@sequence
                }
                val root = if (section == null) {
                    rootSection(equations, preference, available, nonzero, arithmetic)
                } else null
                while (fallback >= 0 && !available[order[fallback]]) {
                    arithmetic.step()
                    fallback--
                }
                val variable = section?.variable ?: root?.variable ?: order[fallback]
                check(variable >= 0 && available[variable])
                variables[level] = variable
                available[variable] = false
                val top = mutableListOf<Polynomial>()
                val lower = mutableListOf<Polynomial>()
                for (polynomial in pending) {
                    arithmetic.step()
                    if (variable in polynomial.variables) top.add(polynomial) else lower.add(polynomial)
                }
                levels[level] = if (section == null) top.toList() else emptyList()
                if (root != null) {
                    roots[level] = root
                    onRootSection()
                }
                if (section != null) {
                    sections[level] = section.replacement
                    val rewritten = HashMap<Polynomial, Polynomial>()
                    val projected = ArrayList<Polynomial>()
                    for (polynomial in pending) {
                        arithmetic.step()
                        val value = if (variable in polynomial.variables) {
                            arithmetic.substitute(polynomial, variable, section.replacement)
                        } else polynomial
                        rewritten[polynomial] = value
                        projected.add(value)
                        yield(null)
                    }
                    equations = equations.map {
                        arithmetic.step()
                        rewritten.getValue(it)
                    }
                    val rewrittenExclusions = checkNotNull(exclusions).map {
                        arithmetic.step()
                        rewritten.getValue(it)
                    }
                    exclusions = nonzeroFamily(rewrittenExclusions, nonzero, arithmetic)
                    pending = boundaryFamily(projected, equations + exclusions.orEmpty(), arithmetic)
                    sectionCount++
                    onSection()
                } else if (level > 0) {
                    exclusions = checkNotNull(exclusions).filter {
                        arithmetic.step()
                        variable !in it.variables
                    }
                    val required = HashSet<Polynomial>()
                    val lowerEquations = ArrayList<Polynomial>()
                    for (equation in equations) {
                        arithmetic.step()
                        required.add(equation)
                        if (variable !in equation.variables) lowerEquations.add(equation)
                    }
                    var independent = true
                    for (polynomial in top) {
                        for (coordinate in polynomial.variables) {
                            arithmetic.step()
                            if (coordinate != variable) independent = false
                        }
                    }
                    if (independent) {
                        // Rational univariate boundaries contribute no lower-coordinate projection.
                        equations = lowerEquations
                        pending = boundaryFamily(lower, equations + exclusions.orEmpty(), arithmetic)
                        yield(null)
                        continue
                    }
                    onElimination?.invoke(variable, top, root?.polynomial)
                    val eliminated = eliminate(top, variable, arithmetic, root?.polynomial, required, subresultantCache)
                    val projected = awaitResult(eliminated)
                    equations = lowerEquations + projected.equations
                    pending = boundaryFamily(lower + projected.polynomials,
                        equations + exclusions.orEmpty(), arithmetic)
                }
            }
            arithmetic.step()
            if (exclusions == null || inconsistentEquations(equations, arithmetic)) {
                yield(PolynomialProjection(Array(variableCount) { emptyList() },
                    IntArray(variableCount) { it }, arrayOfNulls(variableCount),
                    arrayOfNulls(variableCount), arithmetic, true, sectionCount))
            } else yield(PolynomialProjection(levels, variables, sections, roots, arithmetic,
                equationalSections = sectionCount))
        }.iterator()
    }
}

private fun rootSection(
    equations: List<Polynomial>,
    preference: IntArray,
    available: BooleanArray,
    nonzero: Set<Int>,
    arithmetic: PolynomialArithmetic,
): PolynomialRootSection? {
    var best: PolynomialRootSection? = null
    for (equation in equations) {
        arithmetic.step()
        for ((variable, term) in monomialLeaders(equation, arithmetic)) {
            arithmetic.step()
            if (term == null || !available[variable]) continue
            var justified = true
            for (dependency in term.monomial.variables) {
                arithmetic.step()
                if (dependency != variable && dependency !in nonzero) {
                    justified = false
                    break
                }
            }
            if (!justified) continue
            if (best == null || preference[variable] > preference[best.variable]) {
                best = PolynomialRootSection(variable, equation, term.monomial.exponent(variable))
            }
        }
    }
    return best
}

private fun monomialLeaders(
    polynomial: Polynomial,
    arithmetic: PolynomialArithmetic,
): Map<Int, PolynomialTerm?> {
    val degrees = HashMap<Int, Int>()
    val leaders = LinkedHashMap<Int, PolynomialTerm?>()
    for (term in polynomial.terms) {
        arithmetic.step()
        for (variable in term.monomial.variables) {
            arithmetic.step()
            val degree = term.monomial.exponent(variable)
            val previous = degrees[variable] ?: 0
            if (degree > previous) {
                degrees[variable] = degree
                leaders[variable] = term
            } else if (degree == previous) leaders[variable] = null
        }
    }
    return leaders
}

internal fun inconsistentEquations(equations: List<Polynomial>, arithmetic: PolynomialArithmetic): Boolean {
    for (equation in equations) {
        arithmetic.step()
        if (!equation.isZero && equation.variables.isEmpty()) return true
    }
    return false
}

private fun nonzeroFamily(
    polynomials: List<Polynomial>,
    variables: MutableSet<Int>,
    arithmetic: PolynomialArithmetic,
): List<Polynomial>? {
    for (polynomial in polynomials) {
        arithmetic.step()
        if (polynomial.isZero) return null
        val term = polynomial.terms.singleOrNull() ?: continue
        for (variable in term.monomial.variables) {
            arithmetic.step()
            variables.add(variable)
        }
    }
    return projectionFamily(polynomials, arithmetic)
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

private fun boundaryFamily(
    values: List<Polynomial>,
    required: List<Polynomial>,
    arithmetic: PolynomialArithmetic,
): List<Polynomial> {
    val preserved = HashSet<Polynomial>()
    for (polynomial in projectionFamily(required, arithmetic)) {
        arithmetic.step()
        preserved.add(polynomial)
    }
    val distinct = LinkedHashSet<Polynomial>()
    for (polynomial in projectionFamily(values, arithmetic)) {
        arithmetic.step()
        val terms = polynomial.terms
        val factor = if (polynomial in preserved) null else commonMonomial(terms, arithmetic)
        if (factor == null) {
            distinct.add(polynomial)
            continue
        }
        // Separate boundaries preserve product signs and zero fibres; required relations stay whole.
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

private class ProjectionElimination(val polynomials: List<Polynomial>, val equations: List<Polynomial>)

private fun eliminate(
    polynomials: List<Polynomial>,
    variable: Int,
    arithmetic: PolynomialArithmetic,
    equation: Polynomial? = null,
    required: Set<Polynomial> = emptySet(),
    subresultantCache: ProjectionSubresultantCache? = null,
): Iterator<ProjectionElimination?> = sequence {
    val projected = mutableListOf<Polynomial>()
    val necessary = LinkedHashSet<Polynomial>()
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
        val reducta = if (polynomial == equation) listOf(polynomial)
        else reducta(polynomial, coefficients, variable, arithmetic)
        families.add(reducta)
        if (equation != null && polynomial != equation) continue
        for (reductum in reducta) {
            arithmetic.step()
            val cached = subresultantCache?.getDiscriminant(reductum, variable)
            val result = if (cached != null) cached else {
                val pending = arithmetic.preparePrincipalSubresultants(
                    reductum, arithmetic.derivative(reductum, variable), variable,
                )
                val computed = awaitResult(pending)
                subresultantCache?.putDiscriminant(reductum, variable, computed)
                computed
            }
            projected.addAll(result)
            yield(null)
        }
    }
    for (left in families.indices) {
        for (right in left + 1 until families.size) {
            arithmetic.step()
            if (equation != null && polynomials[left] != equation && polynomials[right] != equation) continue
            for (a in families[left]) {
                for (b in families[right]) {
                    arithmetic.step()
                    val cached = subresultantCache?.getPair(a, b, variable)
                    val result = if (cached != null) cached else {
                        val computed = awaitResult(arithmetic.preparePrincipalSubresultants(a, b, variable))
                        subresultantCache?.putPair(a, b, variable, computed)
                        computed
                    }
                    projected.addAll(result)
                    if (a == polynomials[left] && b == polynomials[right] &&
                        a in required && b in required
                    ) {
                        val resultant = result.firstOrNull()
                        if (resultant != null && !resultant.isZero) {
                            // Common roots of required equations force their full resultant to vanish.
                            necessary.add(resultant)
                            if (resultant.mainVariable == null) {
                                yield(ProjectionElimination(projected.toList(), necessary.toList()))
                                return@sequence
                            }
                        }
                    }
                    yield(null)
                }
            }
        }
    }
    yield(ProjectionElimination(projected.toList(), necessary.toList()))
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
