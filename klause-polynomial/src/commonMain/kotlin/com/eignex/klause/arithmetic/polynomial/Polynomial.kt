package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.real.DENSE_COEFFICIENT_SLOTS
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
class Monomial private constructor(
    private val coordinateIds: IntArray,
    private val degrees: IntArray,
) : Comparable<Monomial> {
    private val structuralHash = run {
        var hash = 1
        for (index in coordinateIds.indices) {
            hash = 31 * hash + coordinateIds[index]
            hash = 31 * hash + degrees[index]
        }
        hash
    }

    val variables: List<Int> get() = List(coordinateIds.size) { coordinateIds[coordinateIds.lastIndex - it] }
    val variableCount: Int get() = coordinateIds.size
    val univariateVariable: Int? get() = if (coordinateIds.size == 1) coordinateIds[0] else null
    val univariateDegree: Int get() = if (degrees.size == 1) degrees[0] else 0
    fun variableAt(index: Int): Int = coordinateIds[index]
    fun degreeAt(index: Int): Int = degrees[index]

    internal inline fun forEachPower(action: (Int, Int) -> Unit) {
        for (index in coordinateIds.indices.reversed()) action(coordinateIds[index], degrees[index])
    }

    fun exponent(variable: Int): Int {
        val index = indexOfVariable(variable)
        return if (index >= 0) degrees[index] else 0
    }

    fun without(variable: Int): Monomial {
        val index = indexOfVariable(variable)
        if (index < 0) return this
        val nextSize = coordinateIds.size - 1
        if (nextSize == 0) return ONE
        val nextIds = IntArray(nextSize)
        val nextDegrees = IntArray(nextSize)
        coordinateIds.copyInto(nextIds, 0, 0, index)
        coordinateIds.copyInto(nextIds, index, index + 1, coordinateIds.size)
        degrees.copyInto(nextDegrees, 0, 0, index)
        degrees.copyInto(nextDegrees, index, index + 1, degrees.size)
        return Monomial(nextIds, nextDegrees)
    }

    fun times(other: Monomial): Monomial {
        if (variableCount == 0) return other
        if (other.variableCount == 0) return this
        val maxLen = coordinateIds.size + other.coordinateIds.size
        val nextIds = IntArray(maxLen)
        val nextDegrees = IntArray(maxLen)
        var left = 0
        var right = 0
        var out = 0
        while (left < coordinateIds.size && right < other.coordinateIds.size) {
            val a = coordinateIds[left]
            val b = other.coordinateIds[right]
            when {
                a > b -> {
                    nextIds[out] = a
                    nextDegrees[out++] = degrees[left++]
                }
                a < b -> {
                    nextIds[out] = b
                    nextDegrees[out++] = other.degrees[right++]
                }
                else -> {
                    val leftDegree = degrees[left++]
                    val rightDegree = other.degrees[right++]
                    require(rightDegree <= Int.MAX_VALUE - leftDegree) { "monomial degree overflow" }
                    nextIds[out] = a
                    nextDegrees[out++] = leftDegree + rightDegree
                }
            }
        }
        while (left < coordinateIds.size) {
            nextIds[out] = coordinateIds[left]
            nextDegrees[out++] = degrees[left++]
        }
        while (right < other.coordinateIds.size) {
            nextIds[out] = other.coordinateIds[right]
            nextDegrees[out++] = other.degrees[right++]
        }
        return Monomial(
            if (out == maxLen) nextIds else nextIds.copyOf(out),
            if (out == maxLen) nextDegrees else nextDegrees.copyOf(out),
        )
    }

    fun quotient(divisor: Monomial): Monomial? {
        if (divisor.variableCount == 0) return this
        if (divisor.variableCount > variableCount) return null
        val nextIds = IntArray(coordinateIds.size)
        val nextDegrees = IntArray(coordinateIds.size)
        var left = 0
        var right = 0
        var out = 0
        while (left < coordinateIds.size && right < divisor.coordinateIds.size) {
            val a = coordinateIds[left]
            val b = divisor.coordinateIds[right]
            when {
                a > b -> {
                    nextIds[out] = a
                    nextDegrees[out++] = degrees[left++]
                }
                a < b -> return null
                else -> {
                    val remaining = degrees[left++] - divisor.degrees[right++]
                    if (remaining < 0) return null
                    if (remaining > 0) {
                        nextIds[out] = a
                        nextDegrees[out++] = remaining
                    }
                }
            }
        }
        if (right < divisor.coordinateIds.size) return null
        while (left < coordinateIds.size) {
            nextIds[out] = coordinateIds[left]
            nextDegrees[out++] = degrees[left++]
        }
        if (out == 0) return ONE
        return Monomial(
            if (out == nextIds.size) nextIds else nextIds.copyOf(out),
            if (out == nextDegrees.size) nextDegrees else nextDegrees.copyOf(out),
        )
    }

    private fun indexOfVariable(variable: Int): Int {
        val index = partitionPoint(0, coordinateIds.size) { coordinateIds[it] > variable }
        return if (index < coordinateIds.size && coordinateIds[index] == variable) index else -1
    }

    override fun compareTo(other: Monomial): Int {
        var left = 0
        var right = 0
        while (left < coordinateIds.size && right < other.coordinateIds.size) {
            if (coordinateIds[left] > other.coordinateIds[right]) return 1
            if (coordinateIds[left] < other.coordinateIds[right]) return -1
            val comparison = degrees[left].compareTo(other.degrees[right])
            if (comparison != 0) return comparison
            left++
            right++
        }
        return when {
            left < coordinateIds.size -> 1
            right < other.coordinateIds.size -> -1
            else -> 0
        }
    }

    override fun equals(other: Any?): Boolean = this === other || (
        other is Monomial &&
            structuralHash == other.structuralHash &&
            coordinateIds.contentEquals(other.coordinateIds) &&
            degrees.contentEquals(other.degrees)
        )

    override fun hashCode(): Int = structuralHash

    @InternalKlauseApi
    companion object {
        val ONE = Monomial(IntArray(0), IntArray(0))

        fun variable(variable: Int): Monomial {
            require(variable >= 0)
            return Monomial(intArrayOf(variable), intArrayOf(1))
        }

        fun of(powers: Map<Int, Int>): Monomial {
            var nonZeroCount = 0
            for ((variable, degree) in powers) {
                require(variable >= 0 && degree >= 0)
                if (degree != 0) nonZeroCount++
            }
            if (nonZeroCount == 0) return ONE
            val ids = IntArray(nonZeroCount)
            var out = 0
            for ((variable, degree) in powers) {
                if (degree != 0) ids[out++] = variable
            }
            ids.sortDescending()
            val degs = IntArray(nonZeroCount) { powers.getValue(ids[it]) }
            return Monomial(ids, degs)
        }
    }
}

@InternalKlauseApi
data class PolynomialTerm(val monomial: Monomial, val coefficient: BigFraction)

@InternalKlauseApi
class Polynomial private constructor(
    private val coefficients: Map<Monomial, BigFraction>,
    val wideUnivariateVariable: Int? = null,
) {
    private var cachedHash = 0
    private var cachedTerms: List<PolynomialTerm>? = null
    private var cachedVariables: List<Int>? = null

    internal val rawCoefficients: Map<Monomial, BigFraction> get() = coefficients
    val termCount: Int get() = coefficients.size
    val isZero: Boolean get() = coefficients.isEmpty()
    internal val isOne: Boolean get() = coefficients.size == 1 && coefficients[Monomial.ONE] == BigFraction.ONE

    val terms: List<PolynomialTerm> get() {
        cachedTerms?.let { return it }
        val computed = if (coefficients.isEmpty()) {
            emptyList()
        } else if (coefficients.size == 1) {
            val entry = coefficients.entries.first()
            listOf(PolynomialTerm(entry.key, entry.value))
        } else {
            val result = ArrayList<PolynomialTerm>(coefficients.size)
            for ((monomial, coefficient) in coefficients) {
                result.add(PolynomialTerm(monomial, coefficient))
            }
            result.sortWith(TERM_ORDER)
            result
        }
        cachedTerms = computed
        return computed
    }

    val variables: List<Int> get() {
        cachedVariables?.let { return it }
        val computed = if (coefficients.isEmpty()) {
            emptyList()
        } else if (coefficients.size == 1) {
            coefficients.keys.first().variables
        } else {
            val collected = IntArrayList()
            for (monomial in coefficients.keys) {
                for (index in 0 until monomial.variableCount) {
                    collected.add(monomial.variableAt(index))
                }
            }
            if (collected.size == 0) {
                emptyList()
            } else {
                val array = collected.toIntArray()
                array.sort()
                val result = ArrayList<Int>(array.size)
                var previous = -1
                for (variable in array) {
                    if (variable != previous) {
                        result.add(variable)
                        previous = variable
                    }
                }
                result
            }
        }
        cachedVariables = computed
        return computed
    }

    val mainVariable: Int? get() {
        var max = -1
        for (monomial in coefficients.keys) {
            if (monomial.variableCount > 0) {
                val lead = monomial.variableAt(0)
                if (lead > max) max = lead
            }
        }
        return if (max < 0) null else max
    }

    fun degree(variable: Int): Int {
        if (coefficients.isEmpty()) return -1
        var max = 0
        for (monomial in coefficients.keys) {
            val degree = monomial.exponent(variable)
            if (degree > max) max = degree
        }
        return max
    }

    fun coefficient(monomial: Monomial): BigFraction = coefficients[monomial] ?: BigFraction.ZERO

    override fun equals(other: Any?): Boolean = this === other ||
        (other is Polynomial && coefficients == other.coefficients)

    override fun hashCode(): Int {
        val cached = cachedHash
        if (cached != 0) return cached
        val computed = coefficients.hashCode()
        cachedHash = computed
        return computed
    }

    @InternalKlauseApi
    companion object {
        private val TERM_ORDER = Comparator<PolynomialTerm> { left, right -> left.monomial.compareTo(right.monomial) }
        val ZERO = Polynomial(emptyMap())
        val ONE = Polynomial(mapOf(Monomial.ONE to BigFraction.ONE))

        fun constant(value: BigFraction): Polynomial =
            if (value.isZero) ZERO else Polynomial(mapOf(Monomial.ONE to value))

        fun variable(variable: Int): Polynomial =
            Polynomial(mapOf(Monomial.variable(variable) to BigFraction.ONE))

        internal fun fromNonZero(coefficients: Map<Monomial, BigFraction>, sawWideTerm: Boolean): Polynomial {
            if (coefficients.isEmpty()) return ZERO
            val univariate = if (sawWideTerm) {
                val variable = coefficients.keys.firstOrNull { it.univariateDegree >= DENSE_COEFFICIENT_SLOTS }
                    ?.univariateVariable
                variable?.takeIf { axis ->
                    coefficients.keys.all { it.variableCount == 0 || it.univariateVariable == axis }
                }
            } else {
                null
            }
            return Polynomial(coefficients, univariate)
        }

        internal fun withWideVariable(
            coefficients: Map<Monomial, BigFraction>,
            wideUnivariateVariable: Int?,
        ): Polynomial = if (coefficients.isEmpty()) ZERO else Polynomial(coefficients, wideUnivariateVariable)

        // Adds a nonzero `delta` and returns whether the term it leaves is a wide univariate one.
        internal fun mergeCoefficient(
            merged: MutableMap<Monomial, BigFraction>,
            monomial: Monomial,
            delta: BigFraction,
        ): Boolean {
            val previous = merged[monomial]
            if (previous == null) {
                merged[monomial] = delta
                return monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS
            }
            val total = previous + delta
            if (total.isZero) {
                merged.remove(monomial)
                return false
            }
            merged[monomial] = total
            return monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS
        }

        fun of(terms: List<PolynomialTerm>): Polynomial {
            if (terms.isEmpty()) return ZERO
            if (terms.size == 1) {
                val (monomial, coefficient) = terms[0]
                if (coefficient.isZero) return ZERO
                val wide = monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS
                return Polynomial(mapOf(monomial to coefficient), if (wide) monomial.univariateVariable else null)
            }
            val merged = LinkedHashMap<Monomial, BigFraction>(terms.size)
            var sawWideTerm = false
            for ((monomial, coefficient) in terms) {
                if (coefficient.isZero) continue
                if (mergeCoefficient(merged, monomial, coefficient)) sawWideTerm = true
            }
            return fromNonZero(merged, sawWideTerm)
        }
    }
}
