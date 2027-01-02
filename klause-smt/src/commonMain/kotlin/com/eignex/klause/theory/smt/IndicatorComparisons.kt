package com.eignex.klause.theory.smt

import com.eignex.klause.propagation.PseudoBooleanComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.util.rows.commonRowDenominator
import com.eignex.klause.util.rows.rowDivisor
import com.eignex.klause.util.rows.scaledRowCoefficient
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

// States a comparison over 0/1 columns that each count one Boolean as pseudo-Boolean rows over those Booleans.
//
// The exact arithmetic sees such a comparison only as a bound on a sum of columns, so it neither forces a bit from
// the bits already chosen nor explains a refuted sum by the few bits that make it too large. The rows do both. They
// repeat what the arithmetic is told and never replace it: the arithmetic still values the columns at a leaf, and a
// comparison that no assignment names is read off its point.
internal class IndicatorComparisons(
    private val rows: PseudoBooleanComponent,
    private val allocate: () -> Int,
    private val addClause: (IntArray) -> Unit,
) {
    private val literalOfColumn = MutableIntIntMap()
    private val columnOfVariable = MutableIntIntMap()

    // The arithmetic gives equal equalities one literal.
    private val statedEqualities = IntHashSet()

    // The integer column that is 1 when [variable] holds and 0 otherwise, or -1.
    fun columnOf(variable: Int): Int = columnOfVariable.getOrDefault(variable, -1)

    fun register(column: Int, variable: Int) {
        literalOfColumn.put(column, variable shl 1)
        columnOfVariable.put(variable, column)
    }

    // States `guard ⇔ Σ terms ≤ rhs`, or `<` when [strict].
    fun stateBound(
        guard: Int,
        terms: List<SourceBoundTerm>,
        rhs: BigFraction,
        strict: Boolean,
        context: SearchContext,
    ) {
        val sum = sumOver(terms, context) ?: return
        val scaled = sum.scaled(rhs)
        val bound = if (strict) scaled.ceil().num - BIG_ONE else scaled.floor().num
        stateAtMost(guard, sum.literals, sum.coefficients, bound, context)
    }

    // States `guard ⇔ Σ terms = rhs` through one literal for each side.
    fun stateEquality(guard: Int, terms: List<SourceBoundTerm>, rhs: BigFraction, context: SearchContext) {
        val sum = sumOver(terms, context) ?: return
        if (!statedEqualities.add(guard ushr 1)) return
        val value = sum.scaled(rhs)
        if (!value.isInteger) {
            addClause(intArrayOf(guard xor 1))
            return
        }
        val atMost = allocate()
        val atLeast = allocate()
        stateAtMost(atMost, sum.literals, sum.coefficients, value.num, context)
        stateAtMost(atLeast, sum.literals, sum.coefficients.map { -it }, -value.num, context)
        addClause(intArrayOf(guard xor 1, atMost))
        addClause(intArrayOf(guard xor 1, atLeast))
        addClause(intArrayOf(guard, atMost xor 1, atLeast xor 1))
        addClause(intArrayOf(atMost, atLeast))
    }

    // Null when some column is not a registered one.
    private fun sumOver(terms: List<SourceBoundTerm>, context: SearchContext): Sum? {
        val literals = IntArrayList(terms.size)
        val coefficients = ArrayList<BigFraction>(terms.size)
        var fixed = BigFraction.ZERO
        for (term in terms) {
            val column = (term.source as? SearchIntValue)?.variable ?: return null
            val literal = literalOfColumn.getOrDefault(column, -1)
            if (literal < 0) return null
            when (context.litTruth(literal)) {
                true -> fixed += term.coefficient
                false -> Unit
                null -> {
                    literals.add(literal)
                    coefficients.add(term.coefficient)
                }
            }
        }
        if (literals.size == 0) return Sum(IntArray(0), emptyList(), BigFraction.ONE, fixed)
        val denominator = checkNotNull(commonRowDenominator(coefficients))
        val integral = coefficients.map { it.scaledRowCoefficient(denominator) }
        val scale = BigFraction.of(denominator, rowDivisor(integral, { it }))
        return Sum(literals.toIntArray(), coefficients.map { (it * scale).num }, scale, fixed)
    }

    // States `guard ⇔ Σ coefficients·literals ≤ bound`. That is `Σ weights·counted ≤ limit` in positive weights of some
    // total, so the guard needs `Σ weights·¬counted ≥ total - limit` and its negation `Σ weights·counted ≥ limit + 1`.
    private fun stateAtMost(
        guard: Int,
        literals: IntArray,
        coefficients: List<BigInt>,
        bound: BigInt,
        context: SearchContext,
    ) {
        val counted = literals.copyOf()
        var limit = bound
        var total = BIG_ZERO
        val weights = Array(counted.size) { index ->
            val coefficient = coefficients[index]
            val negative = coefficient.signum() < 0
            val weight = if (negative) -coefficient else coefficient
            if (negative) {
                counted[index] = literals[index] xor 1
                limit += weight
            }
            total += weight
            weight
        }
        when {
            limit < BIG_ZERO -> addClause(intArrayOf(guard xor 1))

            limit >= total -> addClause(intArrayOf(guard))

            else -> {
                val falsified = IntArray(counted.size) { counted[it] xor 1 }
                addGuardedRow(guard, weights, falsified, total - limit, context)
                addGuardedRow(guard xor 1, weights, counted, limit + BIG_ONE, context)
            }
        }
    }

    // The negated guard alone reaches the degree, which switches the row off. No weight has to exceed the degree.
    private fun addGuardedRow(
        guard: Int,
        weights: Array<BigInt>,
        literals: IntArray,
        degree: BigInt,
        context: SearchContext,
    ) {
        val size = literals.size
        rows.addRow(
            weights = Array(size + 1) { if (it < size && weights[it] < degree) weights[it] else degree },
            literals = IntArray(size + 1) { if (it < size) literals[it] else guard xor 1 },
            degree = degree,
            context = context,
        )
    }

    // `Σ coefficients(k)·literals(k)` in coprime integers, which is `scale` times the sum it stands for without the
    // columns that are fixed at the root.
    private class Sum(
        val literals: IntArray,
        val coefficients: List<BigInt>,
        private val scale: BigFraction,
        private val fixed: BigFraction,
    ) {
        fun scaled(value: BigFraction): BigFraction = (value - fixed) * scale
    }
}
