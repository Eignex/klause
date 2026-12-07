package com.eignex.klause.ir

import com.eignex.klause.util.DEFAULT_EQUILIBRATION_PASSES
import com.eignex.klause.util.equilibrateByPowersOfTwo
import com.eignex.klause.util.withinNoScalingWindow
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import kotlin.math.abs
import kotlin.math.pow

// The power-of-two exponent `p(i)` the LP engine's equilibration gives each row of one source's matrix. An absolute
// feasibility tolerance `t` applies to the scaled row `2^p(i) a(i)·x`, the row the engine solves, so row `i` admits a
// residual of `t * 2^-p(i)` in source units. The scale is fixed once per source from its coefficients alone: it never
// reads bounds, a search state or an engine's working model, so every reader of a row admits the same residual and no
// verdict depends on visiting order.
//
// Rows are grouped: a linear source has one group per row, a factor model one group per factor holding its linear
// rows in declaration order.
internal class ToleranceRowScale private constructor(
    private val groupStart: IntArray,
    private val exponents: IntArray,
) {
    // Whether every row keeps its source units.
    val isIdentity: Boolean = exponents.all { it == 0 }

    // `p` of row [position] of [group], zero for a row the scale does not hold.
    fun exponent(group: Int, position: Int = 0): Int {
        if (group !in 0 until groupStart.size - 1) return 0
        val row = groupStart[group] + position
        return if (position >= 0 && row < groupStart[group + 1]) exponents[row] else 0
    }

    // The smallest `p` over the rows of [group]: the widest residual any of its rows admits.
    fun widestExponent(group: Int): Int {
        if (group !in 0 until groupStart.size - 1) return 0
        var widest = 0
        var first = true
        for (row in groupStart[group] until groupStart[group + 1]) {
            if (first || exponents[row] < widest) widest = exponents[row]
            first = false
        }
        return widest
    }

    // `absolute * 2^-p`, the source residual [absolute] admits on a row of exponent [exponent].
    fun absoluteSlack(absolute: BigFraction, exponent: Int): BigFraction = absoluteRowSlack(absolute, exponent)

    companion object {
        val IDENTITY: ToleranceRowScale = ToleranceRowScale(intArrayOf(0), IntArray(0))

        // Equilibrates the rows [forEachEntry] lists over [columns] columns. A non-finite coefficient leaves the
        // whole matrix unscaled, as does one whose nonzero magnitudes all lie inside the no-scaling window.
        fun of(
            columns: Int,
            groups: Int,
            rowsOf: (group: Int) -> Int,
            forEachEntry: (group: Int, position: Int, entry: (column: Int, value: Double) -> Unit) -> Unit,
        ): ToleranceRowScale {
            val groupStart = IntArray(groups + 1)
            for (group in 0 until groups) groupStart[group + 1] = groupStart[group] + rowsOf(group)
            val rows = groupStart[groups]
            val counts = IntArray(columns + 1)
            var minimum = Double.MAX_VALUE
            var maximum = 0.0
            var entries = 0
            var finite = true
            for (group in 0 until groups) {
                for (position in 0 until groupStart[group + 1] - groupStart[group]) {
                    forEachEntry(group, position) { column, value ->
                        val magnitude = abs(value)
                        if (!magnitude.isFinite()) finite = false
                        if (magnitude > 0.0) {
                            counts[column + 1]++
                            entries++
                            if (magnitude < minimum) minimum = magnitude
                            if (magnitude > maximum) maximum = magnitude
                        }
                    }
                }
            }
            if (!finite || withinNoScalingWindow(minimum, maximum, entries)) {
                return ToleranceRowScale(groupStart, IntArray(rows))
            }
            for (column in 0 until columns) counts[column + 1] += counts[column]
            val colPtr = counts.copyOf()
            val next = counts.copyOf()
            val rowIdx = IntArray(entries)
            val values = DoubleArray(entries)
            for (group in 0 until groups) {
                for (position in 0 until groupStart[group + 1] - groupStart[group]) {
                    val row = groupStart[group] + position
                    forEachEntry(group, position) { column, value ->
                        if (value != 0.0) {
                            val slot = next[column]++
                            rowIdx[slot] = row
                            values[slot] = value
                        }
                    }
                }
            }
            val rowExponents = IntArray(rows)
            equilibrateByPowersOfTwo(columns, rows, colPtr, rowIdx, values, rowExponents, IntArray(columns),
                DEFAULT_EQUILIBRATION_PASSES)
            return ToleranceRowScale(groupStart, rowExponents)
        }
    }
}

// `absolute * 2^-p`, the source residual [absolute] admits on a row of exponent [exponent].
internal fun absoluteRowSlack(absolute: BigFraction, exponent: Int): BigFraction = when {
    exponent == 0 || absolute.isZero -> absolute
    exponent < 0 -> absolute * BigFraction.of(BIG_ONE shl -exponent, BIG_ONE)
    else -> absolute * BigFraction.of(BIG_ONE, BIG_ONE shl exponent)
}

// `2^-p` as an exact double: the multiplier of the absolute tolerance on a row of exponent [exponent].
internal fun absoluteRowMultiplier(exponent: Int): Double = if (exponent == 0) 1.0 else 2.0.pow(-exponent)

// One group per source row, over declaration-order columns.
internal fun LinearSourceProblem.equilibratedRowScale(): ToleranceRowScale = ToleranceRowScale.of(
    variableValues.size,
    rowValues.size,
    { 1 },
) { group, _, entry ->
    for (term in rowValues[group].termValues) {
        entry(term.column, BigFraction.of(term.coefficient.numerator, term.coefficient.denominator).toDouble())
    }
}

/** A factor that enforces one linear row under a guard held outside the row, so the row is not a [LinearForm]. */
interface GuardedLinearRow {
    /** The row the guard enables. */
    val guardedRow: LinearRow
}

// The rows a tolerance reads on [factor]: its linear form, or the one row a guard enables.
internal val Factor.toleranceRows: List<LinearRow>
    get() = (this as? GuardedLinearRow)?.let { listOf(it.guardedRow) } ?: linearRows

// One group per factor holding its [toleranceRows], over Boolean, then integer, then real columns.
internal fun Problem.equilibratedRowScale(): ToleranceRowScale {
    val rows = Array(factors.size) { factors[it].toleranceRows }
    return ToleranceRowScale.of(numBoolVars + numIntVars + numRealVars, factors.size, { rows[it].size }) {
            group,
            position,
            entry
        ->
        val row = rows[group][position]
        val constants = row.constants
        for (index in 0 until row.size) {
            val reference = row.ref(index)
            val column = when {
                Term.isBool(reference) -> Lit.variable(Term.lit(reference))
                Term.isInt(reference) -> numBoolVars + Term.intVar(reference)
                else -> numBoolVars + numIntVars + Term.realVar(reference)
            }
            val value = when (constants) {
                is IntegralConstants -> constants.exactCoeff(index).toDouble()
                is RealConstants -> if (index < constants.intCoefficients.size) {
                    constants.intCoefficients.at(index)
                } else constants.realCoefficients.at(index - constants.intCoefficients.size)
            }
            entry(column, value)
        }
    }
}
