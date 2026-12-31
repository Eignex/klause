package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.DEFAULT_EQUILIBRATION_PASSES
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.equilibrateByPowersOfTwo
import com.eignex.klause.util.stoppedAfter
import com.eignex.klause.util.withinNoScalingWindow
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import kotlin.math.abs

// Power-of-two row exponents `p(i)` from the LP engine's equilibration kernel, with its passes and no-scaling window,
// run on one source's own rows as written. An absolute feasibility tolerance `t` applies to the scaled row
// `2^p(i) a(i)·x`, so row `i` admits a residual of `t * 2^-p(i)` in source units. The engine equilibrates its own
// working model, whose presolved rows, cuts and auxiliary columns can take other exponents; acceptance reads only
// these. The scale is fixed once per source from its coefficients alone: it never reads bounds, a search state or an
// engine's working model, so every reader of a row admits the same residual and no verdict depends on visiting order.
//
// Rows are grouped: a linear source has one group per row, a factor model one group per factor holding its linear
// rows in declaration order.
@InternalKlauseApi
class ToleranceRowScale private constructor(
    private val groupStart: IntArray,
    private val exponents: IntArray,
) {
    // `p` of row `position` of `group`, zero for a row the scale does not hold.
    fun exponent(group: Int, position: Int = 0): Int {
        if (group !in 0 until groupStart.size - 1) return 0
        val row = groupStart[group] + position
        return if (position >= 0 && row < groupStart[group + 1]) exponents[row] else 0
    }

    // `absolute * 2^-p`, the source residual `absolute` admits on a row of exponent `exponent`.
    fun absoluteSlack(absolute: BigFraction, exponent: Int): BigFraction = absoluteRowSlack(absolute, exponent)

    // Slices this source's equilibrated row exponents onto a projected subset of factor groups,
    // preserving the parent source's exact feasibility allowance per row across block decomposition.
    fun projectGroups(indices: IntArray): ToleranceRowScale {
        val outStart = IntArray(indices.size + 1)
        for (i in indices.indices) {
            val g = indices[i]
            val len = if (g in 0 until groupStart.size - 1) groupStart[g + 1] - groupStart[g] else 0
            outStart[i + 1] = outStart[i] + len
        }
        val outExponents = IntArray(outStart[indices.size])
        for (i in indices.indices) {
            val g = indices[i]
            if (g !in 0 until groupStart.size - 1) continue
            val srcStart = groupStart[g]
            val len = groupStart[g + 1] - srcStart
            exponents.copyInto(outExponents, outStart[i], srcStart, srcStart + len)
        }
        return ToleranceRowScale(outStart, outExponents)
    }

    fun sameExponents(other: ToleranceRowScale): Boolean =
        groupStart.contentEquals(other.groupStart) && exponents.contentEquals(other.exponents)

    @InternalKlauseApi
    companion object {
        // Construct a scale directly from precomputed group boundaries and row exponents (for example when mapping a
        // parent source's equilibrated exponents onto a projected block).
        fun ofExponents(groupStart: IntArray, exponents: IntArray): ToleranceRowScale {
            require(groupStart.isNotEmpty() && groupStart[0] == 0 && groupStart[groupStart.lastIndex] == exponents.size)
            return ToleranceRowScale(groupStart, exponents)
        }

        // Equilibrates the rows `forEachEntry` lists over `columns` columns. A non-finite coefficient leaves the
        // whole matrix unscaled, as does one whose nonzero magnitudes all lie inside the no-scaling window. Every
        // row visit and equilibration pass charges its entries to `control`; null once `control` stops.
        fun of(
            columns: Int,
            groups: Int,
            rowsOf: (group: Int) -> Int,
            control: ExecutionControl,
            forEachEntry: (group: Int, position: Int, entry: (column: Int, value: Double) -> Unit) -> Unit,
        ): ToleranceRowScale? {
            val groupStart = IntArray(groups + 1)
            for (group in 0 until groups) groupStart[group + 1] = groupStart[group] + rowsOf(group)
            val rows = groupStart[groups]
            val entries = EntryBuffer()
            var minimum = Double.MAX_VALUE
            var maximum = 0.0
            var finite = true
            for (group in 0 until groups) {
                for (position in 0 until groupStart[group + 1] - groupStart[group]) {
                    val row = groupStart[group] + position
                    val before = entries.size
                    forEachEntry(group, position) { column, value ->
                        val magnitude = abs(value)
                        if (!magnitude.isFinite()) finite = false
                        if (magnitude > 0.0) {
                            entries.add(row, column, value)
                            if (magnitude < minimum) minimum = magnitude
                            if (magnitude > maximum) maximum = magnitude
                        }
                    }
                    if (control.stoppedAfter(entries.size - before + 1L)) return null
                }
            }
            if (!finite || withinNoScalingWindow(minimum, maximum, entries.size)) {
                return ToleranceRowScale(groupStart, IntArray(rows))
            }
            val colPtr = IntArray(columns + 1)
            for (k in 0 until entries.size) colPtr[entries.columns[k] + 1]++
            for (column in 0 until columns) colPtr[column + 1] += colPtr[column]
            val next = colPtr.copyOf()
            val rowIdx = IntArray(entries.size)
            val values = DoubleArray(entries.size)
            for (k in 0 until entries.size) {
                val slot = next[entries.columns[k]]++
                rowIdx[slot] = entries.rows[k]
                values[slot] = entries.values[k]
            }
            val rowExponents = IntArray(rows)
            val completed = equilibrateByPowersOfTwo(columns, rows, colPtr, rowIdx, values, rowExponents,
                IntArray(columns), DEFAULT_EQUILIBRATION_PASSES, control)
            return if (completed) ToleranceRowScale(groupStart, rowExponents) else null
        }
    }
}

// The nonzero entries of a matrix in row order, before their column-major layout.
private class EntryBuffer {
    var size = 0
        private set
    var rows = IntArray(TOLERANCE_SCALE_INITIAL_ENTRIES)
        private set
    var columns = IntArray(TOLERANCE_SCALE_INITIAL_ENTRIES)
        private set
    var values = DoubleArray(TOLERANCE_SCALE_INITIAL_ENTRIES)
        private set

    fun add(row: Int, column: Int, value: Double) {
        if (size == rows.size) {
            rows = rows.copyOf(size * 2)
            columns = columns.copyOf(size * 2)
            values = values.copyOf(size * 2)
        }
        rows[size] = row
        columns[size] = column
        values[size] = value
        size++
    }
}

// `absolute * 2^-p`, the source residual `absolute` admits on a row of exponent `exponent`.
@InternalKlauseApi
fun absoluteRowSlack(absolute: BigFraction, exponent: Int): BigFraction = when {
    exponent == 0 || absolute.isZero -> absolute
    exponent < 0 -> absolute * BigFraction.ofInteger(BIG_ONE shl -exponent)
    else -> absolute * BigFraction.of(BIG_ONE, BIG_ONE shl exponent)
}

// One group per source row, over declaration-order columns; null once `control` stops.
@InternalKlauseApi
fun LinearSourceProblem.equilibratedRowScale(control: ExecutionControl): ToleranceRowScale? =
    ToleranceRowScale.of(variableValues.size, rowValues.size, { 1 }, control) { group, _, entry ->
        val row = rowValues[group]
        val cols = row.doubleColumns
        val coeffs = row.doubleCoeffs
        if (cols != null && coeffs != null) {
            for (i in cols.indices) entry(cols[i], coeffs[i])
        } else {
            for (term in row.termValues) entry(term.column, term.coefficient.toDouble())
        }
    }

@InternalKlauseApi
interface GuardedLinearRows {
    val guardedToleranceRows: List<LinearRow>
}

// An inactive guard consumes no allowance but maintains the same side indexes as an active one.
@InternalKlauseApi
val Factor.toleranceRows: List<LinearRow>
    get() = when (this) {
        is GuardedLinearRows -> guardedToleranceRows
        else -> when (val form = linearForm) {
            is LinearForm.Conjunction -> form.rowsForTolerance()
            else -> form?.rows.orEmpty()
        }
    }

// One group per factor holding its `toleranceRows`, over Boolean, then integer, then real columns; null once
// `control` stops.
@InternalKlauseApi
fun Problem.equilibratedRowScale(control: ExecutionControl): ToleranceRowScale? {
    val rows = Array<List<LinearRow>>(factors.size) { emptyList() }
    for (index in factors.indices) {
        if (control.stoppedAfter()) return null
        rows[index] = factors[index].toleranceRows
    }
    val columns = numBoolVars + numIntVars + numRealVars
    return ToleranceRowScale.of(columns, factors.size, { rows[it].size }, control) { group, position, entry ->
        val row = rows[group][position]
        val constants = row.constants
        for (index in 0 until row.size) {
            val reference = row.ref(index)
            val column = when {
                Term.isBool(reference) -> Lit.variable(Term.lit(reference))
                Term.isInt(reference) -> numBoolVars + Term.intVar(reference)
                else -> numBoolVars + numIntVars + Term.realVar(reference)
            }
            when (constants) {
                is IntegralConstants -> entry(column, constants.exactCoeff(index).toDouble())
                is RealConstants -> constants.forEachSource(index) { entry(column, it) }
            }
        }
    }
}
