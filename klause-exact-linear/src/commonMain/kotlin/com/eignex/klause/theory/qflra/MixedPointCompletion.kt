package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.linear.exactRow
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.round

internal fun completeMixedPoint(
    realColumns: Int,
    integerColumns: Int,
    primal: DoubleArray,
    rows: List<ExactRationalInequality>,
    stop: ExecutionControl,
    realCompletion: ((Int, List<ExactRationalInequality>, ExecutionControl) -> List<BigFraction>?)? = null,
    onRefuted: ((RefutedIntegerGuess) -> Unit)? = null,
): List<BigFraction>? {
    if (realColumns < 0 || integerColumns < 1 || realColumns.toLong() + integerColumns > primal.size.toLong()) {
        return null
    }
    if (stop()) return null
    val columns = realColumns + integerColumns
    // Rounded coordinates are trial values; they can authorize only a fully checked witness.
    val integers = ArrayList<BigFraction>()
    for (integer in 0 until integerColumns) {
        if (stop.stoppedAfter()) return null
        integers += BigFraction.ofDouble(round(primal[realColumns + integer])) ?: return null
    }
    val arithmetic = MixedPointArithmetic(stop)
    var rowWork = 0L
    for (row in rows) {
        val stepWork = row.columns.size.toLong() + 1L
        rowWork = saturatedAdd(rowWork, stepWork)
        if (stop.stoppedAfter(stepWork)) return null
        if (row.columns.any { it !in 0 until columns }) return null
        if (!row.coefficients.all(arithmetic::admitted) || !arithmetic.admitted(row.rhs)) return null
    }
    if (realColumns == 0) {
        if (stop.stoppedAfter(rowWork)) return null
        return integers.takeIf { arithmetic.satisfies(it, rows) && !stop() }
    }
    var realGuess: List<BigFraction>? = null
    for (reconstruct in listOf(false, true)) {
        val reals = ArrayList<BigFraction>()
        for (real in 0 until realColumns) {
            if (stop.stoppedAfter()) return null
            val value = if (reconstruct) {
                reconstructRational(primal[real], onStep = { stop.charge(1L) })?.fraction()
            } else {
                BigFraction.ofDouble(primal[real])
            }
            if (value == null) break
            reals += value
        }
        if (reals.size != realColumns) continue
        realGuess = reals
        val point = reals + integers
        if (stop.stoppedAfter(rowWork)) return null
        if (arithmetic.satisfies(point, rows) && !stop()) {
            return point
        }
    }
    val residual = ArrayList<ExactRationalInequality>()
    val residualSources = IntArrayList()
    var refuted = false
    fun refute(combination: FalseRowCombination) {
        val found = refuteIntegerGuess(combination, rows, realColumns, integers, arithmetic) ?: return
        refuted = true
        onRefuted?.invoke(found)
    }
    for ((source, row) in rows.withIndex()) {
        if (stop.stoppedAfter(row.columns.size.toLong() + 1L)) return null
        var bound = row.rhs
        val real = ArrayList<Int>()
        val coefficients = ArrayList<BigFraction>()
        for (index in row.columns.indices) {
            val column = row.columns[index]
            if (column < realColumns) {
                real += column
                coefficients += row.coefficients[index]
            } else {
                bound = arithmetic.subtractProduct(bound, row.coefficients[index], integers[column - realColumns])
                    ?: return null
            }
        }
        if (real.isEmpty()) {
            if (if (row.strict) BigFraction.ZERO >= bound else BigFraction.ZERO > bound) {
                refute(FalseRowCombination(intArrayOf(source), listOf(BigFraction.ONE)))
                return null
            }
        } else {
            residualSources.add(source)
            residual += ExactRationalInequality(real.toIntArray(), coefficients, bound, row.strict)
        }
    }
    if (residual.any { it.columns.size > 2 }) {
        val repair = prepareMixedEqualityRepair(realColumns, residual, stop) { found ->
            val sources = IntArray(found.rows.size) { residualSources[found.rows[it]] }
            refute(FalseRowCombination(sources, found.multipliers))
        }
        val repaired = realGuess?.let { repair?.point(it) }
        if (stop()) return null
        for (complete in listOf(false, true)) {
            val reals = if (complete) repair?.completePoint(residual, realCompletion) else repaired
            if (stop()) return null
            if (reals == null) continue
            val point = reals + integers
            if (!stop.stoppedAfter(rowWork) && arithmetic.satisfies(point, rows) && !stop()) {
                return point
            }
        }
        if (stop()) return null
        // The combination refutes these integers for every real completion, so the residual LP cannot find a point.
        if (refuted) return null
    }
    val reals = if (residual.isEmpty()) {
        if (stop.stoppedAfter(realColumns.toLong())) return null
        List(realColumns) { BigFraction.ZERO }
    } else {
        realCompletion?.invoke(realColumns, residual, stop) ?: return null
    }
    val point = reals + integers
    stop.charge(rowWork)
    val valid = !stop() && arithmetic.satisfies(point, rows) && !stop()
    return point.takeIf { valid }
}

// An integer-only consequence of the cited source rows that the rounded integers in guess violate. It holds at every
// point of the rows, but it is a conflict only where live integer bounds already exclude it.
internal class RefutedIntegerGuess(
    val sourceRows: IntArray,
    val consequence: ExactRationalInequality,
    val guess: List<BigFraction>,
)

// Re-adding the original rows makes the consequence independent of the elimination that proposed the multipliers.
internal fun refuteIntegerGuess(
    combination: FalseRowCombination,
    rows: List<ExactRationalInequality>,
    realColumns: Int,
    integers: List<BigFraction>,
    arithmetic: MixedPointArithmetic,
): RefutedIntegerGuess? {
    val coefficients = HashMap<Int, BigFraction>()
    var bound = BigFraction.ZERO
    var strict = false
    for ((index, source) in combination.rows.withIndex()) {
        val row = rows[source]
        val multiplier = combination.multipliers[index]
        if (multiplier <= BigFraction.ZERO) return null
        val negated = multiplier.negated()
        for (entry in row.columns.indices) {
            val column = row.columns[entry]
            coefficients[column] = arithmetic.subtractProduct(
                coefficients[column] ?: BigFraction.ZERO, negated, row.coefficients[entry],
            ) ?: return null
        }
        bound = arithmetic.subtractProduct(bound, negated, row.rhs) ?: return null
        strict = strict || row.strict
    }
    coefficients.entries.removeAll { it.value.isZero }
    if (coefficients.keys.any { it < realColumns }) return null
    val consequence = exactRow(coefficients, bound, strict)
    var slack = bound
    for (entry in consequence.columns.indices) {
        slack = arithmetic.subtractProduct(
            slack, consequence.coefficients[entry], integers[consequence.columns[entry] - realColumns],
        ) ?: return null
    }
    val violated = if (strict) slack <= BigFraction.ZERO else slack < BigFraction.ZERO
    return if (violated) RefutedIntegerGuess(combination.rows, consequence, integers) else null
}
