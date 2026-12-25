package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.admittedSourcePoint
import com.eignex.klause.lp.engine.reconstructRational
import com.eignex.klause.lp.exactRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.round

internal fun completeMixedPoint(
    realColumns: Int,
    integerColumns: Int,
    primal: DoubleArray,
    rows: List<ExactRationalInequality>,
    stop: ExecutionControl,
    onStage: ((String) -> Unit)? = null,
    realCompletion: ((Int, List<ExactRationalInequality>, ExecutionControl) -> List<BigFraction>?)? = null,
    onRefuted: ((RefutedIntegerGuess) -> Unit)? = null,
): List<BigFraction>? {
    onStage?.invoke("RECOVERY_ATTEMPT")
    fun declined(stage: String): List<BigFraction>? {
        onStage?.invoke(stage)
        return null
    }
    if (realColumns !in 0..MAX_REPAIR_COLUMNS || integerColumns !in 1..MAX_RECOVERY_INTEGER_COLUMNS ||
        rows.size > MAX_RECOVERY_ROWS
    ) {
        return declined("RECOVERY_INPUT")
    }
    if (stop()) return declined("RECOVERY_STOPPED")
    val columns = realColumns + integerColumns
    if (columns > MAX_RECOVERY_INTEGER_COLUMNS || primal.size < columns) return declined("RECOVERY_INPUT")
    // Rounded coordinates are trial values; they can authorize only a fully checked witness.
    val integers = ArrayList<BigFraction>(integerColumns)
    for (integer in 0 until integerColumns) {
        stop.charge(1L)
        if (stop()) return declined("RECOVERY_STOPPED")
        integers += BigFraction.ofDouble(round(primal[realColumns + integer]))
            ?: return declined("RECOVERY_INTEGER_INPUT")
    }
    val rowWork = rows.sumOf { it.columns.size.toLong() + 1L }
    for (row in rows) {
        stop.charge(row.columns.size.toLong() + 1L)
        if (stop()) return declined("RECOVERY_STOPPED")
        if (row.columns.any { it !in 0 until columns } ||
            !row.coefficients.admittedSourcePoint() || !listOf(row.rhs).admittedSourcePoint()
        ) return declined("RECOVERY_SOURCE_INPUT")
    }
    val arithmetic = MixedPointArithmetic(stop)
    if (realColumns == 0) {
        stop.charge(rowWork)
        if (stop()) return declined("RECOVERY_STOPPED")
        return if (arithmetic.satisfies(integers, rows) && !stop()) {
            onStage?.invoke("RECOVERY_INTEGER_POINT")
            integers
        } else {
            declined(if (stop()) "RECOVERY_STOPPED" else "RECOVERY_INTEGER_ROWS")
        }
    }
    var realGuess: List<BigFraction>? = null
    for (reconstruct in listOf(false, true)) {
        val reals = ArrayList<BigFraction>(realColumns)
        for (real in 0 until realColumns) {
            stop.charge(1L)
            if (stop()) return declined("RECOVERY_STOPPED")
            val value = if (reconstruct) {
                reconstructRational(primal[real], onStep = { stop.charge(1L) })?.let {
                    BigFraction.of(it.numerator, it.denominator)
                }
            } else {
                BigFraction.ofDouble(primal[real])
            }
            if (value == null) break
            reals += value
        }
        if (reals.size != realColumns) continue
        realGuess = reals
        val point = reals + integers
        stop.charge(rowWork)
        if (stop()) return declined("RECOVERY_STOPPED")
        if (arithmetic.satisfies(point, rows) && !stop()) {
            onStage?.invoke(if (reconstruct) "RECOVERY_RECONSTRUCTED_POINT" else "RECOVERY_IEEE_POINT")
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
        stop.charge(row.columns.size.toLong() + 1L)
        if (stop()) return declined("RECOVERY_STOPPED")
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
                    ?: return declined(if (stop()) "RECOVERY_STOPPED" else "RECOVERY_RATIONAL_RANGE")
            }
        }
        if (real.isEmpty()) {
            if (if (row.strict) BigFraction.ZERO >= bound else BigFraction.ZERO > bound) {
                refute(FalseRowCombination(intArrayOf(source), listOf(BigFraction.ONE)))
                return declined("RECOVERY_INTEGER_ROWS")
            }
        } else {
            residualSources.add(source)
            residual += ExactRationalInequality(real.toIntArray(), coefficients, bound, row.strict)
        }
    }
    if (residual.any { it.columns.size > 2 }) {
        onStage?.invoke("RECOVERY_EQUALITY_REPAIR_ATTEMPT")
        val repair = prepareMixedEqualityRepair(realColumns, residual, stop, onStage) { found ->
            val sources = IntArray(found.rows.size) { residualSources[found.rows[it]] }
            refute(FalseRowCombination(sources, found.multipliers))
        }
        val repaired = realGuess?.let { repair?.point(it) }
        if (stop()) return declined("RECOVERY_STOPPED")
        for (complete in listOf(false, true)) {
            val reals = if (complete) repair?.completePoint(residual, realCompletion) else repaired
            if (stop()) return declined("RECOVERY_STOPPED")
            if (reals == null) continue
            val point = reals + integers
            stop.charge(rowWork)
            if (!stop() && arithmetic.satisfies(point, rows) && !stop()) {
                onStage?.invoke(if (complete) "RECOVERY_EQUALITY_RESIDUAL_POINT" else "RECOVERY_EQUALITY_POINT")
                return point
            }
            onStage?.invoke("RECOVERY_EQUALITY_REJECTED")
        }
        if (stop()) return declined("RECOVERY_STOPPED")
        onStage?.invoke("RECOVERY_EQUALITY_NO_POINT")
        // The combination refutes these integers for every real completion, so the residual LP cannot find a point.
        if (refuted) return declined("RECOVERY_INTEGERS_REFUTED")
    }
    val reals = if (residual.isEmpty()) {
        List(realColumns) { BigFraction.ZERO }
    } else {
        realCompletion?.invoke(realColumns, residual, stop) ?: return declined("RECOVERY_LP_NO_POINT")
    }
    val point = reals + integers
    stop.charge(rowWork)
    val valid = !stop() && arithmetic.satisfies(point, rows) && !stop()
    onStage?.invoke(if (valid) "RECOVERY_LP_POINT" else "RECOVERY_LP_NO_POINT")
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
