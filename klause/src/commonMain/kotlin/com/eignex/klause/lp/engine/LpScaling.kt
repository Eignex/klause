package com.eignex.klause.lp.engine

import com.eignex.klause.util.DEFAULT_EQUILIBRATION_PASSES
import com.eignex.klause.util.equilibrateByPowersOfTwo
import com.eignex.klause.util.powerOfTwo
import kotlin.math.abs
import kotlin.math.pow

internal data class LpScalingOptions(
    val enabled: Boolean = true,
    val equilibrationPasses: Int = DEFAULT_EQUILIBRATION_PASSES,
    val numericalMode: Boolean = false,
) {
    init {
        require(equilibrationPasses in 1..MAX_EQUILIBRATION_PASSES)
    }
}

internal const val NO_OBJECTIVE_COST = -1
private const val MULTIPLE_OBJECTIVE_COSTS = -2

internal enum class LpScalingDecline {
    DISABLED,
    ALREADY_CONDITIONED,
    NONFINITE_SOURCE,
    PROJECTION_LOSS,
    UNSAFE_TRANSFORM,
    UPDATE_UNSAFE,
}

internal data class LpScalingMetrics(
    val eligible: Boolean = false,
    val applied: Boolean = false,
    val fallbacks: Int = 0,
    val decline: LpScalingDecline? = null,
    val transformedValues: Int = 0,
    val beforeMatrixRatio: Double = 1.0,
    val beforeRowRatio: Double = 1.0,
    val beforeColumnRatio: Double = 1.0,
    val afterMatrixRatio: Double = 1.0,
    val afterRowRatio: Double = 1.0,
    val afterColumnRatio: Double = 1.0,
    val sourcePrimalResidual: Double = 0.0,
    val sourceBoundViolation: Double = 0.0,
    val sourceBasicDualResidual: Double = 0.0,
    // Modeled entries visited by conditioning scans, matrix and vector copies, and equilibration.
    val work: Long = 0L,
)

// Exact authority never enters this view. With row exponents p and column exponents q the simplex sees
// 2^p M 2^q z = 2^p b, where source shifted coordinates satisfy x = 2^q z. The logical exponent q(n+i) = -p(i)
// keeps every logical column equal to e_i.
internal class LpScalingView private constructor(
    val source: LpModel,
    val rowExponents: IntArray,
    val columnExponents: IntArray,
    val colPtr: IntArray,
    val rowIdx: IntArray,
    val colVal: DoubleArray,
    private val rhs: DoubleArray,
    private val cost: DoubleArray,
    private val lower: DoubleArray,
    private val upper: DoubleArray,
    val metrics: LpScalingMetrics,
    val version: Long = scaleVersion(rowExponents, columnExponents),
    val numericalMode: Boolean = false,
) {
    val applied: Boolean get() = metrics.applied
    val n: Int get() = source.n
    val m: Int get() = source.m
    val numVars: Int get() = source.numVars

    fun rhsD(row: Int): Double = rhs[row]
    fun costD(column: Int): Double = cost[column]
    fun sharesCostsWith(other: LpScalingView): Boolean = cost === other.cost

    fun prefixScaleVersion(prefixRows: Int = m, prefixCols: Int = n): Long =
        scaleVersion(rowExponents, columnExponents, prefixRows, prefixCols)

    fun matchesScalePrefix(prefixRows: Int, prefixCols: Int, expectedVersion: Long): Boolean =
        prefixRows in 0..rowExponents.size && prefixCols in 0..n &&
            prefixScaleVersion(prefixRows, prefixCols) == expectedVersion
    fun lowerD(column: Int): Double = lower[column]
    fun upperD(column: Int): Double = upper[column]

    // The value a nonbasic column holds at its bound. Basic and free columns have none.
    fun seat(side: VarStatus, column: Int): Double = when (side) {
        VarStatus.AT_UPPER -> upperD(column)
        VarStatus.AT_LOWER, VarStatus.FIXED -> lowerD(column)
        VarStatus.FREE, VarStatus.BASIC -> 0.0
    }

    fun objectiveCostColumn(): Int {
        var column = NO_OBJECTIVE_COST
        for (j in cost.indices) {
            if (cost[j] == 0.0) continue
            if (column != NO_OBJECTIVE_COST) return MULTIPLE_OBJECTIVE_COSTS
            column = j
        }
        return column
    }

    fun boundRangeD(column: Int): Double {
        if (!source.hasFiniteLower(column) || !source.hasFiniteUpper(column)) return Double.MAX_VALUE
        val sourceRange = if (numericalMode || source.exactState == null) {
            source.upperD(column) - source.lowerD(column)
        } else {
            (source.exactUpper(column) - source.exactLower(column)).toDouble()
        }
        if (!sourceRange.isFinite()) return Double.MAX_VALUE
        return requireMapped(sourceRange, -columnExponents[column])
    }

    inline fun forEachInColumn(column: Int, action: (row: Int, value: Double) -> Unit) {
        for (k in colPtr[column] until colPtr[column + 1]) action(rowIdx[k], colVal[k])
    }

    fun sourceCoordinate(column: Int, scaled: Double): Double = requireMapped(scaled, columnExponents[column])
    fun sourceDual(row: Int, scaled: Double): Double = requireMapped(scaled, rowExponents[row])

    // The scaled basis is 2^P B 2^Q_B, so a scaled transpose row ρ_s = B_s⁻ᵀeᵢ maps back as
    // ρ(r) = 2^(q(b) + p(r)) ρ_s(r) for the slot's basic column b. Underflow is harmless for a rounding guide;
    // false on a non-finite entry.
    fun sourceTransposeRow(basicColumn: Int, row: DoubleArray): Boolean {
        require(row.size == m)
        val columnExponent = columnExponents[basicColumn]
        for (r in row.indices) {
            if (applied) row[r] = scalePowerOfTwo(row[r], columnExponent + rowExponents[r])
            if (!row[r].isFinite()) return false
        }
        return true
    }

    // Scales a source-unit RHS entry of `Bᵀ·ρ = d` into the scaled system `B_sᵀ·(2^-P ρ) = 2^Q_B d`.
    fun scaleTransposeRhsEntry(basicColumn: Int, value: Double): Double =
        if (applied) scalePowerOfTwo(value, columnExponents[basicColumn]) else value

    // Maps `y = 2^-P ρ` back to source units `ρ(r) = 2^p(r) y(r)`.
    fun unscaleTransposeRow(row: DoubleArray): Boolean {
        require(row.size == m)
        for (r in row.indices) {
            if (applied) row[r] = scalePowerOfTwo(row[r], rowExponents[r])
            if (!row[r].isFinite()) return false
        }
        return true
    }

    fun refreshWorkBound(next: LpModel): Long {
        val changes = next.exactState?.projectedScalarChanges(source, next)
        if (changes != null) {
            val bounds = changes.bounds.size.toLong()
            val costs = changes.costs.size.toLong()
            return 2L * bounds + costs + (if (applied) bounds + costs else 0L) +
                (if (bounds > 0L) 2L * numVars else 0L) + (if (costs > 0L) numVars.toLong() else 0L)
        }
        return if (applied) 6L * next.m + 16L * next.numVars + 64L
        else 2L * next.m + 8L * next.numVars + 32L
    }

    // Keeps the matrix scale; null leaves this view untouched.
    fun refresh(next: LpModel): LpScalingView? {
        if (next.n != n || next.m != m) return null
        next.exactState?.projectedScalarChanges(source, next)?.let { changes ->
            return refreshTracked(next, changes)
        }
        var nextRhs = rhs
        var nextCost = cost
        var nextLower = lower
        var nextUpper = upper
        var copied = 0L
        if (!applied) {
            for (i in rhs.indices) {
                nextRhs = refreshedValue(rhs, nextRhs, i, next.rhsD(i), prefixOnly = true) { copied += it }
            }
            for (j in cost.indices) {
                nextCost = refreshedValue(cost, nextCost, j, next.costD(j), prefixOnly = true) { copied += it }
            }
            for (j in lower.indices) {
                nextLower = refreshedValue(lower, nextLower, j, next.lowerD(j), prefixOnly = true) { copied += it }
            }
            for (j in upper.indices) {
                nextUpper = refreshedValue(upper, nextUpper, j, next.upperD(j), prefixOnly = true) { copied += it }
            }
        } else {
            if ((!numericalMode && projectionLostNonzero(next)) || !next.objConstantD.isFinite()) return null
            for (i in rhs.indices) {
                val value = checkedScale(next.rhsD(i), rowExponents[i])
                if (value.isNaN()) return null
                nextRhs = refreshedValue(rhs, nextRhs, i, value, prefixOnly = true) { copied += it }
            }
            for (j in cost.indices) {
                val costValue = checkedScale(next.costD(j), columnExponents[j])
                if (costValue.isNaN()) return null
                nextCost = refreshedValue(cost, nextCost, j, costValue, prefixOnly = true) { copied += it }
                val lowerValue = if (next.hasFiniteLower(j)) {
                    checkedScale(next.lowerD(j), -columnExponents[j])
                } else {
                    0.0
                }
                if (lowerValue.isNaN()) return null
                nextLower = refreshedValue(lower, nextLower, j, lowerValue, prefixOnly = true) { copied += it }
                val upperValue = if (next.hasFiniteUpper(j)) {
                    checkedScale(next.upperD(j), -columnExponents[j])
                } else {
                    0.0
                }
                if (upperValue.isNaN()) return null
                nextUpper = refreshedValue(upper, nextUpper, j, upperValue, prefixOnly = true) { copied += it }
            }
        }
        return LpScalingView(
            next,
            rowExponents,
            columnExponents,
            colPtr,
            rowIdx,
            colVal,
            nextRhs,
            nextCost,
            nextLower,
            nextUpper,
            metrics.copy(
                sourcePrimalResidual = 0.0,
                sourceBoundViolation = 0.0,
                sourceBasicDualResidual = 0.0,
                work = vectorWork(next) + (if (applied) next.m.toLong() + next.numVars else 0L) + copied,
            ),
            version = version,
            numericalMode = numericalMode,
        )
    }

    private fun refreshTracked(next: LpModel, changes: LpProjectedScalarChanges): LpScalingView? {
        var nextCost = cost
        var nextLower = lower
        var nextUpper = upper
        if (applied && !next.objConstantD.isFinite()) return null
        for (column in changes.bounds) {
            val lowerValue = next.lowerD(column)
            val upperValue = next.upperD(column)
            if (applied) {
                if (!numericalMode) {
                    val bounds = requireNotNull(next.exactState).model.column(column).bounds
                    if ((lowerValue == 0.0 && bounds.lower?.number?.value?.isZero == false) ||
                        (upperValue == 0.0 && bounds.upper?.number?.value?.isZero == false)
                    ) {
                        return null
                    }
                }
                val scaledLower = if (next.hasFiniteLower(column)) {
                    checkedScale(lowerValue, -columnExponents[column])
                } else {
                    0.0
                }
                if (scaledLower.isNaN()) return null
                val scaledUpper = if (next.hasFiniteUpper(column)) {
                    checkedScale(upperValue, -columnExponents[column])
                } else {
                    0.0
                }
                if (scaledUpper.isNaN()) return null
                nextLower = refreshedValue(lower, nextLower, column, scaledLower)
                nextUpper = refreshedValue(upper, nextUpper, column, scaledUpper)
            } else {
                nextLower = refreshedValue(lower, nextLower, column, lowerValue)
                nextUpper = refreshedValue(upper, nextUpper, column, upperValue)
            }
        }
        for (column in changes.costs) {
            val value = next.costD(column)
            val scaled = if (applied) checkedScale(value, columnExponents[column]) else value
            if (applied && scaled.isNaN()) return null
            nextCost = refreshedValue(cost, nextCost, column, scaled)
        }
        val work = 2L * changes.bounds.size + changes.costs.size +
            (if (applied) changes.bounds.size.toLong() + changes.costs.size else 0L) +
            copiedValues(cost, nextCost) + copiedValues(lower, nextLower) + copiedValues(upper, nextUpper)
        return LpScalingView(
            next, rowExponents, columnExponents, colPtr, rowIdx, colVal, rhs, nextCost, nextLower, nextUpper,
            metrics.copy(
                sourcePrimalResidual = 0.0,
                sourceBoundViolation = 0.0,
                sourceBasicDualResidual = 0.0,
                work = work,
            ),
            version = version,
            numericalMode = numericalMode,
        )
    }

    companion object {
        fun create(model: LpModel, options: LpScalingOptions = LpScalingOptions()): LpScalingView {
            val numericalMode = options.numericalMode
            val conditioning = lpConditioning(model)
            if (!options.enabled) {
                return identity(
                    model, conditioning, LpScalingDecline.DISABLED, eligible = false, numericalMode = numericalMode,
                )
            }
            if (conditioning.withinHighsNoScalingWindow) {
                return identity(
                    model, conditioning, LpScalingDecline.ALREADY_CONDITIONED, eligible = false,
                    numericalMode = numericalMode,
                )
            }
            val sourceValues = sourceMatrix(model)
            val entries = sourceValues?.values?.size?.toLong() ?: conditioning.entries.toLong()
            var work = matrixCopyWork(model, entries)
            if (sourceValues == null) {
                return identity(
                    model, conditioning, LpScalingDecline.NONFINITE_SOURCE, eligible = true, work, numericalMode,
                )
            }
            work += model.m.toLong() + model.numVars
            if (!numericalMode && projectionLostNonzero(model)) {
                return identity(
                    model, conditioning, LpScalingDecline.PROJECTION_LOSS, eligible = true, work, numericalMode,
                )
            }
            val rowExponents = IntArray(model.m)
            val columnExponents = IntArray(model.numVars)
            equilibrateByPowersOfTwo(
                model.n,
                model.m,
                sourceValues.colPtr,
                sourceValues.rowIdx,
                sourceValues.values,
                rowExponents,
                columnExponents,
                options.equilibrationPasses,
            )
            for (i in 0 until model.m) columnExponents[model.n + i] = -rowExponents[i]
            work += options.equilibrationPasses * (2L * entries + model.m + model.n) + entries

            val scaledValues = DoubleArray(sourceValues.values.size)
            for (j in 0 until model.n) {
                for (k in sourceValues.colPtr[j] until sourceValues.colPtr[j + 1]) {
                    val exponent = rowExponents[sourceValues.rowIdx[k]] + columnExponents[j]
                    val value = checkedScale(sourceValues.values[k], exponent)
                    if (value.isNaN()) return identity(
                        model,
                        conditioning,
                        LpScalingDecline.UNSAFE_TRANSFORM,
                        eligible = true,
                        work,
                        numericalMode,
                    )
                    scaledValues[k] = value
                }
            }
            work += vectorWork(model)
            val vectors = scaledVectors(model, rowExponents, columnExponents)
                ?: return identity(
                    model, conditioning, LpScalingDecline.UNSAFE_TRANSFORM, eligible = true, work, numericalMode,
                )
            val after = conditioning(
                model.n,
                model.m,
                sourceValues.colPtr,
                sourceValues.rowIdx,
                scaledValues,
            )
            return LpScalingView(
                model,
                rowExponents,
                columnExponents,
                sourceValues.colPtr,
                sourceValues.rowIdx,
                scaledValues,
                vectors.rhs,
                vectors.cost,
                vectors.lower,
                vectors.upper,
                LpScalingMetrics(
                    eligible = true,
                    applied = true,
                    transformedValues = scaledValues.size + model.m + 3 * model.numVars,
                    beforeMatrixRatio = conditioning.matrixRatio,
                    beforeRowRatio = conditioning.rowRatio,
                    beforeColumnRatio = conditioning.columnRatio,
                    afterMatrixRatio = after.matrixRatio,
                    afterRowRatio = after.rowRatio,
                    afterColumnRatio = after.columnRatio,
                    work = conditioningWork(model, conditioning) + work + entries + model.m,
                ),
                numericalMode = numericalMode,
            )
        }

        // The most `LpScalingMetrics.work` `create` can charge: every allowed equilibration pass, then an identity
        // copy.
        fun constructionWorkBound(model: LpModel): Long {
            val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n].toLong()
            val conditioning = entries + model.m
            val equilibration = MAX_EQUILIBRATION_PASSES * (2L * entries + model.m + model.n) + entries
            return 2L * conditioning + 2L * matrixCopyWork(model, entries) + model.m + model.numVars +
                equilibration + 2L * vectorWork(model)
        }

        fun identityAfterFallback(
            model: LpModel,
            previous: LpScalingMetrics,
            numericalMode: Boolean = false,
        ): LpScalingView {
            val conditioning = lpConditioning(model)
            return identity(
                model, conditioning, LpScalingDecline.UPDATE_UNSAFE, eligible = previous.eligible,
                numericalMode = numericalMode,
            ).let {
                LpScalingView(
                    it.source,
                    it.rowExponents,
                    it.columnExponents,
                    it.colPtr,
                    it.rowIdx,
                    it.colVal,
                    it.rhs,
                    it.cost,
                    it.lower,
                    it.upper,
                    it.metrics.copy(fallbacks = previous.fallbacks + 1),
                    numericalMode = numericalMode,
                )
            }
        }

        private fun identity(
            model: LpModel,
            conditioning: LpConditioning,
            decline: LpScalingDecline,
            eligible: Boolean,
            priorWork: Long = 0L,
            numericalMode: Boolean = false,
        ): LpScalingView {
            val matrix = sourceMatrixUnchecked(model)
            val vectors = sourceVectors(model)
            val work = conditioningWork(model, conditioning) + priorWork +
                matrixCopyWork(model, matrix.values.size.toLong()) + vectorWork(model)
            return LpScalingView(
                model,
                IntArray(model.m),
                IntArray(model.numVars),
                matrix.colPtr,
                matrix.rowIdx,
                matrix.values,
                vectors.rhs,
                vectors.cost,
                vectors.lower,
                vectors.upper,
                LpScalingMetrics(
                    eligible = eligible,
                    applied = false,
                    decline = decline,
                    beforeMatrixRatio = conditioning.matrixRatio,
                    beforeRowRatio = conditioning.rowRatio,
                    beforeColumnRatio = conditioning.columnRatio,
                    afterMatrixRatio = conditioning.matrixRatio,
                    afterRowRatio = conditioning.rowRatio,
                    afterColumnRatio = conditioning.columnRatio,
                    work = work,
                ),
                numericalMode = numericalMode,
            )
        }
    }
}

// The scan `lpConditioning` makes over the nonzeros and its per-row extremes.
private fun conditioningWork(model: LpModel, conditioning: LpConditioning): Long =
    conditioning.entries.toLong() + model.m

// Counting then filling a column-major copy of `entries` nonzeros.
private fun matrixCopyWork(model: LpModel, entries: Long): Long = 2L * entries + model.n + 1

// One pass over the right-hand side and the per-column cost and bounds.
private fun vectorWork(model: LpModel): Long = model.m.toLong() + 3L * model.numVars

private class NumericalMatrix(val colPtr: IntArray, val rowIdx: IntArray, val values: DoubleArray)

private class NumericalVectors(
    val rhs: DoubleArray,
    val cost: DoubleArray,
    val lower: DoubleArray,
    val upper: DoubleArray,
)

private fun sourceMatrix(model: LpModel): NumericalMatrix? {
    val matrix = sourceMatrixUnchecked(model)
    return matrix.takeIf { it.values.all(Double::isFinite) }
}

private fun sourceMatrixUnchecked(model: LpModel): NumericalMatrix {
    val pointers = IntArray(model.n + 1)
    var entries = 0
    for (j in 0 until model.n) {
        model.forEachInColumnD(j) { _, _ -> entries++ }
        pointers[j + 1] = entries
    }
    val rows = IntArray(entries)
    val values = DoubleArray(entries)
    var k = 0
    for (j in 0 until model.n) {
        model.forEachInColumnD(j) { row, value ->
            rows[k] = row
            values[k] = value
            k++
        }
    }
    return NumericalMatrix(pointers, rows, values)
}

private inline fun refreshedValue(
    previous: DoubleArray,
    current: DoubleArray,
    index: Int,
    value: Double,
    prefixOnly: Boolean = false,
    onCopy: (Int) -> Unit = {},
): DoubleArray {
    if (current[index].toRawBits() == value.toRawBits()) return current
    val next = if (current === previous) {
        // A dense refresh writes the remaining suffix, so only its already-visited prefix needs copying.
        val copied = if (prefixOnly) index else previous.size
        val allocated = if (prefixOnly) DoubleArray(previous.size) else previous.copyOf()
        if (prefixOnly) previous.copyInto(allocated, endIndex = copied)
        onCopy(copied)
        allocated
    } else {
        current
    }
    next[index] = value
    return next
}

private fun copiedValues(previous: DoubleArray, current: DoubleArray): Long =
    if (previous === current) 0L else previous.size.toLong()

private fun sourceVectors(model: LpModel): NumericalVectors = NumericalVectors(
    DoubleArray(model.m) { model.rhsD(it) },
    DoubleArray(model.numVars) { model.costD(it) },
    DoubleArray(model.numVars) { model.lowerD(it) },
    DoubleArray(model.numVars) { model.upperD(it) },
)

private fun scaledVectors(model: LpModel, rowExponents: IntArray, columnExponents: IntArray): NumericalVectors? {
    if (!model.objConstantD.isFinite()) return null
    val rhs = DoubleArray(model.m)
    val cost = DoubleArray(model.numVars)
    val lower = DoubleArray(model.numVars)
    val upper = DoubleArray(model.numVars)
    for (i in rhs.indices) {
        rhs[i] = checkedScale(model.rhsD(i), rowExponents[i])
        if (rhs[i].isNaN()) return null
    }
    for (j in cost.indices) {
        cost[j] = checkedScale(model.costD(j), columnExponents[j])
        if (cost[j].isNaN()) return null
        lower[j] = if (model.hasFiniteLower(j)) {
            checkedScale(model.lowerD(j), -columnExponents[j])
        } else {
            0.0
        }
        if (lower[j].isNaN()) return null
        upper[j] = if (model.hasFiniteUpper(j)) {
            checkedScale(model.upperD(j), -columnExponents[j])
        } else {
            0.0
        }
        if (upper[j].isNaN()) return null
    }
    return NumericalVectors(rhs, cost, lower, upper)
}

private fun projectionLostNonzero(model: LpModel): Boolean {
    model.exactState?.projectionLostNonzero(model)?.let { return it }
    val exact = model.exactState?.model ?: return false
    for (i in 0 until model.m) if (!exact.rhs(i).value.isZero && model.rhsD(i) == 0.0) return true
    for (j in 0 until model.numVars) {
        if (!exact.objective.cost(j).value.isZero && model.costD(j) == 0.0) return true
        val bounds = exact.column(j).bounds
        if (bounds.lower?.number?.value?.isZero == false && model.lowerD(j) == 0.0) return true
        if (bounds.upper?.number?.value?.isZero == false && model.upperD(j) == 0.0) return true
        if (j < model.n && !exact.column(j).origin.value.isZero && model.loShiftD(j) == 0.0) return true
    }
    return false
}

private fun conditioning(n: Int, m: Int, colPtr: IntArray, rowIdx: IntArray, values: DoubleArray): LpConditioning {
    if (n == 0 || m == 0 || values.isEmpty()) return LpConditioning.EMPTY
    val rowMin = DoubleArray(m) { Double.MAX_VALUE }
    val rowMax = DoubleArray(m)
    var minimum = Double.MAX_VALUE
    var maximum = 0.0
    var columnRatio = 1.0
    for (j in 0 until n) {
        var columnMin = Double.MAX_VALUE
        var columnMax = 0.0
        for (k in colPtr[j] until colPtr[j + 1]) {
            val magnitude = abs(values[k])
            if (magnitude == 0.0) continue
            val row = rowIdx[k]
            minimum = minOf(minimum, magnitude)
            maximum = maxOf(maximum, magnitude)
            columnMin = minOf(columnMin, magnitude)
            columnMax = maxOf(columnMax, magnitude)
            rowMin[row] = minOf(rowMin[row], magnitude)
            rowMax[row] = maxOf(rowMax[row], magnitude)
        }
        if (columnMax > 0.0) columnRatio = maxOf(columnRatio, columnMax / columnMin)
    }
    var rowRatio = 1.0
    for (i in 0 until m) if (rowMax[i] > 0.0) rowRatio = maxOf(rowRatio, rowMax[i] / rowMin[i])
    return LpConditioning(minimum, maximum, rowRatio, columnRatio, values.size)
}

private fun requireMapped(value: Double, exponent: Int): Double {
    val mapped = checkedScale(value, exponent)
    if (mapped.isNaN()) throw LpScalingArithmeticException()
    return mapped
}

// A valid transform is finite; NaN carries a decline without boxing every mapped entry.
private fun checkedScale(value: Double, exponent: Int): Double {
    if (!value.isFinite()) return Double.NaN
    if (value == 0.0 || exponent == 0) return value
    var scaled = value
    var remaining = exponent
    while (remaining != 0) {
        val step = remaining.coerceIn(-EXPONENT_STEP, EXPONENT_STEP)
        scaled *= 2.0.pow(step)
        if (!scaled.isFinite() || scaled == 0.0) return Double.NaN
        remaining -= step
    }
    if (scaled.isSubnormal()) return Double.NaN
    var restored = scaled
    remaining = -exponent
    while (remaining != 0) {
        val step = remaining.coerceIn(-EXPONENT_STEP, EXPONENT_STEP)
        restored *= 2.0.pow(step)
        if (!restored.isFinite() || restored == 0.0) return Double.NaN
        remaining -= step
    }
    return if (restored.toRawBits() == value.toRawBits()) scaled else Double.NaN
}

private fun scalePowerOfTwo(value: Double, exponent: Int): Double {
    if (value == 0.0 || exponent == 0) return value
    var scaled = value
    var remaining = exponent
    while (remaining != 0 && scaled.isFinite() && scaled != 0.0) {
        val step = remaining.coerceIn(-EXPONENT_STEP, EXPONENT_STEP)
        scaled *= powerOfTwo(step)
        remaining -= step
    }
    return scaled
}

private fun Double.isSubnormal(): Boolean = this != 0.0 && ((toRawBits() ushr 52) and 0x7ffL) == 0L

private fun scaleVersion(
    rows: IntArray,
    columns: IntArray,
    rowCount: Int = rows.size,
    colCount: Int = columns.size,
): Long {
    var hash = -3750763034362895579L
    for (i in 0 until rowCount) hash = (hash xor rows[i].toLong()) * 1099511628211L
    hash = (hash xor -1L) * 1099511628211L
    for (j in 0 until colCount) hash = (hash xor columns[j].toLong()) * 1099511628211L
    return hash
}

internal class LpScalingArithmeticException : ArithmeticException("unsafe scaled numerical mapping")

private const val EXPONENT_STEP = 512
