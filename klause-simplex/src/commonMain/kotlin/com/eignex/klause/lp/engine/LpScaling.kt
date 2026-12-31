package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.DEFAULT_EQUILIBRATION_PASSES
import com.eignex.klause.util.numeric.equilibrateByPowersOfTwo
import com.eignex.klause.util.numeric.roundedBinaryLog
import com.eignex.klause.util.powerOfTwo
import kotlin.math.abs

@InternalKlauseApi
data class LpScalingOptions(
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

@InternalKlauseApi
enum class LpScalingDecline {
    DISABLED,
    ALREADY_CONDITIONED,
    NONFINITE_SOURCE,
    PROJECTION_LOSS,
    UNSAFE_TRANSFORM,
    UPDATE_UNSAFE,
}

@InternalKlauseApi
data class LpScalingMetrics(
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

// Exact authority never enters this view. With row exponents p, column exponents q and objective cost exponent k,
// the simplex sees 2^p M 2^q z = 2^p b with scaled costs 2^(q + k) c, where source shifted coordinates satisfy
// x = 2^q z, source duals satisfy y(i) = 2^(p(i) - k) y_s(i), and the source objective sum satisfies
// c^T x = 2^(-k) c_s^T z. The logical exponent q(n+i) = -p(i) keeps every logical column equal to e_i.
@InternalKlauseApi
class LpScalingView private constructor(
    val source: LpModel,
    val rowExponents: IntArray,
    val columnExponents: IntArray,
    private val matrix: NumericalMatrix,
    vectors: NumericalVectors,
    val metrics: LpScalingMetrics,
    val numericalMode: Boolean,
    val costExponent: Int = 0,
    val version: Long = scaleVersion(rowExponents, columnExponents),
) {
    val colPtr: IntArray = matrix.colPtr
    val rowIdx: IntArray = matrix.rowIdx
    val colVal: DoubleArray = matrix.values
    private val rhs: DoubleArray = vectors.rhs
    private val cost: LpDoubleVector = vectors.cost
    private val lower: LpDoubleVector = vectors.lower
    private val upper: LpDoubleVector = vectors.upper
    val applied: Boolean get() = metrics.applied
    val n: Int get() = source.n
    val m: Int get() = source.m
    val numVars: Int get() = source.numVars

    // Scaled by `create`, not by the view that replaces it after a numerical failure.
    val equilibrated: Boolean get() = applied && metrics.decline == null

    fun withFallbacks(count: Int): LpScalingView = LpScalingView(
        source, rowExponents, columnExponents, matrix, NumericalVectors(rhs, cost, lower, upper),
        metrics.copy(fallbacks = count),
        numericalMode = numericalMode,
        costExponent = costExponent,
        version = version,
    )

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
        cost.forEachIndexed { j, value ->
            if (value != 0.0) {
                if (column != NO_OBJECTIVE_COST) {
                    column = MULTIPLE_OBJECTIVE_COSTS
                    return@forEachIndexed false
                }
                column = j
            }
            true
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
    fun sourceDual(row: Int, scaled: Double): Double = requireMapped(scaled, rowExponents[row] - costExponent)
    fun sourceRayDual(row: Int, scaled: Double): Double = requireMapped(scaled, rowExponents[row])

    // Scales a source-unit row residual `A x + s - b` into the equilibrated row norm `2^p(i) r(i)`.
    fun scaleRowResidual(row: Int, sourceResidual: Double): Double =
        if (applied) scalePowerOfTwo(sourceResidual, rowExponents[row]) else sourceResidual

    // Scales a source-unit column bound violation into the equilibrated column norm `2^-q(j) v(j)`.
    fun scaleColumnResidual(column: Int, sourceViolation: Double): Double =
        if (applied) scalePowerOfTwo(sourceViolation, -columnExponents[column]) else sourceViolation

    // Unscales a scaled objective sum `c_s^T z` back to source units `2^(-costExponent) c_s^T z`.
    // Underflow of near-zero cancellation noise is harmless; non-finite results reject.
    fun sourceObjective(scaledSum: Double): Double {
        if (costExponent == 0 || scaledSum == 0.0) return scaledSum
        val mapped = scalePowerOfTwo(scaledSum, -costExponent)
        if (!mapped.isFinite()) throw LpScalingArithmeticException()
        return mapped
    }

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
            val bounds = changes.bounds.size
            val costs = changes.costs.size
            val boundCopy = LpDoubleVector.updateCopyWorkBound(numVars, bounds)
            val costCopy = LpDoubleVector.updateCopyWorkBound(numVars, costs)
            return 2L * bounds + costs + (if (applied) bounds.toLong() + costs else 0L) +
                2L * boundCopy + costCopy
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
        var copied = 0L
        val nextCost: LpDoubleVector
        val nextLower: LpDoubleVector
        val nextUpper: LpDoubleVector
        val onCopy: (Int, Int) -> Unit = { leafValues, _ -> copied += leafValues }
        if (!applied) {
            for (i in rhs.indices) {
                nextRhs = refreshedRhsValue(rhs, nextRhs, i, next.rhsD(i)) { copied += it }
            }
            nextCost = cost.mapChanged(onCopy) { next.costD(it) }
            nextLower = lower.mapChanged(onCopy) { next.lowerD(it) }
            nextUpper = upper.mapChanged(onCopy) { next.upperD(it) }
        } else {
            if ((!numericalMode && equilibrated && projectionLostNonzero(next)) ||
                !next.objConstantD.isFinite()
            ) return null
            for (i in rhs.indices) {
                val value = checkedScale(next.rhsD(i), rowExponents[i])
                if (value.isNaN()) return null
                nextRhs = refreshedRhsValue(rhs, nextRhs, i, value) { copied += it }
            }
            nextCost = cost.mapChangedOrNull(onCopy) {
                checkedScale(next.costD(it), columnExponents[it] + costExponent)
            } ?: return null
            nextLower = lower.mapChangedOrNull(onCopy) { scaledLower(next, it, columnExponents) } ?: return null
            nextUpper = upper.mapChangedOrNull(onCopy) { scaledUpper(next, it, columnExponents) } ?: return null
        }
        return refreshedView(
            next,
            NumericalVectors(nextRhs, nextCost, nextLower, nextUpper),
            vectorWork(next) + (if (applied) next.m.toLong() + next.numVars else 0L) + copied,
        )
    }

    private fun refreshedView(next: LpModel, vectors: NumericalVectors, work: Long): LpScalingView = LpScalingView(
        next, rowExponents, columnExponents, matrix, vectors,
        metrics.copy(
            sourcePrimalResidual = 0.0,
            sourceBoundViolation = 0.0,
            sourceBasicDualResidual = 0.0,
            work = work,
        ),
        numericalMode = numericalMode,
        costExponent = costExponent,
        version = version,
    )

    private fun refreshTracked(next: LpModel, changes: LpProjectedScalarChanges): LpScalingView? {
        if (applied && !next.objConstantD.isFinite()) return null
        val boundColumns = changes.bounds
        val costColumns = changes.costs
        val vectors = if (applied) {
            refreshScaledTracked(next, boundColumns, costColumns)
        } else {
            refreshUnscaledTracked(next, boundColumns, costColumns)
        } ?: return null
        val work = 2L * boundColumns.size + costColumns.size +
            (if (applied) boundColumns.size.toLong() + costColumns.size else 0L) +
            vectors.copied
        return refreshedView(next, vectors.vectors, work)
    }

    private fun refreshUnscaledTracked(
        next: LpModel,
        boundColumns: IntArray,
        costColumns: IntArray,
    ): TrackedRefreshResult {
        var nextLower = lower
        var nextUpper = upper
        var nextCost = cost
        var copied = 0L
        val onCopy: (Int, Int) -> Unit = { leafValues, _ -> copied += leafValues }
        val shared = next.doubleView
        if (boundColumns.isNotEmpty()) {
            val sharedLower = shared?.sharedLower
            val sharedUpper = shared?.sharedUpper
            if (sharedLower != null && sharedUpper != null) {
                nextLower = sharedLower
                nextUpper = sharedUpper
            } else {
                nextLower = lower.withColumns(boundColumns, onCopy) { next.lowerD(it) }
                nextUpper = upper.withColumns(boundColumns, onCopy) { next.upperD(it) }
            }
        }
        if (costColumns.isNotEmpty()) {
            val sharedCost = shared?.sharedCost
            nextCost = if (sharedCost != null && cost === source.doubleView?.sharedCost) sharedCost
            else cost.withColumns(costColumns, onCopy) { next.costD(it) }
        }
        return TrackedRefreshResult(NumericalVectors(rhs, nextCost, nextLower, nextUpper), copied)
    }

    private fun refreshScaledTracked(
        next: LpModel,
        boundColumns: IntArray,
        costColumns: IntArray,
    ): TrackedRefreshResult? {
        var copied = 0L
        val onCopy: (Int, Int) -> Unit = { leafValues, _ -> copied += leafValues }
        if (!numericalMode && equilibrated && boundColumns.any { exactBoundLostNonzero(next, it) }) return null
        val nextLower = lower.withColumns(boundColumns, onCopy) { column ->
            scaledLower(next, column, columnExponents).also { if (it.isNaN()) return null }
        }
        val nextUpper = upper.withColumns(boundColumns, onCopy) { column ->
            scaledUpper(next, column, columnExponents).also { if (it.isNaN()) return null }
        }
        val nextCost = cost.withColumns(costColumns, onCopy) { column ->
            checkedScale(next.costD(column), columnExponents[column] + costExponent).also {
                if (it.isNaN()) return null
            }
        }
        return TrackedRefreshResult(NumericalVectors(rhs, nextCost, nextLower, nextUpper), copied)
    }

    @InternalKlauseApi
    companion object {
        fun create(model: LpModel, options: LpScalingOptions = LpScalingOptions()): LpScalingView {
            val numericalMode = options.numericalMode
            val conditioning = lpConditioning(model)
            fun declined(decline: LpScalingDecline, eligible: Boolean = true, work: Long = 0L): LpScalingView =
                identity(model, conditioning, decline, eligible, numericalMode, work)
            if (!options.enabled) return declined(LpScalingDecline.DISABLED, eligible = false)
            val costOnly = conditioning.withinHighsNoScalingWindow
            val preCostExp = if (costOnly) objectiveCostExponent(model, null) else 0
            if (costOnly && preCostExp == 0) return declined(LpScalingDecline.ALREADY_CONDITIONED, eligible = false)
            val sourceValues = sourceMatrix(model)
            val entries = sourceValues?.values?.size?.toLong() ?: conditioning.entries.toLong()
            var work = matrixCopyWork(model, entries) + if (costOnly) costScanWork(model) else 0L
            if (sourceValues == null) return declined(LpScalingDecline.NONFINITE_SOURCE, work = work)
            work += model.m.toLong() + model.numVars
            if (!numericalMode && projectionLostNonzero(model)) {
                return declined(LpScalingDecline.PROJECTION_LOSS, work = work)
            }
            val rowExponents = IntArray(model.m)
            val columnExponents = IntArray(model.numVars)
            if (costOnly) {
                work += vectorWork(model)
                val vectors = scaledVectors(model, rowExponents, columnExponents, preCostExp)
                    ?: return declined(LpScalingDecline.UNSAFE_TRANSFORM, work = work)
                return buildCostOnlyView(
                    model, conditioning, sourceValues, rowExponents, columnExponents, vectors,
                    preCostExp, numericalMode, work,
                )
            }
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
            val scaledConditioning = LpConditioningScan(model.m)
            for (j in 0 until model.n) {
                for (k in sourceValues.colPtr[j] until sourceValues.colPtr[j + 1]) {
                    val exponent = rowExponents[sourceValues.rowIdx[k]] + columnExponents[j]
                    val value = checkedScale(sourceValues.values[k], exponent)
                    if (value.isNaN()) return declined(LpScalingDecline.UNSAFE_TRANSFORM, work = work)
                    scaledValues[k] = value
                    scaledConditioning.add(sourceValues.rowIdx[k], value)
                }
                scaledConditioning.endColumn()
            }
            val costExp = objectiveCostExponent(model, columnExponents)
            work += costScanWork(model) + vectorWork(model)
            val vectors = scaledVectors(model, rowExponents, columnExponents, costExp)
                ?: return declined(LpScalingDecline.UNSAFE_TRANSFORM, work = work)
            val after = scaledConditioning.result()
            return LpScalingView(
                model,
                rowExponents,
                columnExponents,
                NumericalMatrix(sourceValues.colPtr, sourceValues.rowIdx, scaledValues),
                vectors,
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
                costExponent = costExp,
            )
        }

        // The most `LpScalingMetrics.work` `create` can charge: every allowed equilibration pass, then an identity
        // copy.
        fun constructionWorkBound(model: LpModel): Long {
            val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n].toLong()
            val conditioning = entries + model.m
            val equilibration = MAX_EQUILIBRATION_PASSES * (2L * entries + model.m + model.n) + entries
            return 2L * conditioning + 2L * matrixCopyWork(model, entries) + model.m + model.numVars +
                equilibration + costScanWork(model) + 2L * vectorWork(model)
        }

        // The view that replaces an equilibrated one after a failure: the source model, with each row of extreme
        // magnitude brought to a largest entry near one. The engine's tolerances are absolute, so such a row would be
        // read against the wrong scale, and an LP with a feasible point could be declared infeasible. A row whose
        // values do not map keeps its source scale.
        fun afterFallback(
            model: LpModel,
            previous: LpScalingMetrics,
            numericalMode: Boolean = false,
        ): LpScalingView {
            val conditioning = lpConditioning(model)
            val matrix = sourceMatrixUnchecked(model)
            val columnExponents = IntArray(model.numVars)
            val rowExponents = normalizingRowExponents(model, matrix)
            for (i in 0 until model.m) columnExponents[model.n + i] = -rowExponents[i]
            val vectors = if (rowExponents.all { it == 0 }) null else {
                scaledVectors(model, rowExponents, columnExponents)
            }
            if (vectors == null) return identity(
                model, conditioning, LpScalingDecline.UPDATE_UNSAFE, previous.eligible, numericalMode,
                fallbacks = previous.fallbacks + 1,
            )
            val scan = LpConditioningScan(model.m)
            val values = DoubleArray(matrix.values.size)
            for (j in 0 until model.n) {
                for (k in matrix.colPtr[j] until matrix.colPtr[j + 1]) {
                    values[k] = scalePowerOfTwo(matrix.values[k], rowExponents[matrix.rowIdx[k]])
                    scan.add(matrix.rowIdx[k], values[k])
                }
                scan.endColumn()
            }
            val after = scan.result()
            return LpScalingView(
                model, rowExponents, columnExponents, NumericalMatrix(matrix.colPtr, matrix.rowIdx, values), vectors,
                LpScalingMetrics(
                    eligible = previous.eligible,
                    applied = true,
                    fallbacks = previous.fallbacks + 1,
                    decline = LpScalingDecline.UPDATE_UNSAFE,
                    transformedValues = values.size + 2 * model.m,
                    beforeMatrixRatio = conditioning.matrixRatio,
                    beforeRowRatio = conditioning.rowRatio,
                    beforeColumnRatio = conditioning.columnRatio,
                    afterMatrixRatio = after.matrixRatio,
                    afterRowRatio = after.rowRatio,
                    afterColumnRatio = after.columnRatio,
                    work = conditioningWork(model, conditioning) + matrixCopyWork(model, values.size.toLong()) +
                        3L * values.size + 2L * model.m + vectorWork(model),
                ),
                numericalMode = numericalMode,
            )
        }

        private fun buildCostOnlyView(
            model: LpModel,
            conditioning: LpConditioning,
            matrix: NumericalMatrix,
            rowExponents: IntArray,
            columnExponents: IntArray,
            vectors: NumericalVectors,
            costExponent: Int,
            numericalMode: Boolean,
            work: Long,
        ): LpScalingView = LpScalingView(
            model,
            rowExponents,
            columnExponents,
            matrix,
            vectors,
            LpScalingMetrics(
                eligible = true,
                applied = true,
                transformedValues = model.numVars,
                beforeMatrixRatio = conditioning.matrixRatio,
                beforeRowRatio = conditioning.rowRatio,
                beforeColumnRatio = conditioning.columnRatio,
                afterMatrixRatio = conditioning.matrixRatio,
                afterRowRatio = conditioning.rowRatio,
                afterColumnRatio = conditioning.columnRatio,
                work = conditioningWork(model, conditioning) + work,
            ),
            numericalMode = numericalMode,
            costExponent = costExponent,
        )

        private fun identity(
            model: LpModel,
            conditioning: LpConditioning,
            decline: LpScalingDecline,
            eligible: Boolean,
            numericalMode: Boolean,
            priorWork: Long = 0L,
            fallbacks: Int = 0,
        ): LpScalingView {
            val matrix = sourceMatrixUnchecked(model)
            val work = conditioningWork(model, conditioning) + priorWork +
                matrixCopyWork(model, matrix.values.size.toLong()) + vectorWork(model)
            return LpScalingView(
                model,
                IntArray(model.m),
                IntArray(model.numVars),
                matrix,
                sourceVectors(model),
                LpScalingMetrics(
                    eligible = eligible,
                    applied = false,
                    fallbacks = fallbacks,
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

// Two passes over the per-column costs: finding the peak scaled magnitude and checking invertibility.
private fun costScanWork(model: LpModel): Long = 2L * model.numVars

private fun objectiveCostExponent(model: LpModel, columnExponents: IntArray?): Int {
    var minScaledCost = Double.POSITIVE_INFINITY
    var maxScaledCost = 0.0
    for (j in 0 until model.numVars) {
        val raw = model.costD(j)
        if (raw == 0.0) continue
        val colExp = columnExponents?.get(j) ?: 0
        val scaled = checkedScale(raw, colExp)
        if (scaled.isNaN()) return 0
        val mag = abs(scaled)
        if (mag < minScaledCost) minScaledCost = mag
        if (mag > maxScaledCost) maxScaledCost = mag
    }
    if (maxScaledCost == 0.0) return 0
    val exponent = when {
        maxScaledCost > LP_COST_SCALING_MAX_MAGNITUDE -> {
            val down = -roundedBinaryLog(minScaledCost)
            if (down >= 0) return 0
            val newMin = checkedScale(minScaledCost, down)
            val newMax = checkedScale(maxScaledCost, down)
            if (newMin.isNaN() || newMax.isNaN() ||
                newMin < LP_COST_SCALING_DOWN_MIN_MAGNITUDE || newMax > LP_COST_SCALING_MAX_MAGNITUDE
            ) return 0
            down
        }
        maxScaledCost < LP_COST_SCALING_MIN_MAGNITUDE -> -roundedBinaryLog(maxScaledCost)
        else -> return 0
    }
    if (exponent == 0) return 0
    for (j in 0 until model.numVars) {
        val raw = model.costD(j)
        if (raw == 0.0) continue
        val colExp = columnExponents?.get(j) ?: 0
        if (checkedScale(raw, colExp + exponent).isNaN()) return 0
    }
    return exponent
}

// Per row, the exponent that rounds its largest entry to one, or zero where that entry has an ordinary magnitude or
// some value of the row does not map.
private fun normalizingRowExponents(model: LpModel, matrix: NumericalMatrix): IntArray {
    val largest = DoubleArray(model.m)
    for (k in matrix.values.indices) {
        val row = matrix.rowIdx[k]
        largest[row] = maxOf(largest[row], abs(matrix.values[k]))
    }
    val exponents = IntArray(model.m) { i ->
        val magnitude = largest[i]
        val ordinary = magnitude in FALLBACK_ROW_MIN_MAGNITUDE..FALLBACK_ROW_MAX_MAGNITUDE
        val exponent = if (ordinary || magnitude == 0.0 || !magnitude.isFinite()) 0 else -roundedBinaryLog(magnitude)
        val slack = model.slackCol(i)
        val maps = !checkedScale(model.rhsD(i), exponent).isNaN() &&
            !checkedScale(model.costD(slack), -exponent).isNaN() &&
            (!model.hasFiniteLower(slack) || !checkedScale(model.lowerD(slack), exponent).isNaN()) &&
            (!model.hasFiniteUpper(slack) || !checkedScale(model.upperD(slack), exponent).isNaN())
        if (maps) exponent else 0
    }
    // Read against the largest entry's exponent, so a row that drops out keeps its entries and side unscaled together.
    val unmapped = BooleanArray(model.m)
    for (k in matrix.values.indices) {
        val row = matrix.rowIdx[k]
        if (checkedScale(matrix.values[k], exponents[row]).isNaN()) unmapped[row] = true
    }
    for (i in exponents.indices) if (unmapped[i]) exponents[i] = 0
    return exponents
}

private class NumericalMatrix(val colPtr: IntArray, val rowIdx: IntArray, val values: DoubleArray)

private class NumericalVectors(
    val rhs: DoubleArray,
    val cost: LpDoubleVector,
    val lower: LpDoubleVector,
    val upper: LpDoubleVector,
)

private class TrackedRefreshResult(val vectors: NumericalVectors, val copied: Long)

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

private inline fun refreshedRhsValue(
    previous: DoubleArray,
    current: DoubleArray,
    index: Int,
    value: Double,
    onCopy: (Int) -> Unit = {},
): DoubleArray {
    if (current[index].toRawBits() == value.toRawBits()) return current
    val next = if (current === previous) {
        // A dense refresh writes the remaining suffix, so only its already-visited prefix needs copying.
        val allocated = DoubleArray(previous.size)
        previous.copyInto(allocated, endIndex = index)
        onCopy(index)
        allocated
    } else {
        current
    }
    next[index] = value
    return next
}

// This vector with the ascending `columns` reading `valueAt`. A lone column goes without a scratch array.
private inline fun LpDoubleVector.withColumns(
    columns: IntArray,
    noinline onCopy: (Int, Int) -> Unit,
    valueAt: (Int) -> Double,
): LpDoubleVector = when (columns.size) {
    0 -> this
    1 -> with(columns[0], valueAt(columns[0]), onCopy)
    else -> withSorted(columns, DoubleArray(columns.size) { valueAt(columns[it]) }, onCopy)
}

private fun exactBoundLostNonzero(next: LpModel, column: Int): Boolean {
    val bounds = requireNotNull(next.exactState).model.column(column).bounds
    return (next.lowerD(column) == 0.0 && bounds.lower?.number?.value?.isZero == false) ||
        (next.upperD(column) == 0.0 && bounds.upper?.number?.value?.isZero == false)
}

private fun sourceVectors(model: LpModel): NumericalVectors {
    val dv = model.doubleView
    return NumericalVectors(
        DoubleArray(model.m) { model.rhsD(it) },
        dv?.sharedCost ?: LpDoubleVector.build(model.numVars) { model.costD(it) },
        dv?.sharedLower ?: LpDoubleVector.build(model.numVars) { model.lowerD(it) },
        dv?.sharedUpper ?: LpDoubleVector.build(model.numVars) { model.upperD(it) },
    )
}

private fun scaledVectors(
    model: LpModel,
    rowExponents: IntArray,
    columnExponents: IntArray,
    costExponent: Int = 0,
): NumericalVectors? {
    if (!model.objConstantD.isFinite()) return null
    val rhs = DoubleArray(model.m)
    for (i in rhs.indices) {
        rhs[i] = checkedScale(model.rhsD(i), rowExponents[i])
        if (rhs[i].isNaN()) return null
    }
    val cost = LpDoubleVector.buildOrNull(model.numVars) {
        checkedScale(model.costD(it), columnExponents[it] + costExponent)
    } ?: return null
    val lower = LpDoubleVector.buildOrNull(model.numVars) { scaledLower(model, it, columnExponents) } ?: return null
    val upper = LpDoubleVector.buildOrNull(model.numVars) { scaledUpper(model, it, columnExponents) } ?: return null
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

// A bound scales inversely to its column; an infinite one is stored as 0.
private fun scaledLower(model: LpModel, column: Int, columnExponents: IntArray): Double =
    if (model.hasFiniteLower(column)) checkedScale(model.lowerD(column), -columnExponents[column]) else 0.0

private fun scaledUpper(model: LpModel, column: Int, columnExponents: IntArray): Double =
    if (model.hasFiniteUpper(column)) checkedScale(model.upperD(column), -columnExponents[column]) else 0.0

private fun requireMapped(value: Double, exponent: Int): Double {
    val mapped = checkedScale(value, exponent)
    if (mapped.isNaN()) throw LpScalingArithmeticException()
    return mapped
}

// A valid transform is finite and normal; NaN carries a decline without boxing every mapped entry,
// avoiding silent flushing of outward-rounded spatial bounds or subnormal vector entries to zero.
private fun checkedScale(value: Double, exponent: Int): Double {
    if (!value.isFinite()) return Double.NaN
    if (value == 0.0 || exponent == 0) return value
    val scaled = scalePowerOfTwo(value, exponent)
    if (!scaled.isFinite() || scaled == 0.0 || scaled.isSubnormal()) return Double.NaN
    return if (scalePowerOfTwo(scaled, -exponent).toRawBits() == value.toRawBits()) scaled else Double.NaN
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
