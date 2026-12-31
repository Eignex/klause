package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.floatAccepts
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.ProductionLpCertificationPolicy
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round

internal class RetainedLiraPoints(
    source: PreparedExactLiraSource,
    private val rowIndex: StaticSourceRowIndex,
    private val bools: IntArray,
    private val isTrue: (Int) -> Boolean,
    private val boolTrail: IntArrayList,
    private val lpStop: LinearOperationCancellation,
    private val operationStop: () -> Boolean,
    private val currentNode: () -> SearchNode,
    private val currentSystem: () -> IncrementalLiraCore,
    private val observeCompleteStage: (String, Long) -> Unit,
) {
    private val model = source.model
    private val preparedRows = source.preparedRows
    private val node get() = currentNode()
    private val system get() = currentSystem()
    var exact: List<BigFraction>? = null
        private set
    var floating: DoubleArray? = null
        private set

    // Only one point is retained. A negative prefix means all active source rows need checking.
    private var checkedPrefix = -1

    fun clear() {
        exact = null
        floating = null
        invalidate()
    }

    fun invalidate() {
        checkedPrefix = -1
    }

    fun retract() {
        checkedPrefix = minOf(checkedPrefix, boolTrail.size)
    }

    fun retainExact(point: List<BigFraction>) {
        if (exact !== point) invalidate()
        exact = point
        floating = null
    }

    fun acceptsSourcePoint(solveContext: LpSolveContext): Boolean {
        val point = exact ?: return false
        if (model.numIntVars != 0 || solveContext.certificationPolicy !== ProductionLpCertificationPolicy ||
            !system.points.acceptsPoint(point, lpStop)
        ) return false
        val starts = rowIndex.sourceRowBoolStarts
        // With the checked point unchanged, only rows reading Booleans assigned past the retained trail
        // prefix need a new comparison check. Disequality and disjunction choices can change independently.
        val includeRecurring = node.rowAssertions.isNotEmpty()
        val selected = if (checkedPrefix >= 0 && starts != null) {
            val changed = rowIndex.changedSourceRows(
                checkedPrefix, boolTrail, starts, lpStop.accounting, lpStop, includeRecurring,
            ) ?: return false
            lpStop.accounting?.charge(
                (if (includeRecurring) rowIndex.recurringSourceRows.size.toLong() else 0L) +
                    rowIndex.pendingDisequalityRows.size + 1L,
            )
            if (lpStop.poll()) return false
            changed
        } else {
            null
        }
        var asserted = 0L
        val accepted = activeRowsAccept(selected) { index, prepared ->
            if (rowIndex.sourceAssertionLevels[index] >= 0) {
                asserted++
                return@activeRowsAccept true
            }
            val truth = node.rowTruth(prepared, bools) ?: return@activeRowsAccept true
            val comparison = prepared.form.comparison(truth, isTrue)
            val direction = node.disequalityDirections[prepared.address]
            (comparison.op != LinearOp.NE || direction != null) &&
                system.points.checkedPointSatisfies(comparison, direction, lpStop)
        }
        if (!accepted) return false
        lpStop.accounting?.charge(1L)
        if (operationStop()) return false
        checkedPrefix = boolTrail.size
        observeCompleteStage("LP_SOURCE_POINT_ROWS", (selected?.size ?: preparedRows.size).toLong())
        observeCompleteStage("LP_SOURCE_POINT_ASSERTED_REUSE", asserted)
        return true
    }

    // Whether [accepts] holds for every row that the node activates, among the [selected] indices or, without them,
    // among all rows. A stop counts as a rejection.
    private inline fun activeRowsAccept(
        selected: IntArrayList?,
        accepts: (index: Int, prepared: PreparedSourceRow) -> Boolean,
    ): Boolean {
        for (position in 0 until (selected?.size ?: preparedRows.size)) {
            val index = selected?.get(position) ?: position
            val prepared = preparedRows[index]
            lpStop.accounting?.charge(prepared.booleans.size.toLong() + 1L)
            if (lpStop.poll()) return false
            if (!rowIndex.selects(index, node, bools)) continue
            if (!accepts(index, prepared)) return false
        }
        return true
    }

    fun retainPartialFloatPoint(floatRes: FloatLpResult?, context: SearchContext): DoubleArray? {
        if (floatRes == null || !floatRes.optimal) return null
        val coordinates = model.numRealVars + model.numIntVars
        if (floatRes.primal.size < coordinates) return null
        if (system.usesStrictMargin && system.activeStrictCount > 0) {
            val marginCol = system.marginColumnIndex
            if (marginCol !in floatRes.primal.indices || floatRes.primal[marginCol] <= FLOAT_HINT_MIN_STRICT_MARGIN) {
                return null
            }
        }
        val point = DoubleArray(coordinates) { floatRes.primal[it] }
        if (!point.all { it.isFinite() } ||
            (!system.usesStrictMargin && !validatesPartialFloatPoint(point, context))
        ) return null
        floating = point
        exact = null
        checkedPrefix = if (node.sourceBranches.isEmpty() && node.rowAssertions.isEmpty()) boolTrail.size else -1
        return point
    }

    private fun validatesPartialFloatPoint(point: DoubleArray, context: SearchContext): Boolean =
        floatPointMatchesIntegers(point, context) && floatPointSatisfiesSourceRows(point) && !operationStop()

    private fun floatPointMatchesIntegers(point: DoubleArray, context: SearchContext): Boolean {
        for (v in 0 until model.numIntVars) {
            val value = point[model.numRealVars + v]
            val withinBounds =
                (context.intLowerBound(v)?.let { value >= it.toDouble() - FLOAT_HINT_INTEGER_TOLERANCE } ?: true) &&
                    (context.intUpperBound(v)?.let { value <= it.toDouble() + FLOAT_HINT_INTEGER_TOLERANCE } ?: true)
            if (abs(value - round(value)) > FLOAT_HINT_INTEGER_TOLERANCE || !withinBounds) return false
        }
        return rowIndex.indexGuardedDisjunctions.all { guarded ->
            if (context.intLowerBound(guarded.intVar) != guarded.value ||
                context.intUpperBound(guarded.intVar) != guarded.value
            ) {
                true
            } else {
                preparedRows[guarded.preparedIndex].form.floatAccepts(true, point, isTrue)
            }
        }
    }

    private fun floatPointSatisfiesSourceRows(point: DoubleArray, selected: IntArrayList? = null): Boolean =
        activeRowsAccept(selected) { _, prepared ->
            val truth = node.rowTruth(prepared, bools) ?: return@activeRowsAccept true
            val direction = node.disequalityDirections[prepared.address]
            prepared.form.floatAccepts(truth, point, isTrue, direction)
        }

    // Partial-node fast path only: skips optional simplex queries when the last float primal still
    // satisfies every asserted row within tolerance; complete leaves always certify exactly.
    fun acceptsFloatPoint(context: SearchContext): Boolean {
        val point = floating ?: return false
        if (node.sourceBranches.isNotEmpty() || node.rowAssertions.isNotEmpty()) return false
        if (model.numIntVars > 0 && !floatPointMatchesIntegers(point, context)) return false
        val starts = rowIndex.sourceRowBoolStarts
        val selected = if (checkedPrefix >= 0 && starts != null) {
            rowIndex.changedSourceRows(
                checkedPrefix,
                boolTrail,
                starts,
                lpStop.accounting,
                lpStop,
                includeRecurring = false,
            ) ?: return false
        } else {
            null
        }
        if (!floatPointSatisfiesSourceRows(point, selected)) return false
        lpStop.accounting?.charge(1L)
        if (operationStop()) return false
        checkedPrefix = boolTrail.size
        observeCompleteStage("LP_SOURCE_POINT_ROWS", (selected?.size ?: preparedRows.size).toLong())
        return true
    }
}
