package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.holds
import com.eignex.klause.lp.engine.ExactLpWitness
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

internal class LiraPointChecks(
    private val core: IncrementalLiraCore,
    private val slackTermsByRowIndex: List<ExactOrderedTerms>,
) {
    private var checkedPoint: List<BigFraction>? = null
    private val pointChecks = PointChecks()
    private var checkedFloatPoint: DoubleArray? = null
    private val floatPointChecks = PointChecks()
    private var pendingPointProof: PendingPointProof? = null
    private var definitionPoint = HashMap<Int, BigFraction>()
    private var sourcePoint = HashMap<ExactOrderedTerms, BigFraction>()

    // Empty scope pushes keep the exact same model, and pops below a checked state move to an ancestor whose active
    // bounds are a subset of the certified state. Updating the cached state token preserves O(changed)
    // incremental rechecks across scope pushes and backtracks.
    fun changeLevel(updated: LpExactState) {
        pointChecks.changeLevel(updated)
        floatPointChecks.changeLevel(updated)
        val prevProof = pendingPointProof
        if (prevProof != null && (updated.model === prevProof.state.model || updated.depth < prevProof.state.depth)) {
            pendingPointProof = PendingPointProof(prevProof.point, updated)
        }
    }

    fun retract(decisionLevel: Int) {
        pointChecks.retract(decisionLevel)
        floatPointChecks.retract(decisionLevel)
    }

    fun release() {
        checkedPoint = null
        pointChecks.accept(null)
        checkedFloatPoint = null
        floatPointChecks.accept(null)
        pendingPointProof = null
        definitionPoint = HashMap()
        sourcePoint = HashMap()
    }

    fun retainCertifiedPoint(witness: ExactLpWitness): List<BigFraction> {
        val point = witness.primal.take(core.structuralCount)
        val state = core.lp.state
        pendingPointProof = if (state != null && witness.primal.size == core.structuralCount &&
            witness.certifiesBounds(state, Int.MAX_VALUE)
        ) PendingPointProof(point, state) else null
        return point
    }

    fun acceptsPoint(
        point: List<BigFraction>,
        stop: ExecutionControl,
        immutable: Boolean = false,
    ): Boolean {
        if (core.hasPendingColumns && !core.flushPendingColumns(stop)) return false
        val state = core.lp.state ?: return false
        if (point.size != core.structuralCount || !core.hasPositiveMargin(point) || state.conflict != null ||
            stop()) return false
        val samePoint = if (immutable) point === checkedPoint else point == checkedPoint
        if (samePoint && pointChecks.stillRejectedIn(state)) return false
        val arithmetic = MixedPointArithmetic(stop)
        stop.charge(point.size.toLong())
        if (!samePoint) {
            if (!point.all(arithmetic::admitted)) return false
            checkedPoint = if (immutable) point else point.toList()
            pointChecks.accept(null)
            definitionPoint.clear()
            sourcePoint.clear()
        }
        val proof = pendingPointProof?.takeIf { it.point === point }
        val previousState = proof?.state ?: pointChecks.state
        fun accept(): Boolean {
            if (stop()) return false
            pointChecks.accept(state)
            if (proof != null) pendingPointProof = null
            return true
        }
        if (state.model === previousState?.model) return accept()
        val previous = previousState?.model
        val baseStructural = state.model.n
        fun holds(column: Int, value: BigFraction): Boolean {
            stop.charge(2L)
            if (stop.pollStop()) return false
            val metadata = state.model.column(column)
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val bounds = metadata.bounds
            if (bounds.lower?.let { !arithmetic.admitted(it.number.value) } == true ||
                bounds.upper?.let { !arithmetic.admitted(it.number.value) } == true
            ) return false
            return bounds.lower?.let { side ->
                value > side.number.value || (value == side.number.value && !side.strict)
            } != false && bounds.upper?.let { side ->
                value < side.number.value || (value == side.number.value && !side.strict)
            } != false
        }

        var failedColumn = -1

        // Every auxiliary column is defined by its source affine term; retraction changes only its bounds.
        fun acceptsColumn(column: Int): Boolean {
            val ok = if (column < baseStructural) {
                holds(column, point[column])
            } else {
                stop.charge(2L)
                if (stop.pollStop()) return false
                val metadata = state.model.column(column)
                if (metadata.bounds.lower == null && metadata.bounds.upper == null) return true
                if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
                val rowIndex = column - baseStructural
                val term = slackTermsByRowIndex.getOrNull(rowIndex) ?: return false
                val value = definitionPoint[rowIndex]
                    ?: term.valueAt(point, arithmetic)?.also { definitionPoint[rowIndex] = it } ?: return false
                holds(column, value)
            }
            if (!ok) failedColumn = column
            return ok
        }
        if (holdsAtColumns(state, previousState, pointChecks.failedColumn, ::acceptsColumn)) return accept()
        if (!stop()) pointChecks.reject(state, failedColumn)
        return false
    }

    // An accepted predecessor for the same point covers unchanged sides, including reusable affine definitions.
    // Only an incompatible layout transition needs a full column scan, [failedHint] first because it rejected this
    // point last.
    private fun holdsAtColumns(
        state: LpExactState,
        previous: LpExactState?,
        failedHint: Int,
        accepts: (Int) -> Boolean,
    ): Boolean {
        previous?.let { state.checkChangedBounds(it, accepts) }?.let { return it }
        val firstSlack = state.model.n
        if (failedHint in 0 until firstSlack + slackTermsByRowIndex.size && !accepts(failedHint)) return false
        return (0 until core.structuralCount).all(accepts) &&
            slackTermsByRowIndex.indices.all { accepts(firstSlack + it) }
    }

    // Partial-node fast path: checks whether a retained float LP primal still satisfies all active LP bounds.
    fun acceptsFloatPoint(point: DoubleArray, stop: ExecutionControl): Boolean {
        if (core.hasPendingColumns && !core.flushPendingColumns(stop)) return false
        val state = core.lp.state ?: return false
        if (point.size != core.structuralCount || state.conflict != null || stop()) return false
        if (core.usesStrictMargin && core.activeStrictCount > 0) {
            val margin = point[core.marginColumnIndex]
            if (!margin.isFinite() || margin <= FLOAT_HINT_MIN_STRICT_MARGIN) return false
        }
        if (point === checkedFloatPoint && floatPointChecks.stillRejectedIn(state)) return false
        stop.charge(point.size.toLong())
        if (point !== checkedFloatPoint) {
            for (v in point) if (!v.isFinite()) return false
            checkedFloatPoint = point
            floatPointChecks.accept(null)
        }
        val previousState = floatPointChecks.state
        if (state.model === previousState?.model) {
            if (stop()) return false
            floatPointChecks.accept(state)
            return true
        }
        val previous = previousState?.model
        val baseStructural = state.model.n
        fun holds(column: Int, value: Double, absSum: Double): Boolean {
            stop.charge(1L)
            if (stop.pollStop() || !value.isFinite()) return false
            val metadata = state.model.column(column)
            if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
            val bounds = metadata.bounds
            bounds.lower?.let { side ->
                val lo = side.number.value.toDouble()
                if (!lo.isFinite()) return false
                val scale = 1.0 + absSum + abs(lo)
                val ok = if (side.strict) {
                    value > lo + FLOAT_HINT_MIN_STRICT_MARGIN * scale
                } else {
                    value >= lo - FLOAT_HINT_INTEGER_TOLERANCE * scale
                }
                if (!ok) return false
            }
            bounds.upper?.let { side ->
                val hi = side.number.value.toDouble()
                if (!hi.isFinite()) return false
                val scale = 1.0 + absSum + abs(hi)
                val ok = if (side.strict) {
                    value < hi - FLOAT_HINT_MIN_STRICT_MARGIN * scale
                } else {
                    value <= hi + FLOAT_HINT_INTEGER_TOLERANCE * scale
                }
                if (!ok) return false
            }
            return true
        }
        var failedColumn = -1
        fun acceptsColumn(column: Int): Boolean {
            val ok = if (column < baseStructural) {
                holds(column, point[column], abs(point[column]))
            } else {
                stop.charge(1L)
                if (stop.pollStop()) return false
                val metadata = state.model.column(column)
                if (metadata.bounds.lower == null && metadata.bounds.upper == null) return true
                if (previous != null && column < previous.numVars && metadata === previous.column(column)) return true
                val rowIndex = column - baseStructural
                val term = slackTermsByRowIndex.getOrNull(rowIndex) ?: return false
                var sum = 0.0
                var absSum = 0.0
                for (i in 0 until term.size) {
                    val prod = term.coefficientAt(i).toDouble() * point[term.columnAt(i)]
                    if (!prod.isFinite()) return false
                    sum += prod
                    absSum += abs(prod)
                }
                if (!sum.isFinite() || !absSum.isFinite()) return false
                holds(column, sum, absSum)
            }
            if (!ok) failedColumn = column
            return ok
        }
        val satisfied = holdsAtColumns(state, previousState, floatPointChecks.failedColumn, ::acceptsColumn)
        if (stop()) return false
        if (satisfied) floatPointChecks.accept(state) else floatPointChecks.reject(state, failedColumn)
        return satisfied
    }

    fun checkedPointSatisfies(
        comparison: ExactComparison,
        direction: LinearOp?,
        stop: ExecutionControl,
    ): Boolean {
        val point = checkedPoint ?: return false
        val ordered = comparison.ordered
        val arithmetic = MixedPointArithmetic(stop)
        if (!arithmetic.admitted(comparison.bound)) return false
        val value = sourcePoint[ordered] ?: ordered.valueAt(point, arithmetic)?.also { sourcePoint[ordered] = it }
            ?: return false
        val order = value.compareTo(comparison.bound)
        val side = direction.takeIf { comparison.op == LinearOp.NE }
        return if (side == LinearOp.LE || side == LinearOp.GE) side.holds(order, strict = true)
        else comparison.op.holds(order, comparison.strict)
    }

    private class PendingPointProof(val point: List<BigFraction>, val state: LpExactState)

    // The state one candidate point was last accepted in, and the depth and column that last rejected it.
    private class PointChecks {
        var state: LpExactState? = null
            private set
        var failedColumn: Int = -1
            private set
        private var failedDepth: Int = -1

        // Bounds only tighten at equal or deeper scopes, so a rejected point cannot become feasible again until
        // retraction pops below the depth that rejected it.
        fun stillRejectedIn(state: LpExactState): Boolean = failedDepth >= 0 && state.depth >= failedDepth

        fun accept(state: LpExactState?) {
            this.state = state
            failedDepth = -1
            failedColumn = -1
        }

        fun reject(state: LpExactState, column: Int) {
            failedDepth = state.depth
            if (column >= 0) failedColumn = column
        }

        fun changeLevel(updated: LpExactState) {
            val previous = state
            if (previous != null && (updated.model === previous.model || updated.depth < previous.depth)) {
                state = updated
            }
            retract(updated.depth)
        }

        fun retract(decisionLevel: Int) {
            if (failedDepth > decisionLevel) failedDepth = -1
        }
    }
}

private fun ExactOrderedTerms.valueAt(point: List<BigFraction>, arithmetic: MixedPointArithmetic): BigFraction? {
    var negative = BigFraction.ZERO
    for (index in 0 until size) {
        negative = arithmetic.subtractProduct(negative, coefficientAt(index), point[columnAt(index)]) ?: return null
    }
    return negative.negated()
}
