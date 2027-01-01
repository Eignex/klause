package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.exactBounds
import com.eignex.klause.lp.engine.exactShift
import com.eignex.klause.util.outwardAddLower
import com.eignex.klause.util.outwardAddUpper
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextUp

// Reduced-cost fixing on one node LP in numerical mode: a column resting on one side can leave it only as far
// as its reduced cost fits in the gap between the certified bound and the cutoff. The adapters keep what they
// know of the opposite side, and how a tighter one reaches their node state.
@InternalKlauseApi
class ReducedCostFixing private constructor(
    val model: LpModel,
    private val certificate: FloatDeductionCertificate,
    private val gap: Double,
    feasibilityTolerance: Double,
) {
    private val tolerance = reducedCostFixingTolerance(feasibilityTolerance)
    private val safety = reducedCostFixingSafety(feasibilityTolerance)

    val infeasible: Boolean get() = gap < -tolerance

    // A positive reduced cost holds the column at its lower side and so bounds it from above.
    fun boundsAbove(col: Int): Boolean = certificate.reducedCost(col) > 0.0

    // How far `col` may leave its side, or NaN when it is fixed or its reduced cost limits nothing.
    fun moveLimit(col: Int): Double {
        if (model.fixed(col)) return Double.NaN
        val magnitude = abs(certificate.reducedCost(col))
        if (!magnitude.isFinite() || magnitude <= tolerance) return Double.NaN
        val limit = maxOf(0.0, gap) / magnitude
        return if (limit.isFinite()) limit else Double.NaN
    }

    fun integerMove(limit: Double): Double = floor(limit.nextUp() + safety)

    fun realMove(limit: Double, side: Double): Double = (limit.nextUp() + safety * maxOf(1.0, abs(side))).nextUp()

    // Hands `action` the bound opposite the side an integer or Boolean `col` rests on. Skips a column whose
    // move reaches `moveCap` or whose side is open or outside `Long`.
    inline fun onIntegerBound(
        col: Int,
        moveCap: Double = Double.POSITIVE_INFINITY,
        action: (upper: Boolean, bound: Long) -> Unit,
    ) {
        val limit = moveLimit(col)
        if (limit.isNaN() || limit >= moveCap) return
        val upper = boundsAbove(col)
        val bounds = model.exactBounds(col)
        val side = (if (upper) bounds.lower else bounds.upper) ?: return
        val endpoint = ExactLpNumber.of(model.exactShift(col) + side.number.value).exactLong() ?: return
        val move = integerMove(limit).toLong()
        action(upper, saturatedAdd(endpoint, if (upper) move else -move))
    }

    // Tightens a continuous or integer box `[lower, upper]` opposite the side `col` rests on.
    // Calls `onEmpty` if the reduced-cost bound crosses the box, or `onBound` if it strictly tightens it.
    inline fun onBoxBound(
        col: Int,
        lower: Double,
        upper: Double,
        real: Boolean,
        onEmpty: () -> Unit,
        onBound: (upper: Boolean, next: Double) -> Unit,
    ) {
        val limit = moveLimit(col)
        if (limit.isNaN()) return
        val boundsAbove = boundsAbove(col)
        val side = if (boundsAbove) lower else upper
        if (!side.isFinite()) return
        val move = if (real) realMove(limit, side) else integerMove(limit)
        val moved = if (boundsAbove) outwardAddUpper(side, move) else outwardAddLower(side, -move)
        val next = if (real) moved else if (boundsAbove) floor(moved) else ceil(moved)
        if (!next.isFinite()) return
        val empty = if (boundsAbove) next < side else next > side
        if (empty) {
            onEmpty()
            return
        }
        val redundant = if (boundsAbove) next >= upper else next <= lower
        if (!redundant) onBound(boundsAbove, next)
    }

    @InternalKlauseApi
    companion object {
        // Null when the cutoff or the bound leaves no finite gap.
        fun of(
            model: LpModel,
            certificate: FloatDeductionCertificate,
            cutoff: Double,
            feasibilityTolerance: Double,
            objectiveConstant: Double = 0.0,
            lowerBound: Double = certificate.lowerBound,
        ): ReducedCostFixing? {
            val margin = reducedCostGapRoundingMargin(cutoff, objectiveConstant, lowerBound)
            val gap = cutoff - objectiveConstant - lowerBound + margin
            return if (gap.isFinite()) ReducedCostFixing(model, certificate, gap, feasibilityTolerance) else null
        }
    }
}
