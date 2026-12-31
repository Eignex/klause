package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.relaxedDualBound
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

// Float optimization-based bound tightening (OBBT) column probes over `BnbNodeLpDriver`,
// restoring the driver's original objective in `finally`.
internal object BnbObbtProber {
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    fun runFloatBatch(
        driver: BnbNodeLpDriver,
        columns: IntArray,
        boxes: Array<RealBox>,
        feasibilityTolerance: Double,
        iterationLimit: Int,
        restartLimit: Int,
        rowSlack: DoubleArray?,
        maxLpBound: Double,
        minImprovement: Double,
        shouldRefresh: (old: RealBox, next: RealBox, minShrink: Double) -> Boolean,
        fitsLp: (BigFraction) -> Boolean,
        includeBounded: Boolean,
        stop: ExecutionControl,
        maxTotalPivots: Int = 0,
        maxStallColumns: Int = 0,
    ): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>(columns.size * 2)
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val numVars = solver.state.model.numVars
        val zero = ExactLpNumber.of(0L)
        val allowance = LpFloatAllowance(
            work = 0L,
            iterations = iterationLimit,
            restarts = restartLimit,
        )
        var totalPivots = 0

        fun probeDirection(col: Int, maximize: Boolean): Pair<Boolean, Double?> {
            if (maxTotalPivots > 0 && totalPivots >= maxTotalPivots) return false to null
            val sign = if (maximize) ExactLpNumber.of(-1L) else ExactLpNumber.of(1L)
            val costs = List(numVars) { if (it == col) sign else zero }
            val probeObj = ExactLpObjective(costs = costs, sense = Sense.MINIMIZE)
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            val attempt = solver.solveFloat(warm = null, token = stop, allowance = allowance)
            totalPivots += solver.lastMetrics.pivots
            val term = solver.lastFloatTermination
            if (term == LpFloatTermination.INFEASIBLE_CANDIDATE) {
                return driver.floatRayRefutes(stop, rowSlack) to null
            }
            if (term == LpFloatTermination.OPTIMAL_CANDIDATE) {
                val res = attempt?.second
                val wm = solver.state.ownerWorkingModel()
                if (res != null && wm != null) {
                    val cert = FloatDeductionCertificate.of(
                        wm,
                        res.duals,
                        null,
                        feasibilityTolerance = feasibilityTolerance,
                        cancellation = stop,
                        retainCitations = rowSlack != null,
                    )
                    if (cert != null) {
                        val bound = relaxedDualBound(wm, cert, rowSlack)
                        if (bound != null && bound.isFinite()) {
                            val widened = if (maximize) {
                                val v = -bound
                                if (abs(v) < SPATIAL_OBBT_ZERO_WIDENING) SPATIAL_OBBT_ZERO_WIDENING else v.nextUp()
                            } else {
                                if (abs(bound) < SPATIAL_OBBT_ZERO_WIDENING) {
                                    -SPATIAL_OBBT_ZERO_WIDENING
                                } else {
                                    bound.nextDown()
                                }
                            }
                            return false to widened
                        }
                    }
                }
            }
            return false to null
        }

        // False when the probe refutes the box.
        fun probeSide(col: Int, upper: Boolean): Boolean {
            val box = boxes[col]
            val (inf, bound) = probeDirection(col, maximize = upper)
            if (inf) return false
            if (bound == null || !bound.isFinite() || abs(bound) > maxLpBound) return true
            if (if (upper) bound >= box.upper else bound <= box.lower) return true
            if (if (upper) bound < box.lower else bound > box.upper) return false
            val open = !(if (upper) box.upper else box.lower).isFinite()
            val next = if (upper) RealBox(box.lower, bound) else RealBox(bound, box.upper)
            if (open || shouldRefresh(box, next, minImprovement)) {
                BigFraction.ofDouble(bound)?.takeIf(fitsLp)
                    ?.let { changes.add(BnbBoundChange(col, upper, it)) }
            }
            return true
        }

        try {
            var stalledColumns = 0
            for (col in columns) {
                if (stop()) break
                if (maxTotalPivots > 0 && totalPivots >= maxTotalPivots) break
                if (maxStallColumns > 0 && stalledColumns >= maxStallColumns) break
                val box = boxes[col]
                val probeLo = !box.lower.isFinite() || (includeBounded && !box.isPoint)
                val probeHi = !box.upper.isFinite() || (includeBounded && !box.isPoint)
                val beforeCount = changes.size
                if (probeLo && !probeSide(col, upper = false)) return null
                if (probeHi && !stop() && (maxTotalPivots <= 0 || totalPivots < maxTotalPivots) &&
                    !probeSide(col, upper = true)
                ) {
                    return null
                }
                if (changes.size > beforeCount) stalledColumns = 0 else stalledColumns++
            }
        } finally {
            val restored = solver.replaceObjective(originalObj, ExecutionControl.Never)
            if (restored) driver.clearLastSolved() else driver.resetSyncTracking()
        }
        return changes
    }
}
