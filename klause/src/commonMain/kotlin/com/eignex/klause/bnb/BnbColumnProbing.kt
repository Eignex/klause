package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Shifts both probe sides by a constant objective offset (e.g. a Boolean or fixed-variable term).
internal fun BnbProbeResult.withObjectiveOffset(offset: Double): BnbProbeResult =
    if (!offset.isFinite() || offset == 0.0) {
        this
    } else {
        BnbProbeResult(
            down = down.copy(objective = down.objective?.plus(offset)),
            up = up.copy(objective = up.objective?.plus(offset)),
        )
    }

// Sizes a per-side strong-branching probe work allowance from the base LP's dimensions and nonzeros.
internal fun computeProbeSideWorkLimit(model: LpModel, lpTuning: LpTuning): Long {
    val extent = model.n.toLong() + model.m.toLong() + model.csc.colPtr[model.n].toLong()
    val factor = lpTuning.bounding.sizeBudgetExtentFactor
    val scaled = extent.coerceAtMost(Long.MAX_VALUE / factor) * factor
    return scaled.coerceIn(lpTuning.bounding.initialNodeWorkOps, lpTuning.bounding.maxNodeWorkOps)
}

internal data class RootProbeOutcome(
    val fixings: Int = 0,
    val infeasible: Boolean = false,
)

// Probes a bounded number of fractional discrete columns at level 0 to discover global fixings or root
// infeasibility. Exact mode relies strictly on CP propagation; numerical mode may also run bounded float LP probes.
@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "ReturnCount")
internal fun probeDiscreteColumnsAtRoot(
    driver: BnbNodeLpDriver,
    session: PropagationSession,
    primal: DoubleArray,
    basis: Basis?,
    colVarId: IntArray,
    colIsBool: BooleanArray,
    colRealId: IntArray,
    numericalMode: Boolean,
    integralityTolerance: Double,
    maxCandidates: Int,
    lpIterCap: Int,
    workLimit: Long,
    stop: ExecutionControl,
): RootProbeOutcome {
    if (maxCandidates <= 0 || stop()) return RootProbeOutcome()
    val limit = minOf(primal.size, colVarId.size)
    val candidates = ArrayList<Pair<Int, Double>>()
    for (col in 0 until limit) {
        val v = colVarId[col]
        if (v < 0 || colRealId[col] >= 0) continue
        val value = primal[col]
        if (!value.isFinite()) continue
        val fl = floor(value)
        val frac = value - fl
        if (frac <= integralityTolerance || frac >= 1.0 - integralityTolerance) continue
        if (fl < Long.MIN_VALUE.toDouble() || fl >= Long.MAX_VALUE.toDouble()) continue
        candidates.add(col to abs(frac - 0.5))
    }
    if (candidates.isEmpty()) return RootProbeOutcome()
    candidates.sortBy { it.second }
    val toProbe = minOf(candidates.size, maxCandidates)
    var fixings = 0
    val effectiveLpIterCap = if (numericalMode) lpIterCap else 0
    for (idx in 0 until toProbe) {
        if (stop() || session.fixpointCancelled) break
        val col = candidates[idx].first
        val v = colVarId[col]
        val isBool = colIsBool[col]
        if (isBool && session.boolValue(v) != null) continue
        val fl = floor(primal[col]).toLong()
        if (!isBool) {
            val dom = session.intDomain(v)
            if (dom.isFixed || fl < dom.min || fl + 1L > dom.max) continue
        }

        var downInf = false
        var upInf = false
        val savedLevel = session.decisionLevel
        val downCp = if (isBool) session.pinBool(v, false) else session.pinIntAtMost(v, fl)
        if (!session.fixpointCancelled && downCp is PropagationResult.Unsat) downInf = true
        session.popToLevel(savedLevel)
        if (session.fixpointCancelled || stop()) break

        val upCp = if (isBool) session.pinBool(v, true) else session.pinIntAtLeast(v, fl + 1L)
        if (!session.fixpointCancelled && upCp is PropagationResult.Unsat) upInf = true
        session.popToLevel(savedLevel)
        if (session.fixpointCancelled || stop()) break

        if (!downInf && !upInf && effectiveLpIterCap > 0) {
            val lpProbe = driver.probeColumnFloat(
                col,
                fl,
                basis,
                effectiveLpIterCap,
                stop,
                workLimit = workLimit,
                refutes = { driver.floatRayRefutes(it) },
            )
            if (lpProbe != null) {
                if (lpProbe.down.infeasible) downInf = true
                if (lpProbe.up.infeasible) upInf = true
            }
        }

        if (downInf && upInf) {
            return RootProbeOutcome(fixings = fixings, infeasible = true)
        }
        if (downInf || upInf) {
            val res = when {
                isBool -> session.implyBool(v, downInf)
                downInf -> session.implyIntAtLeast(v, fl + 1L)
                else -> session.implyIntAtMost(v, fl)
            }
            if (res is PropagationResult.Unsat) {
                return RootProbeOutcome(fixings = fixings, infeasible = true)
            }
            if (session.fixpointCancelled) break
            fixings++
        }
    }
    return RootProbeOutcome(fixings = fixings, infeasible = false)
}

// Optimization-based bound tightening (OBBT) column probes over `BnbNodeLpDriver` in both exact
// and numerical modes, restoring the driver's original objective in `finally`.
internal object BnbObbtProber {
    @Suppress("ReturnCount")
    fun probeExactBound(
        driver: BnbNodeLpDriver,
        col: Int,
        upper: Boolean,
        stop: ExecutionControl,
        onQuery: () -> Unit = {},
        onRefutation: () -> Unit = {},
    ): Pair<Boolean, BigFraction?> {
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val numVars = solver.state.model.numVars
        val zero = ExactLpNumber.of(0L)
        val sign = if (upper) ExactLpNumber.of(-1L) else ExactLpNumber.of(1L)
        val probeObj = ExactLpObjective(List(numVars) { if (it == col) sign else zero }, sense = Sense.MINIMIZE)
        return try {
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            onQuery()
            val certified = solver.solve(
                warm = null,
                token = stop,
                claim = LpClaim.BOUND,
                completeUnbounded = false,
            )
            stop.charge(maxOf(1L, solver.lastMetrics.pivots.toLong()))
            if (certified?.verdict == LpVerdict.INFEASIBLE) {
                onRefutation()
                return true to null
            }
            val value = when (certified?.verdict) {
                LpVerdict.ATTAINED_OPTIMUM, LpVerdict.CERTIFIED_BOUND -> certified.bound?.value
                else -> null
            }
            false to if (upper) value?.negated() else value
        } finally {
            solver.replaceObjective(originalObj, ExecutionControl.Never)
            driver.resetSyncTracking()
        }
    }

    @Suppress("ReturnCount")
    fun runExactOnColumn(
        driver: BnbNodeLpDriver,
        col: Int,
        exactBox: ExactBox,
        fitsLp: (BigFraction) -> Boolean,
        stop: ExecutionControl,
        onQuery: () -> Unit = {},
        onRefutation: () -> Unit = {},
    ): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>(2)

        fun closeSide(upper: Boolean): Boolean {
            val (inf, bound) = probeExactBound(driver, col, upper, stop, onQuery, onRefutation)
            if (inf) return false
            if (bound != null && fitsLp(bound)) {
                changes.add(BnbBoundChange(col, upper, ExactLpNumber.of(bound)))
            }
            return true
        }
        if (exactBox.lower == null && !closeSide(upper = false)) return null
        if (exactBox.upper == null && !stop() && !closeSide(upper = true)) return null
        return changes
    }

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
                    ?.let { changes.add(BnbBoundChange(col, upper, ExactLpNumber.of(it))) }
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
