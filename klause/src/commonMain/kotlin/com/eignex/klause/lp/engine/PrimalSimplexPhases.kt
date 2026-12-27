package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.SparseSlices
import kotlin.math.abs

internal class PrimalSimplexPhases(
    basis: SimplexBasisLifecycle,
    private val workspace: SimplexWorkspace,
    private val control: SimplexSolveControl,
    private val observations: SimplexObservations,
    private val operations: PrimalBasisOperations,
    private val monitor: SimplexPhaseMonitor,
    private val tolerance: Double = SIMPLEX_TOLERANCE,
    private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    private val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    private val basicVar = basis.basicVar
    private val status = basis.status
    private val phaseOneBeta = workspace.phaseOneBeta
    private val phaseOneGradient = workspace.phaseOneGradient
    private val phaseOneDuals = workspace.phaseOneDuals
    private val work = control.work
    private val progressTrace: SimplexProgressTrace? get() = monitor.trace
    private var phaseOneRatio: PrimalPhaseOneRatio? = null

    // The improving ray of the last UNBOUNDED stop over all columns, scaled. A basic rate the ratio test read as no
    // movement, under its tolerance toward a finite bound, is zero, as that test treated it.
    var unboundedRay: DoubleArray? = null
        private set

    private fun stopped(reason: LpFloatTermination): PrimalPhaseResult {
        observations.termination = reason
        return PrimalPhaseResult.FAILED
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount", "LongMethod")
    suspend fun repair(
        model: LpModel,
        numerical: LpScalingView,
        progress: SolveProgress,
        phaseOneLongSteps: Boolean,
        phaseOneIncrementalValues: Boolean,
        canRetryUnscaled: Boolean = false,
    ): PrimalPhaseResult {
        val m = model.m
        val numVars = model.numVars
        val beta = operations.basicValues(phaseOneBeta)
        if (control.workExhausted()) {
            observations.termination = LpFloatTermination.WORK
            return PrimalPhaseResult.FAILED
        }
        val gamma = phaseOneGradient
        val pi = phaseOneDuals
        val blandStall = (2L * (m + numVars) + tuning.blandStallBase).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
        var phaseOneDegenerate = 0
        var valueUpdates = 0
        while (control.iterationsRemain(progress)) {
            monitor.checkpoint(progress)
            val iteration = progress.primalIterations++
            if (iteration % SIMPLEX_CANCEL_POLL == 0 && control.cancellation()) {
                observations.termination = LpFloatTermination.CANCELLED
                return PrimalPhaseResult.FAILED
            }
            if (control.workExhausted()) {
                observations.termination = LpFloatTermination.WORK
                return PrimalPhaseResult.FAILED
            }
            val bland = phaseOneDegenerate >= blandStall
            if (canRetryUnscaled &&
                phaseOneDegenerate.toLong() >= tuning.dualStallEpochFactor.toLong() * blandStall.toLong()
            ) {
                return PrimalPhaseResult.NUMERICAL_FAILURE
            }
            var w = phaseOneViolation(model, numerical, beta, gamma)
            if (w <= feasibilityTolerance && valueUpdates > 0) {
                operations.basicValues(beta)
                valueUpdates = 0
                if (control.workExhausted()) {
                    observations.termination = LpFloatTermination.WORK
                    return PrimalPhaseResult.FAILED
                }
                w = phaseOneViolation(model, numerical, beta, gamma)
            }
            monitor.sample(SimplexPhase.PRIMAL_FEASIBILITY, beta)
            if (w <= feasibilityTolerance) return PrimalPhaseResult.COMPLETE // feasible

            operations.transposeGradient(gamma, pi)
            when (operations.refactorAtSafePoint()) {
                null -> Unit

                // Fresh factors of the same basis after a routine trigger: re-derive β on them and price again,
                // spending no restart; the iteration it takes keeps a trigger at every safe point bounded.
                PrimalPhaseRefactor.UNCHANGED -> {
                    operations.basicValues(beta)
                    valueUpdates = 0
                    continue
                }

                PrimalPhaseRefactor.RESTART -> return PrimalPhaseResult.RESTART

                PrimalPhaseRefactor.BASIS_CHANGED -> return PrimalPhaseResult.BASIS_CHANGED

                PrimalPhaseRefactor.FAILED -> return PrimalPhaseResult.FAILED
            }
            // Entering reduces w: from lower if π·A_j > 0, from upper if π·A_j < 0; pick the steepest.
            var q = -1
            var qAtLower = true
            var best = tolerance
            monitor.profiled(SimplexProfilePhase.PRICING) {
                val products = operations.columnProducts(pi)
                for (j in 0 until numVars) {
                    if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
                    progressTrace?.let { it.pricedColumns++ }
                    operations.chargeColumn(j)
                    val pj = products[j]
                    val atLower = status[j] == VarStatus.AT_LOWER || (status[j] == VarStatus.FREE && pj > 0.0)
                    val gain = if (atLower) pj else -pj
                    if (bland) {
                        if (gain > tolerance) {
                            q = j
                            qAtLower = atLower
                            break
                        }
                    } else if (gain > best) {
                        best = gain
                        q = j
                        qAtLower = atLower
                    }
                }
            }
            if (q == -1) {
                if (valueUpdates > 0) {
                    operations.basicValues(beta)
                    valueUpdates = 0
                    continue
                }
                observations.termination = LpFloatTermination.INFEASIBLE_CANDIDATE
                return PrimalPhaseResult.INFEASIBLE
            }

            val spike = operations.spike(q)
            val dir = if (qAtLower) 1.0 else -1.0
            val canFlip = status[q] != VarStatus.FREE &&
                if (qAtLower) model.hasFiniteUpper(q) else model.hasFiniteLower(q)
            val range = if (!canFlip) {
                Double.POSITIVE_INFINITY
            } else if (!(numerical.upperD(q) - numerical.lowerD(q)).isFinite()) {
                Double.POSITIVE_INFINITY
            } else {
                numerical.boundRangeD(q)
            }
            var tMax = range
            var leaving = -1
            var leavingToUpper = false
            var leavingVar = Int.MAX_VALUE
            var longStepChosen = false
            if (phaseOneLongSteps && !bland) {
                val ratio = phaseOneRatio ?: PrimalPhaseOneRatio(m).also { phaseOneRatio = it }
                val step = ratio.choose(
                    model, numerical, basicVar, beta, spike, dir, range, tolerance, work,
                )
                if (step != null) {
                    tMax = step.length
                    leaving = step.leaving
                    leavingToUpper = step.toUpper
                    longStepChosen = true
                }
                val cancelled = control.cancellation()
                if (cancelled || control.workExhausted()) {
                    observations.termination = if (cancelled) LpFloatTermination.CANCELLED else LpFloatTermination.WORK
                    return PrimalPhaseResult.FAILED
                }
            }
            if (!longStepChosen) {
                spike.forEachStored { i, alphaI ->
                    val rate = -alphaI * dir // dβ_i/dt
                    if (abs(rate) < tolerance) return@forEachStored
                    val v = basicVar[i]
                    val hi = if (model.hasFiniteUpper(v)) numerical.upperD(v) else Double.POSITIVE_INFINITY
                    val lo = if (model.hasFiniteLower(v)) numerical.lowerD(v) else Double.NEGATIVE_INFINITY
                    var t = Double.POSITIVE_INFINITY
                    var toUpper = false
                    when {
                        // Below its lower bound: a rising β_i reaches feasibility at l_i and may leave.
                        gamma[i] < 0 -> if (rate > 0) t = (lo - beta[i]) / rate

                        // Above its upper bound: a falling β_i reaches feasibility at u_i and may leave.
                        gamma[i] > 0 -> if (rate < 0) {
                            t = (beta[i] - hi) / -rate
                            toUpper = true
                        }

                        // Feasible: blocks at whichever bound it heads toward.
                        rate < 0 && model.hasFiniteLower(v) -> t = (beta[i] - lo) / -rate

                        rate > 0 && model.hasFiniteUpper(v) -> {
                            t = (hi - beta[i]) / rate
                            toUpper = true
                        }
                    }
                    if (!t.isFinite()) return@forEachStored
                    val tieBreak = if (bland) v < leavingVar else i < leaving
                    if (t < tMax - tolerance || (leaving != -1 && t <= tMax + tolerance && tieBreak)) {
                        if (t < tMax) tMax = t
                        leaving = i
                        leavingToUpper = toUpper
                        leavingVar = v
                    }
                }
            }
            if (!canFlip && !tMax.isFinite()) return PrimalPhaseResult.FAILED // no blocker
            if (tMax <= tolerance) phaseOneDegenerate++ else phaseOneDegenerate = 0
            progressTrace?.step(SimplexPhase.PRIMAL_FEASIBILITY, tMax, tolerance, flip = leaving == -1)
            if (leaving == -1) {
                if (phaseOneIncrementalValues && tMax.isFinite()) advancePhaseOneValues(spike, beta, dir * tMax)
                status[q] = if (qAtLower) VarStatus.AT_UPPER else VarStatus.AT_LOWER
                if (!phaseOneIncrementalValues || !tMax.isFinite() || ++valueUpdates >= tuning.primalRefreshInterval) {
                    operations.basicValues(beta)
                    valueUpdates = 0
                }
                continue
            }
            if (abs(spike[leaving]) < tolerance) {
                observations.smallPivotBails++
                return PrimalPhaseResult.NUMERICAL_FAILURE
            }
            if (phaseOneIncrementalValues) {
                val enteringValue = numerical.seat(status[q], q) + dir * tMax
                advancePhaseOneValues(spike, beta, dir * tMax, leaving, enteringValue)
            }
            val evicted = basicVar[leaving]
            status[evicted] = model.sideStatus(evicted, leavingToUpper)
            basicVar[leaving] = q
            status[q] = VarStatus.BASIC
            observations.pivots++
            when (operations.foldPivot(leaving, q, evicted)) {
                PivotFold.UPDATED -> {
                    if (!phaseOneIncrementalValues || ++valueUpdates >= tuning.primalRefreshInterval) {
                        operations.basicValues(beta)
                        valueUpdates = 0
                    }
                }
                PivotFold.REBUILT -> {
                    operations.basicValues(beta)
                    valueUpdates = 0
                }
                PivotFold.RESIDUAL_REBUILT -> return PrimalPhaseResult.RESTART
                PivotFold.BASIS_CHANGED -> return PrimalPhaseResult.BASIS_CHANGED
                PivotFold.FAILED -> return PrimalPhaseResult.FAILED
            }
        }
        observations.termination = LpFloatTermination.PIVOTS
        return PrimalPhaseResult.FAILED // budget exhausted
    }

    private fun phaseOneViolation(
        model: LpModel,
        numerical: LpScalingView,
        beta: DoubleArray,
        gradient: DoubleArray,
    ): Double =
        monitor.profiled(SimplexProfilePhase.FEASIBILITY_SCAN) {
            var violation = 0.0
            for (i in 0 until model.m) {
                val column = basicVar[i]
                val lower = if (model.hasFiniteLower(column)) numerical.lowerD(column) else Double.NEGATIVE_INFINITY
                val upper = if (model.hasFiniteUpper(column)) numerical.upperD(column) else Double.POSITIVE_INFINITY
                gradient[i] = when {
                    beta[i] < lower - feasibilityTolerance -> {
                        violation += lower - beta[i]
                        -1.0
                    }
                    beta[i] > upper + feasibilityTolerance -> {
                        violation += beta[i] - upper
                        1.0
                    }
                    else -> 0.0
                }
            }
            violation
        }

    private fun advancePhaseOneValues(
        spike: IndexedVector,
        beta: DoubleArray,
        delta: Double,
        leaving: Int = -1,
        enteringValue: Double = 0.0,
    ) {
        if (delta != 0.0) {
            val m = beta.size
            // A dimension charge keeps the allowance independent of the backend's indexed storage.
            work.add(2L * m)
            spike.forEachStored { row, value ->
                if (row != leaving) {
                    beta[row] -= value * delta
                    if (!beta[row].isFinite()) throw BasisArithmeticException("nonfinite primal value")
                }
            }
        }
        if (leaving >= 0) {
            if (!enteringValue.isFinite()) throw BasisArithmeticException("nonfinite entering value")
            work.add(1)
            beta[leaving] = enteringValue
        }
        progressTrace?.let { it.primalValueUpdates++ }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount", "LongMethod", "LongParameterList")
    suspend fun optimize(
        model: LpModel,
        numerical: LpScalingView,
        progress: SolveProgress,
        beta: DoubleArray,
        primalPricingTolerance: Double,
        rowPtr: IntArray,
        rowCols: IntArray,
        rowVals: DoubleArray,
        canRetryUnscaled: Boolean = false,
    ): PrimalPhaseResult {
        val m = model.m
        val numVars = model.numVars
        val blandStall = (2L * (m + numVars) + tuning.blandStallBase).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
        val reducedCosts = workspace.enteringRatios
        val carryDuals = m > 1
        val useDevex = m >= tuning.primalDevexMinRows
        val primalWeights = if (useDevex) DoubleArray(numVars) { 1.0 } else null
        val primalRef = if (useDevex) BooleanArray(numVars) { status[it] != VarStatus.BASIC } else null
        val devexResetCadence = maxOf(tuning.devexPrimalResetMinPivots, m)
        var devexPivots = 0
        fun resetPrimalDevex() {
            val weights = primalWeights ?: return
            val ref = primalRef ?: return
            for (j in 0 until numVars) ref[j] = status[j] != VarStatus.BASIC
            weights.fill(1.0)
            devexPivots = 0
        }
        workspace.beginDualPass()
        var epoch = 0
        var valueUpdates = 0
        var duals: DoubleArray? = null
        var dualUpdates = 0
        unboundedRay = null
        while (control.iterationsRemain(progress)) {
            monitor.checkpoint(progress)
            val iteration = progress.primalIterations++
            if (iteration % SIMPLEX_CANCEL_POLL == 0 && control.cancellation()) {
                return stopped(LpFloatTermination.CANCELLED)
            }
            if (control.workExhausted()) return stopped(LpFloatTermination.WORK)
            // Floating Bland ordering is a bounded anti-cycling heuristic, not a termination proof.
            val bland = progress.primalDegenerate >= blandStall
            if (canRetryUnscaled &&
                progress.primalDegenerate.toLong() >= tuning.dualStallEpochFactor.toLong() * blandStall.toLong()
            ) {
                return PrimalPhaseResult.NUMERICAL_FAILURE
            }
            if (bland && !progress.primalBlandActive) observations.numericalMetrics.primalBlandEntries++
            progress.primalBlandActive = bland
            val pricedFresh = duals == null
            if (duals == null) {
                val freshDuals = operations.objectiveDuals()
                when (operations.refactorAtSafePoint()) {
                    null -> Unit

                    PrimalPhaseRefactor.UNCHANGED -> {
                        operations.basicValues(beta)
                        valueUpdates = 0
                        continue
                    }

                    PrimalPhaseRefactor.RESTART -> return PrimalPhaseResult.RESTART

                    PrimalPhaseRefactor.BASIS_CHANGED -> return PrimalPhaseResult.RESTART

                    PrimalPhaseRefactor.FAILED -> return PrimalPhaseResult.FAILED
                }
                monitor.profiled(SimplexProfilePhase.PRICING) {
                    val products = operations.columnProducts(freshDuals)
                    for (j in 0 until numVars) {
                        if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
                        operations.chargeColumn(j)
                        reducedCosts[j] = numerical.costD(j) - products[j]
                    }
                }
                duals = freshDuals
                dualUpdates = 0
            }
            var q = -1
            var qAtLower = true
            var bestScore = 0.0
            monitor.sample(SimplexPhase.PRIMAL_OBJECTIVE, beta)
            monitor.profiled(SimplexProfilePhase.PRICING) {
                for (j in 0 until numVars) {
                    if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
                    progressTrace?.let { it.pricedColumns++ }
                    if (!pricedFresh) work.add(1)
                    val dj = reducedCosts[j]
                    val atLower = status[j] == VarStatus.AT_LOWER || (status[j] == VarStatus.FREE && dj < 0.0)
                    // From lower, increasing improves iff d_j < 0; from upper, decreasing improves iff d_j > 0.
                    val gain = if (atLower) -dj else dj
                    if (gain <= primalPricingTolerance) continue
                    if (bland) {
                        q = j // first (lowest-index) improving column
                        qAtLower = atLower
                        break
                    }
                    val score = if (primalWeights != null) gain * gain / primalWeights[j] else gain
                    if (score > bestScore) {
                        bestScore = score
                        q = j
                        qAtLower = atLower
                    }
                }
            }
            if (q == -1) {
                if (dualUpdates > 0 || valueUpdates > 0) {
                    if (valueUpdates > 0) {
                        operations.basicValues(beta)
                        valueUpdates = 0
                        if (control.workExhausted()) return stopped(LpFloatTermination.WORK)
                    }
                    if (dualUpdates > 0) {
                        duals = null
                        dualUpdates = 0
                        progress.primalIterations--
                        continue
                    }
                    when (operations.refactorAtSafePoint()) {
                        null -> Unit

                        PrimalPhaseRefactor.UNCHANGED -> {
                            operations.basicValues(beta)
                            duals = null
                            dualUpdates = 0
                            progress.primalIterations--
                            continue
                        }

                        PrimalPhaseRefactor.RESTART, PrimalPhaseRefactor.BASIS_CHANGED ->
                            return PrimalPhaseResult.RESTART

                        PrimalPhaseRefactor.FAILED -> return PrimalPhaseResult.FAILED
                    }
                }
                return PrimalPhaseResult.COMPLETE // no improving column ⇒ optimal
            }

            val spike = operations.spike(q)
            val dir = if (qAtLower) 1.0 else -1.0 // x_q moves by dir·t, t ≥ 0
            val canFlip = status[q] != VarStatus.FREE &&
                if (qAtLower) model.hasFiniteUpper(q) else model.hasFiniteLower(q)
            val boundRange = if (!canFlip) {
                Double.POSITIVE_INFINITY
            } else if (!(numerical.upperD(q) - numerical.lowerD(q)).isFinite()) {
                Double.POSITIVE_INFINITY
            } else {
                numerical.boundRangeD(q)
            }
            var tMax = boundRange
            var leaving = -1
            var leavingToUpper = false
            var leavingVar = Int.MAX_VALUE
            var minTrueStep = boundRange
            if (bland || !useDevex) {
                spike.forEachStored { i, alphaI ->
                    val rate = -alphaI * dir // dβ_i/dt
                    var t = Double.POSITIVE_INFINITY
                    var toUpper = false
                    val v = basicVar[i]
                    if (rate < -tolerance && model.hasFiniteLower(v)) {
                        t = (beta[i] - numerical.lowerD(v)) / -rate
                    } else if (rate > tolerance && model.hasFiniteUpper(v)) {
                        t = (numerical.upperD(v) - beta[i]) / rate // β_i rises to its upper bound
                        toUpper = true
                    }
                    if (!t.isFinite()) return@forEachStored
                    if (t < minTrueStep) minTrueStep = t
                    val accept =
                        t < tMax - tolerance ||
                            (leaving != -1 && t <= tMax + tolerance && if (bland) v < leavingVar else i < leaving)
                    if (accept) {
                        if (t < tMax) tMax = t
                        leaving = i
                        leavingToUpper = toUpper
                        leavingVar = v
                    }
                }
            } else {
                // Harris two-pass ratio test: pass 1 finds the relaxed step ceiling allowing simplexHarrisTolerance
                // slip; pass 2 selects the largest pivot among blockers within that ceiling (or flips q if free).
                val harrisTol = simplexHarrisTolerance(feasibilityTolerance)
                var harrisMax = boundRange
                spike.forEachStored { i, alphaI ->
                    val rate = -alphaI * dir
                    val v = basicVar[i]
                    if (rate < -tolerance && model.hasFiniteLower(v)) {
                        val lo = numerical.lowerD(v)
                        val t = (beta[i] - lo) / -rate
                        if (t < minTrueStep) minTrueStep = t
                        val relaxed = (beta[i] - (lo - harrisTol)) / -rate
                        if (relaxed < harrisMax) harrisMax = relaxed
                    } else if (rate > tolerance && model.hasFiniteUpper(v)) {
                        val hi = numerical.upperD(v)
                        val t = (hi - beta[i]) / rate
                        if (t < minTrueStep) minTrueStep = t
                        val relaxed = ((hi + harrisTol) - beta[i]) / rate
                        if (relaxed < harrisMax) harrisMax = relaxed
                    }
                }
                if (minTrueStep.isFinite() && (!boundRange.isFinite() || boundRange > harrisMax)) {
                    val limit = maxOf(harrisMax, minTrueStep)
                    var bestMag = -1.0
                    var chosenT = Double.POSITIVE_INFINITY
                    spike.forEachStored { i, alphaI ->
                        val rate = -alphaI * dir
                        val v = basicVar[i]
                        var t = Double.POSITIVE_INFINITY
                        var toUpper = false
                        if (rate < -tolerance && model.hasFiniteLower(v)) {
                            t = (beta[i] - numerical.lowerD(v)) / -rate
                        } else if (rate > tolerance && model.hasFiniteUpper(v)) {
                            t = (numerical.upperD(v) - beta[i]) / rate
                            toUpper = true
                        }
                        if (t > limit) return@forEachStored
                        val mag = abs(rate)
                        if (mag > bestMag || (mag == bestMag && (t < chosenT || (t == chosenT && i < leaving)))) {
                            bestMag = mag
                            chosenT = t
                            leaving = i
                            leavingToUpper = toUpper
                            leavingVar = v
                        }
                    }
                    tMax = maxOf(0.0, chosenT)
                }
            }
            if (minTrueStep < -feasibilityTolerance && valueUpdates > 0) {
                operations.basicValues(beta)
                valueUpdates = 0
                progress.primalIterations--
                continue
            }
            if (!canFlip && !minTrueStep.isFinite()) {
                if (valueUpdates > 0 || dualUpdates > 0) {
                    if (valueUpdates > 0) {
                        operations.basicValues(beta)
                        valueUpdates = 0
                    }
                    duals = null
                    dualUpdates = 0
                    progress.primalIterations--
                    continue
                }
                // This basis is primal feasible; an unbounded objective does not make it dual feasible.
                unboundedRay = DoubleArray(numVars).also { ray ->
                    ray[q] = dir
                    spike.forEachStored { i, alphaI ->
                        val rate = -alphaI * dir
                        val column = basicVar[i]
                        val bounded = if (rate < 0.0) model.hasFiniteLower(column) else model.hasFiniteUpper(column)
                        if (!bounded) ray[column] = rate
                    }
                }
                return PrimalPhaseResult.UNBOUNDED
            }
            if (leaving == -1) {
                // The entering variable reaches its opposite bound first: flip it, no basis change.
                progressTrace?.step(SimplexPhase.PRIMAL_OBJECTIVE, tMax, tolerance, flip = true)
                val carried = valueUpdates < tuning.primalRefreshInterval - 1 &&
                    carryPhaseTwoFlipValues(spike, beta, dir * tMax)
                status[q] = if (qAtLower) VarStatus.AT_UPPER else VarStatus.AT_LOWER
                if (carried) {
                    valueUpdates++
                } else {
                    operations.basicValues(beta)
                    valueUpdates = 0
                }
                continue
            }
            val spikePivot = spike[leaving]
            if (!spikePivot.isFinite() || abs(spikePivot) < tolerance) {
                if (valueUpdates > 0 || dualUpdates > 0) {
                    if (valueUpdates > 0) {
                        operations.basicValues(beta)
                        valueUpdates = 0
                    }
                    duals = null
                    dualUpdates = 0
                    progress.primalIterations--
                    continue
                }
                observations.smallPivotBails++
                return PrimalPhaseResult.NUMERICAL_FAILURE // numerically singular pivot
            }
            progress.primalDegenerate = if (tMax <= tolerance) progress.primalDegenerate + 1 else 0
            progressTrace?.step(SimplexPhase.PRIMAL_OBJECTIVE, tMax, tolerance)
            val evicted = basicVar[leaving]
            val leavingSide = model.sideStatus(evicted, leavingToUpper)
            var computedPivotRow = false
            var touchedCount = 0
            val currentDuals = duals
            if (carryDuals && dualUpdates < tuning.primalRefreshInterval - 1) {
                val pivotRow = operations.pivotalRow(leaving)
                computedPivotRow = true
                if (epoch == Int.MAX_VALUE) {
                    workspace.beginDualPass()
                    epoch = 0
                }
                epoch++
                touchedCount = formPivotRow(epoch, pivotRow, rowPtr, rowCols, rowVals)
                val advanced = monitor.profiled(SimplexProfilePhase.PRICING) {
                    advancePhaseTwoDuals(
                        model, checkNotNull(currentDuals), reducedCosts, pivotRow, epoch, touchedCount, q, evicted,
                        spikePivot,
                    )
                }
                if (advanced) {
                    dualUpdates++
                } else {
                    duals = null
                    dualUpdates = 0
                }
            } else {
                duals = null
                dualUpdates = 0
            }
            if (primalWeights != null && primalRef != null) {
                var trueWeight = if (primalRef[q]) 1.0 else 0.0
                spike.forEachStored { i, alphaI ->
                    if (primalRef[basicVar[i]]) trueWeight += alphaI * alphaI
                }
                if (!trueWeight.isFinite() || trueWeight < 1.0) trueWeight = 1.0
                val evictedWeight = trueWeight / (spikePivot * spikePivot)
                primalWeights[evicted] = if (evictedWeight.isFinite() && evictedWeight > 1.0) evictedWeight else 1.0
                if (computedPivotRow) {
                    val touched = workspace.touchedColumns
                    val entries = workspace.pivotRowEntries
                    for (t in 0 until touchedCount) {
                        val col = touched[t]
                        if (col == q || col == evicted || status[col] == VarStatus.BASIC || model.fixed(col)) continue
                        val ratio = entries[col] / spikePivot
                        val cand = (if (primalRef[col]) 1.0 else 0.0) + ratio * ratio * trueWeight
                        if (cand.isFinite() && cand > primalWeights[col]) primalWeights[col] = cand
                    }
                }
                if (++devexPivots >= devexResetCadence) resetPrimalDevex()
            }
            val carriedValues = valueUpdates < tuning.primalRefreshInterval - 1 &&
                carryPhaseTwoPivotValues(
                    spike, beta, leaving, numerical.seat(leavingSide, evicted), numerical.seat(status[q], q),
                )
            status[evicted] = leavingSide
            basicVar[leaving] = q
            status[q] = VarStatus.BASIC
            observations.pivots++
            when (operations.foldPivot(leaving, q, evicted, withPivotEta = computedPivotRow)) {
                PivotFold.UPDATED -> {
                    if (carriedValues) {
                        valueUpdates++
                    } else {
                        operations.basicValues(beta)
                        valueUpdates = 0
                    }
                }
                PivotFold.REBUILT -> {
                    operations.basicValues(beta)
                    valueUpdates = 0
                    duals = null
                    dualUpdates = 0
                }
                PivotFold.RESIDUAL_REBUILT -> return PrimalPhaseResult.RESTART
                PivotFold.BASIS_CHANGED -> return PrimalPhaseResult.RESTART
                PivotFold.FAILED -> return PrimalPhaseResult.FAILED
            }
        }
        return stopped(LpFloatTermination.PIVOTS) // budget exhausted
    }

    private fun carryPhaseTwoFlipValues(spike: IndexedVector, beta: DoubleArray, delta: Double): Boolean {
        if (!delta.isFinite()) return false
        if (delta == 0.0) {
            progressTrace?.let { it.primalValueUpdates++ }
            return true
        }
        val next = workspace.boundChange
        work.add(2L * spike.count + 1L)
        var finite = true
        spike.forEachStored { row, value ->
            val updated = beta[row] - value * delta
            next[row] = updated
            finite = finite && updated.isFinite()
        }
        if (!finite) return false
        spike.forEachStored { row, _ -> beta[row] = next[row] }
        progressTrace?.let { it.primalValueUpdates++ }
        return true
    }

    private fun carryPhaseTwoPivotValues(
        spike: IndexedVector,
        beta: DoubleArray,
        leaving: Int,
        leavingSeat: Double,
        enteringSeat: Double,
    ): Boolean {
        val delta = (beta[leaving] - leavingSeat) / spike[leaving]
        val entered = enteringSeat + delta
        if (!entered.isFinite()) return false
        val next = workspace.boundChange
        work.add(2L * spike.count + 1L)
        var finite = true
        spike.forEachStored { row, value ->
            if (row != leaving) {
                val updated = beta[row] - value * delta
                next[row] = updated
                finite = finite && updated.isFinite()
            }
        }
        if (!finite) return false
        spike.forEachStored { row, _ -> if (row != leaving) beta[row] = next[row] }
        beta[leaving] = entered
        progressTrace?.let { it.primalValueUpdates++ }
        return true
    }

    private fun formPivotRow(
        epoch: Int,
        pivotRow: IndexedVector,
        rowPtr: IntArray,
        rowCols: IntArray,
        rowVals: DoubleArray,
    ): Int = monitor.profiled(SimplexProfilePhase.PRICING) {
        var touchedCount = 0
        val entries = workspace.pivotRowEntries
        val epochs = workspace.columnEpochs
        val touched = workspace.touchedColumns
        pivotRow.forEachStored { i, rhoI ->
            val from = rowPtr[i]
            val length = rowPtr[i + 1] - from
            work.add(length)
            touchedCount = SparseSlices.scatterAxpyUnchecked(
                rhoI, rowCols, from, rowVals, from, length,
                entries, epochs, epoch, touched, 0, touchedCount,
            )
        }
        touchedCount
    }

    // y' = y + step * rho with step = d(entering) / (rho * A(entering)), keeping reduced costs in sync.
    @Suppress("LongParameterList", "ReturnCount")
    private fun advancePhaseTwoDuals(
        model: LpModel,
        duals: DoubleArray,
        reducedCosts: DoubleArray,
        pivotRow: IndexedVector,
        epoch: Int,
        touchedCount: Int,
        entering: Int,
        leaving: Int,
        spikePivot: Double,
    ): Boolean {
        val entries = workspace.pivotRowEntries
        val epochs = workspace.columnEpochs
        if (epochs[entering] != epoch || epochs[leaving] != epoch) return false
        val alpha = entries[entering]
        val step = reducedCosts[entering] / alpha
        val pivotError = abs(alpha - spikePivot)
        val driftAllowance = carriedStateDriftAllowance(tolerance)
        val stepScale = maxOf(1.0, abs(step))
        val rowNorm = pivotRow.nrm2()
        if (!step.isFinite() || !spikePivot.isFinite() ||
            pivotError > abs(alpha) * pivotRelativeError(tolerance) ||
            (abs(step) * pivotError) / stepScale > driftAllowance ||
            abs(entries[leaving] - 1.0) > driftAllowance ||
            abs(step) * rowNorm * ROUNDING_MARGIN > driftAllowance
        ) return false

        work.add(touchedCount.toLong() + 2L * pivotRow.count)
        val touched = workspace.touchedColumns
        for (t in 0 until touchedCount) {
            val column = touched[t]
            if (column == leaving || column == entering || model.fixed(column)) continue
            val change = step * entries[column]
            if (!change.isFinite()) return false
            if (status[column] == VarStatus.BASIC) {
                if (abs(change) / stepScale > driftAllowance) return false
            } else {
                val value = reducedCosts[column]
                val updated = value - change
                if (!updated.isFinite() ||
                    maxOf(abs(value), abs(change)) * ROUNDING_MARGIN > maxOf(1.0, abs(updated)) * driftAllowance
                ) {
                    return false
                }
                reducedCosts[column] = updated
            }
        }
        val next = workspace.boundChange
        pivotRow.forEachStored { i, rho ->
            val change = step * rho
            val value = duals[i] + change
            if (!value.isFinite() ||
                maxOf(abs(duals[i]), abs(change)) * ROUNDING_MARGIN > maxOf(1.0, abs(value)) * driftAllowance
            ) {
                return false
            }
            next[i] = value
        }
        pivotRow.forEachStored { i, _ -> duals[i] = next[i] }
        reducedCosts[leaving] = -step
        reducedCosts[entering] = 0.0
        return true
    }
}
