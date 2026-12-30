package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.SparseSlices
import com.eignex.klause.util.productTail
import com.eignex.klause.util.sumTail
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

@Suppress("LongParameterList")
internal class DualSimplexPhase(
    basis: SimplexBasisLifecycle,
    private val workspace: SimplexWorkspace,
    private val pricingState: SimplexPricingState,
    private val artificialBounds: SimplexArtificialBounds,
    private val costPerturbation: SimplexCostPerturbation,
    private val control: SimplexSolveControl,
    private val observations: SimplexObservations,
    private val operations: DualBasisOperations,
    private val monitor: SimplexPhaseMonitor,
    private val pricing: LpPricingOptions,
    private val tolerance: Double = SIMPLEX_TOLERANCE,
    private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    private val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    private val basicVar = basis.basicVar
    private val status = basis.status
    private val gamma = pricingState.gamma
    private val pricingOrder = pricingState.order
    private val pricingScratch = pricingState.scratch
    private val pivotRowEntries = workspace.pivotRowEntries
    private val enteringRatios = workspace.enteringRatios
    private val eligibleColumns = workspace.eligibleColumns
    private val eligibleOrdered = workspace.eligibleOrdered
    private val theoryColumns = workspace.theoryColumns
    private val touchedColumns = workspace.touchedColumns
    private val columnEpochs = workspace.columnEpochs
    private val work = control.work
    private val cancellation = control.cancellation
    private val progressTrace: SimplexProgressTrace? get() = monitor.trace
    private val recoveryViolationLimit = simplexRecoveryViolationLimit(feasibilityTolerance)
    private val theoryPivotFloor = theoryPivotMagnitudeFloor(tolerance)
    private val leavingPricing = DualLeavingPricing(
        basicVar, gamma, artificialBounds, observations, feasibilityTolerance, tuning.minIndexedLeavingRows,
    )
    private val reducedPricing = DualReducedCostPricing(
        basis, workspace, costPerturbation, operations, observations, work, tolerance,
    )
    private val harrisTolerance: Double get() = 0.5 * tolerance
    private val minimumDelta: Double get() = 0.01 * tolerance
    private var smallPivotSeen = false
    private var smallPivotCapacity = 0.0
    private var smallPivotDualStepCeiling = Double.POSITIVE_INFINITY
    private var smallPivotSafeDualStepCeiling = Double.POSITIVE_INFINITY
    private var pivotRowDropFloor = 0.0
    private var pivotRowEntryBound = Double.POSITIVE_INFINITY
    private val smallPivotCols = IntArrayList()
    private var eligibleBuf = IntArray(0)
    private var eligibleCount = 0
    private var colState = ByteArray(0)
    private var colStateReady = false
    private var freeColumnCount = 0
    private var sparseVisitsBeforeIndex = 0
    private var residualHi = DoubleArray(0)
    private var residualLo = DoubleArray(0)
    private var residualEpochs = IntArray(0)
    private var residualTouched = IntArray(0)
    private var residualEpoch = 0
    var dualFeasibilityUncertain: Boolean = false
        private set
    var infeasibleRow: Int = -1
        private set
    var publishStoppedBound: Boolean = false
        private set
    var betaCurrent: Boolean = false
        private set
    var termination: LpFloatTermination? = null
        private set

    private inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T = monitor.profiled(phase, block)

    private fun stop(reason: LpFloatTermination, publishBound: Boolean = false): DualPhaseResult {
        termination = reason
        publishStoppedBound = publishBound
        return DualPhaseResult.STOPPED
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount", "LongMethod", "LongParameterList")
    suspend fun run(
        model: LpModel,
        numerical: LpScalingView,
        enforced: BooleanArray?,
        progress: SolveProgress,
        finiteLower: BooleanArray?,
        finiteUpper: BooleanArray?,
        fixedColumns: BooleanArray?,
        rowPtr: IntArray,
        rowCols: IntArray,
        rowVals: DoubleArray,
        rowMaxAbs: DoubleArray,
        maxColNnz: Int,
        cachedValues: Boolean,
        zeroObjective: Boolean,
        feasibilityOnly: Boolean,
    ): DualPhaseResult {
        infeasibleRow = -1
        publishStoppedBound = false
        betaCurrent = false
        dualFeasibilityUncertain = false
        termination = null
        var useCached = cachedValues
        var valueUpdates = 0
        var valueDrift = 0.0
        var devexPivotsSinceReset = 0
        val devexResetCadence = maxOf(tuning.devexDualResetMinPivots, 2 * model.m)
        leavingPricing.begin(carryValues = true)
        reducedPricing.clear()
        val carryPricing = !zeroObjective && enforced == null && model.m > 1
        val beta = workspace.dualBeta
        val pivotRowEntry = pivotRowEntries // ρ·A_j per nonbasic, reused by the bound-flip ratio test
        val ratioBuf = enteringRatios // |d_j / a_j| per eligible nonbasic
        if (eligibleBuf.size <= model.numVars) eligibleBuf = IntArray(model.numVars + 1)
        val elig = eligibleBuf
        val eligOrdered = eligibleOrdered // scratch for the ratio-ordered permutation of `elig`
        val theoryCandidates = theoryColumns
        colStateReady = false
        freeColumnCount = 0
        sparseVisitsBeforeIndex = 0
        workspace.beginDualPass()
        var epoch = 0
        // Whether an iterate's basic values are in `beta`, so a solve that stops short can still hand
        // back its bound. The buffer is reused, and holds the last iterate the loop completed.
        var haveBeta = false
        iterations@ while (control.iterationsRemain(progress)) {
            monitor.checkpoint(progress)
            progress.dualEpochSteps++
            val iteration = progress.dualIterations++
            // Cooperative deadline, phased off the first iteration so a spent budget never starts.
            if (iteration % SIMPLEX_CANCEL_POLL == 0 && cancellation()) {
                return stop(
                    LpFloatTermination.CANCELLED,
                    haveBeta && model.exactState == null,
                )
            }
            // Checked before the iteration that would exceed it.
            if (control.workExhausted()) {
                return stop(LpFloatTermination.WORK, haveBeta)
            }
            // β = B⁻¹ (b − Σ_{j nonbasic at upper} A_j·u_j)
            var refreshLeaving = !useCached || valueUpdates == 0
            if (!useCached) {
                operations.basicValues(beta)
                valueUpdates = 0
                valueDrift = 0.0
            }
            useCached = false
            when (operations.refactorAtSafePoint()) {
                null -> Unit

                SimplexBasisRefactor.UNCHANGED -> {
                    reducedPricing.clear()
                    progress.dualIterations--
                    continue
                }

                SimplexBasisRefactor.BASIS_CHANGED -> return DualPhaseResult.RESTART

                SimplexBasisRefactor.FAILED -> return DualPhaseResult.FAILED
            }
            haveBeta = true
            betaCurrent = true
            monitor.sample(if (!artificialBounds.active) SimplexPhase.DUAL else SimplexPhase.BOXED_DUAL, beta)
            // Leaving: the most infeasible basic bound, scored by Devex/DSE — violation² / γ_i. Verify the
            // chosen weight against the pivotal row which this iteration needs anyway, bounding retries per
            // iteration so underestimated rows never stall the solve in a BTRAN storm.
            var r = -1
            var worst = 0.0
            var belowLower = false
            var pivotRow: IndexedVector
            var pivotRowNorm: Double
            var trueWeight: Double
            var weightCorrections = 0
            while (true) {
                r = profiled(SimplexProfilePhase.PRICING) {
                    leavingPricing.select(numerical, beta, enforced, finiteLower, finiteUpper, refreshLeaving)
                }
                refreshLeaving = false
                if (r == -1 && valueUpdates > 0) {
                    progress.dualIterations--
                    continue@iterations
                }
                if (r != -1) {
                    worst = leavingPricing.violation
                    belowLower = leavingPricing.belowLower
                }
                if (r == -1 && artificialBounds.active) {
                    // Optimal for the boxed LP. With no nonbasic seated on an artificial side it is optimal
                    // for the real LP as well: every basic value already meets the real bounds.
                    when {
                        artificialBounds.seats() == 0 -> artificialBounds.drop(model, finiteLower, finiteUpper)

                        // The dual never moves a dual-degenerate nonbasic, so widening could not clear such a seat.
                        artificialBounds.releaseDegenerate(
                            model, numerical, costPerturbation, operations, tolerance,
                        ) > 0 -> {
                            invalidateColumnEligibility()
                            reducedPricing.clear()
                            continue@iterations
                        }

                        artificialBounds.widenings < tuning.maxArtificialWidenings -> {
                            // Widening moves only nonbasic seats, so the basis stays dual feasible.
                            artificialBounds.widenSeated()
                            progress.dualIterations--
                            continue@iterations
                        }

                        else -> return DualPhaseResult.PRIMAL_HANDOFF
                    }
                }
                if (r == -1) {
                    return DualPhaseResult.OPTIMAL // primal feasible ⇒ optimal
                }
                // Pivot row ρ = e_r^T B⁻¹ = B⁻ᵀ e_r, kept indexed: it is the hypersparse vector of a
                // simplex iteration, and its true norm verifies the maintained edge weight.
                pivotRow = operations.pivotalRow(r)
                pivotRowNorm = pivotRow.nrm2()
                trueWeight = pivotRowNorm * pivotRowNorm
                if (!(gamma[r] < tuning.devexWeightThreshold * trueWeight) ||
                    weightCorrections >= tuning.devexMaxCorrectionRetries
                ) {
                    pricingState.correctWeight(r, trueWeight)
                    break
                }
                pricingState.correctWeight(r, trueWeight)
                profiled(SimplexProfilePhase.PRICING) { leavingPricing.correctWeight(r) }
                observations.lastDevexWeightCorrections++
                weightCorrections++
                if (cancellation()) {
                    return stop(
                        LpFloatTermination.CANCELLED,
                        model.exactState == null,
                    )
                }
                if (control.workExhausted()) {
                    return stop(LpFloatTermination.WORK, true)
                }
            }

            val dualEpochBase = maxOf(tuning.dualStallThreshold, 2 * model.m)
            val dualStallThreshold = maxOf(
                tuning.dualStallThreshold,
                minOf(2 * model.m, tuning.dualStallMaxThreshold),
            )
            val dualEpochLimit = tuning.dualStallEpochFactor.toLong() * dualEpochBase.toLong()
            if (!feasibilityOnly && !zeroObjective && enforced == null &&
                (progress.dualStallPressure >= dualStallThreshold || progress.dualEpochSteps >= dualEpochLimit)
            ) {
                progress.dualStallPressure = 0
                progress.dualEpochSteps = 0L
                progress.dualEscalations++
                if (progress.dualEscalations <= tuning.perturbationMaxRounds &&
                    costPerturbation.install(model, numerical, operations, work)
                ) {
                    reducedPricing.clear()
                    monitor.checkpoint(progress)
                    if (cancellation()) return stop(LpFloatTermination.CANCELLED, false)
                    if (control.workExhausted()) return stop(LpFloatTermination.WORK, false)
                } else if (tuning.perturbationMaxRounds > 0) {
                    return DualPhaseResult.STALLED_PRIMAL_HANDOFF
                }
            }
            if (!feasibilityOnly) reducedPricing.prepare(carryPricing)
            when (operations.refactorAtSafePoint()) {
                null -> Unit

                SimplexBasisRefactor.UNCHANGED -> {
                    reducedPricing.clear()
                    progress.dualIterations--
                    continue
                }

                SimplexBasisRefactor.BASIS_CHANGED -> return DualPhaseResult.RESTART

                SimplexBasisRefactor.FAILED -> return DualPhaseResult.FAILED
            }
            val touchedCount = formPivotRow(
                epoch + 1, pivotRow, rowPtr, rowCols, rowVals, rowMaxAbs, maxColNnz, model.numVars, feasibilityOnly,
            )
            if (touchedCount >= 0) epoch++
            if (!collectEligibleEntering(
                    model, numerical, touchedCount, belowLower, enforced, feasibilityOnly, fixedColumns,
                )
            ) {
                if (!reducedPricing.carried) return DualPhaseResult.NUMERICAL_FAILURE
                reducedPricing.clear()
                progress.dualIterations--
                continue
            }
            val entering = if (eligibleCount == 0) {
                EnteringChoice.Selected(null)
            } else {
                chooseEntering(
                    elig,
                    eligibleCount,
                    eligOrdered,
                    theoryCandidates,
                    ratioBuf,
                    pivotRowEntry,
                    worst,
                    r,
                    enforced,
                    model,
                    numerical,
                    zeroObjective,
                )
            }
            if (entering == EnteringChoice.ResourceStopped) {
                observations.lastTheoryPricingResourceStops++
                val reason = if (cancellation()) LpFloatTermination.CANCELLED else LpFloatTermination.WORK
                return stop(reason, model.exactState == null)
            }
            val choice = entering as EnteringChoice.Selected
            val q = choice.column
            if ((valueUpdates > 0 || reducedPricing.carried) && q == null) {
                reducedPricing.clear()
                progress.dualIterations--
                continue
            }
            if (q == null) {
                // An update chain can produce an inaccurate pivotal row or a tiny violation that turns into a
                // false infeasibility candidate. Rebuild the factors once per solve when the violation is near
                // tolerance or the pivotal-row residual fails the refactorization threshold.
                val needsRecovery = !progress.dualNumericalRecoveryTried && operations.updateCount > 0 &&
                    (worst <= recoveryViolationLimit || !operations.pivotalRowResidualAcceptable(r))
                if (needsRecovery) {
                    tryNumericalRecovery(model, progress)?.let { return it }
                    reducedPricing.clear()
                    progress.dualIterations-- // recovery is not a pivot and consumes no iteration allowance
                    continue
                }
                if (artificialBounds.active) {
                    // The ray proves only the boxed LP infeasible: an artificial seat or range may be what
                    // blocks every entering column. With no artificial seat the basis is dual feasible for the
                    // real bounds, so the iteration is re-derived on them; otherwise the primal decides.
                    if (artificialBounds.seats() > 0) {
                        if (artificialBounds.releaseDegenerate(
                                model, numerical, costPerturbation, operations, tolerance,
                            ) > 0
                        ) {
                            invalidateColumnEligibility()
                            continue
                        }
                        return DualPhaseResult.PRIMAL_HANDOFF
                    }
                    artificialBounds.drop(model, finiteLower, finiteUpper)
                    reducedPricing.clear()
                    progress.dualIterations--
                    continue
                }
                // A coefficient can be unsafe to pivot on yet still repair the violation.
                if (smallPivotSeen && smallPivotCanRepair(model, numerical, elig, eligibleCount, worst)) {
                    if (operations.updateCount > 0) {
                        if (progress.dualNumericalRecoveryTried) return DualPhaseResult.NUMERICAL_FAILURE
                        tryNumericalRecovery(model, progress)?.let { return it }
                        reducedPricing.clear()
                        progress.dualIterations--
                        continue
                    }
                    when (verifySmallPivotRepair(
                        model, numerical, pivotRow, pivotRowNorm, rowMaxAbs, r, elig, eligibleCount, worst,
                    )) {
                        SmallPivotVerification.CAN_REPAIR -> return DualPhaseResult.NUMERICAL_FAILURE
                        SmallPivotVerification.CANNOT_REPAIR -> Unit
                        SmallPivotVerification.CANCELLED ->
                            return stop(LpFloatTermination.CANCELLED, model.exactState == null)
                        SmallPivotVerification.WORK_EXHAUSTED ->
                            return stop(LpFloatTermination.WORK, true)
                    }
                }
                infeasibleRow = r
                return DualPhaseResult.INFEASIBLE
            }

            val dualStep = maxOf(0.0, ratioBuf[q])
            if (smallPivotSeen && !feasibilityOnly) {
                if (dualStep > smallPivotDualStepCeiling) {
                    if (valueUpdates > 0 || reducedPricing.carried) {
                        reducedPricing.clear()
                        progress.dualIterations--
                        continue
                    }
                    if (artificialBounds.active) {
                        if (artificialBounds.seats() > 0) {
                            if (artificialBounds.releaseDegenerate(
                                    model, numerical, costPerturbation, operations, tolerance,
                                ) > 0
                            ) {
                                invalidateColumnEligibility()
                                continue
                            }
                            return DualPhaseResult.PRIMAL_HANDOFF
                        }
                        artificialBounds.drop(model, finiteLower, finiteUpper)
                        reducedPricing.clear()
                        progress.dualIterations--
                        continue
                    }
                    if (operations.updateCount > 0) {
                        if (progress.dualNumericalRecoveryTried) return DualPhaseResult.NUMERICAL_FAILURE
                        tryNumericalRecovery(model, progress)?.let { return it }
                        reducedPricing.clear()
                        progress.dualIterations--
                        continue
                    }
                    when (verifySmallPivotDualStep(numerical, pivotRow, pivotRowNorm, rowMaxAbs, r, dualStep)) {
                        SmallPivotStepVerification.BLOCKED -> return DualPhaseResult.NUMERICAL_FAILURE
                        SmallPivotStepVerification.CLEAR_SAFE -> Unit
                        SmallPivotStepVerification.CLEAR_UNCERTAIN -> dualFeasibilityUncertain = true
                        SmallPivotStepVerification.CANCELLED ->
                            return stop(LpFloatTermination.CANCELLED, model.exactState == null)
                        SmallPivotStepVerification.WORK_EXHAUSTED ->
                            return stop(LpFloatTermination.WORK, true)
                    }
                } else if (dualStep > smallPivotSafeDualStepCeiling) {
                    dualFeasibilityUncertain = true
                }
            }

            val spike = operations.spike(q) // spike η = B⁻¹ A_q in the pre-pivot factorization
            val spikePivot = spike[r]
            if (!spikePivot.isFinite() || abs(spikePivot) < tolerance) {
                if (valueUpdates > 0 || reducedPricing.carried) {
                    reducedPricing.clear()
                    progress.dualIterations--
                    continue
                }
                // Numerically singular pivot. Counted before giving up: a solve lost here leaves no
                // result to read, so this is the only place the loss is visible.
                observations.smallPivotBails++
                return DualPhaseResult.NUMERICAL_FAILURE
            }
            val leaving = basicVar[r]
            val flipDelta = if (choice.flipCount > 0) {
                eligibleColumns.clear()
                eligibleColumns.addAll(elig, 0, choice.flipCount)
                operations.flipDelta(eligibleColumns, choice.flipCount)
            } else {
                null
            }
            val expectedFlipRow = if (flipDelta != null) {
                expectedFlipRowChange(numerical, elig, choice.flipCount, pivotRowEntry)
            } else {
                0.0
            }
            if (reducedPricing.carried) progress.dualCarriedPricingUsed = true
            profiled(SimplexProfilePhase.PRICING) {
                reducedPricing.advance(
                    pivotRow, pivotRowNorm, pivotRowEntryBound, epoch, touchedCount, q, r, leaving, spikePivot,
                )
            }
            flipPassedBreakpoints(elig, choice.flipCount)
            if (choice.ministep) observations.lastHarrisMinistepSelections++
            if (pricingState.steepestEdge) {
                val tau = if (spike.count > 1) operations.weightFtran(pivotRow) else null
                if (pricingState.updateDse(spike, tau, r, trueWeight, pivotRowNorm)) {
                    leavingPricing.begin(carryValues = true)
                    devexPivotsSinceReset = 0
                }
            } else {
                pricingState.updateDevex(spike, r)
                if (++devexPivotsSinceReset >= devexResetCadence) {
                    pricingState.resetDevexReference()
                    leavingPricing.begin(carryValues = true)
                    devexPivotsSinceReset = 0
                }
            }
            progressTrace?.step(if (!artificialBounds.active) SimplexPhase.DUAL else SimplexPhase.BOXED_DUAL,
                dualStep, tolerance)
            if (dualStep <= tolerance || choice.ministep) {
                progress.dualStallPressure++
            } else {
                progress.dualStallPressure = maxOf(0, progress.dualStallPressure - tuning.dualStallRelief)
            }
            val canCarryValues = choice.flipCount == 0 || flipDelta != null
            val enteringSeat = if (canCarryValues) artificialBounds.seat(numerical, status[q], q) else Double.NaN
            val leavingSide = model.sideStatus(leaving, upper = !belowLower)
            val leavingSeat = if (canCarryValues) {
                artificialBounds.seat(numerical, leavingSide, leaving)
            } else {
                Double.NaN
            }
            val nextDrift = if (enteringSeat.isFinite() && leavingSeat.isFinite()) {
                carryPivotValues(
                    beta, spike, flipDelta, expectedFlipRow, pivotRowEntry[q], r,
                    leavingSeat, enteringSeat, valueDrift,
                )
            } else {
                Double.NaN
            }
            val carried = nextDrift.isFinite()
            status[leaving] = leavingSide
            basicVar[r] = q
            status[q] = VarStatus.BASIC
            if (colStateReady) {
                setColumnState(q, COL_BLOCKED)
                setColumnState(leaving, columnEligibilityState(leaving, leavingSide, model, enforced, fixedColumns))
            }
            betaCurrent = false
            if (carried) {
                valueDrift = nextDrift
                profiled(SimplexProfilePhase.PRICING) {
                    if (flipDelta != null) {
                        leavingPricing.update(flipDelta, numerical, beta, enforced, finiteLower, finiteUpper)
                    }
                    leavingPricing.update(spike, numerical, beta, enforced, finiteLower, finiteUpper)
                }
            }
            observations.pivots++
            // Hand the solver back the spike and the pivotal row it just produced, so folding the pivot
            // in costs one FTRAN rather than a recomputation. Basis refactorization leaves B unchanged, so
            // Devex weights stay valid across rebuilds.
            when (operations.foldPivot(r, q, leaving)) {
                PivotFold.UPDATED -> {
                    if (carried) {
                        useCached = true
                        betaCurrent = true
                        valueUpdates++
                    }
                }
                PivotFold.REBUILT, PivotFold.RESIDUAL_REBUILT -> {
                    reducedPricing.clear()
                }
                PivotFold.BASIS_CHANGED -> return DualPhaseResult.RESTART
                PivotFold.FAILED -> return DualPhaseResult.FAILED
            }
        }
        // The completed iterate still bounds, so hand it back rather than discarding the work.
        return stop(LpFloatTermination.PIVOTS, haveBeta)
    }

    private fun expectedFlipRowChange(
        numerical: LpScalingView,
        elig: IntArray,
        flipCount: Int,
        pivotRowEntry: DoubleArray,
    ): Double {
        var total = 0.0
        for (f in 0 until flipCount) {
            val column = elig[f]
            val delta = when (status[column]) {
                VarStatus.AT_LOWER ->
                    artificialBounds.lowerAt(numerical, column) - artificialBounds.upperAt(numerical, column)
                VarStatus.AT_UPPER ->
                    artificialBounds.upperAt(numerical, column) - artificialBounds.lowerAt(numerical, column)
                else -> return Double.NaN
            }
            total += delta * pivotRowEntry[column]
        }
        return total
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun carryPivotValues(
        beta: DoubleArray,
        spike: IndexedVector,
        flipDelta: IndexedVector?,
        expectedFlipRow: Double,
        alpha: Double,
        row: Int,
        leavingSeat: Double,
        enteringSeat: Double,
        accumulatedDrift: Double,
    ): Double {
        val spikePivot = spike[row]
        val pivotError = abs(alpha - spikePivot)
        val driftAllowance = carriedStateDriftAllowance(feasibilityTolerance)
        val remainingDrift = driftAllowance - accumulatedDrift
        if (!spikePivot.isFinite() || !alpha.isFinite() ||
            pivotError > abs(alpha) * pivotRelativeError(tolerance) || remainingDrift < 0.0
        ) return Double.NaN
        val relativePivotError = pivotError / abs(spikePivot)
        val flipRowDelta: Double
        val flipRowError: Double
        val rowErrorScale: Double
        if (flipDelta != null) {
            flipRowDelta = flipDelta[row]
            if (!flipRowDelta.isFinite() || !expectedFlipRow.isFinite()) return Double.NaN
            flipRowError = abs(flipRowDelta - expectedFlipRow)
            if (flipRowError > maxOf(1.0, abs(expectedFlipRow)) * remainingDrift) return Double.NaN
            rowErrorScale = flipRowError / abs(spikePivot)
        } else {
            flipRowDelta = 0.0
            flipRowError = 0.0
            rowErrorScale = 0.0
        }
        val prePivotRowValue = beta[row] + flipRowDelta
        val step = (prePivotRowValue - leavingSeat) / spikePivot
        val entered = enteringSeat + step
        if (!prePivotRowValue.isFinite() || !step.isFinite() || !entered.isFinite()) return Double.NaN
        val rowRound = if (flipRowDelta == 0.0) 0.0 else maxOf(abs(beta[row]), abs(flipRowDelta)) * ROUNDING_MARGIN
        val enteredRound = if (step == 0.0) 0.0 else maxOf(abs(enteringSeat), abs(step)) * ROUNDING_MARGIN
        val enteredScale = maxOf(1.0, abs(entered))
        var stepDrift = (rowRound + enteredRound + abs(step) * relativePivotError + rowErrorScale) / enteredScale
        if (!stepDrift.isFinite() || stepDrift > remainingDrift) return Double.NaN
        val next = workspace.boundChange
        work.add(2L * ((flipDelta?.count ?: 0) + spike.count) + 1L)
        var finite = true
        if (flipDelta != null) {
            flipDelta.forEachStored { i, delta ->
                if (i != row) {
                    val mid = beta[i] + delta
                    next[i] = mid
                    if (!mid.isFinite()) finite = false
                    val drift = ((if (delta == 0.0) 0.0 else maxOf(abs(beta[i]), abs(delta)) * ROUNDING_MARGIN) +
                        flipRowError) / maxOf(1.0, abs(mid))
                    if (drift > stepDrift) stepDrift = drift
                }
            }
        }
        spike.forEachStored { i, coefficient ->
            if (i != row) {
                val flipEntry = flipDelta?.get(i) ?: 0.0
                val mid = beta[i] + flipEntry
                val change = step * coefficient
                val value = mid - change
                next[i] = value
                if (!value.isFinite()) finite = false
                val flipRound = if (flipEntry == 0.0) 0.0 else maxOf(abs(beta[i]), abs(flipEntry)) * ROUNDING_MARGIN
                val pivotRound = if (change == 0.0) 0.0 else maxOf(abs(mid), abs(change)) * ROUNDING_MARGIN
                val drift = (flipRound + pivotRound + abs(change) * relativePivotError +
                    abs(coefficient) * rowErrorScale) / maxOf(1.0, abs(value))
                if (drift > stepDrift) stepDrift = drift
            }
        }
        if (!finite || !stepDrift.isFinite() || stepDrift > remainingDrift) return Double.NaN
        flipDelta?.forEachStored { i, _ -> if (i != row) beta[i] = next[i] }
        spike.forEachStored { i, _ -> if (i != row) beta[i] = next[i] }
        beta[row] = entered
        return accumulatedDrift + stepDrift
    }

    /*
     * ρ·A_j for every column ρ reaches, accumulated over the rows ρ stores into [pivotRowEntries].
     * Negligible BTRAN cancellation residue (bounded by both relative `NEGLIGIBLE_DUAL` and an absolute
     * fraction of `tolerance`) is skipped so noisy zeros do not pull dense rows into the scatter.
     * When the active rows are sparse, columns are stamped with [epoch] and listed in [touchedColumns]
     * so clearing and pricing cost only touched columns. When active rows carry at least
     * `dualPivotRowDenseRatio * numVars` entries, [pivotRowEntries] is pre-zeroed and accumulated with a
     * branchless dense scatter (returning [DENSE_PIVOT_ROW]), letting pricing and reduced-cost updates
     * scan columns sequentially without epoch checks or touched-list indirection.
     */
    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun formPivotRow(
        nextEpoch: Int,
        pivotRow: IndexedVector,
        rowPtr: IntArray,
        rowCols: IntArray,
        rowVals: DoubleArray,
        rowMaxAbs: DoubleArray,
        maxColNnz: Int,
        numVars: Int,
        feasibilityOnly: Boolean,
    ): Int = profiled(SimplexProfilePhase.PRICING) {
        var maxContribution = 0.0
        var sumContribution = 0.0
        var hasNonFinite = false
        pivotRow.forEachStored { i, rhoI ->
            val contrib = abs(rhoI) * rowMaxAbs[i]
            if (!contrib.isFinite()) {
                hasNonFinite = true
            } else {
                if (contrib > maxContribution) maxContribution = contrib
                sumContribution += contrib
            }
        }
        val dropFloor = if (feasibilityOnly || hasNonFinite || maxContribution == 0.0) {
            0.0
        } else {
            minOf(maxContribution * NEGLIGIBLE_DUAL, dualPivotRowAbsoluteDropLimit(tolerance, pivotRow.count))
        }
        pivotRowDropFloor = dropFloor
        var rowEntries = 0L
        pivotRow.forEachStored { i, rhoI ->
            if (dropFloor == 0.0 || abs(rhoI) * rowMaxAbs[i] > dropFloor) {
                rowEntries += (rowPtr[i + 1] - rowPtr[i]).toLong()
            }
        }
        if (rowEntries == 0L) {
            pivotRowEntryBound = 0.0
            return@profiled 0
        }
        pivotRowEntryBound = if (hasNonFinite || !sumContribution.isFinite()) {
            Double.POSITIVE_INFINITY
        } else {
            val rawBound = minOf(sumContribution, maxColNnz.toDouble() * maxContribution)
            if (!rawBound.isFinite()) {
                Double.POSITIVE_INFINITY
            } else {
                dualPivotEntryBound(rawBound, pivotRow.count)
            }
        }
        work.add(rowEntries)
        observations.dualPivotRowEntries += rowEntries
        val denseThreshold = maxOf(1L, (numVars.toDouble() * tuning.dualPivotRowDenseRatio).toLong())
        if (rowEntries >= denseThreshold) {
            pivotRowEntries.fill(0.0)
            pivotRow.forEachStored { i, rhoI ->
                if (dropFloor == 0.0 || abs(rhoI) * rowMaxAbs[i] > dropFloor) {
                    val from = rowPtr[i]
                    val length = rowPtr[i + 1] - from
                    SparseSlices.scatterAxpyDenseUnchecked(
                        rhoI, rowCols, from, rowVals, from, length, pivotRowEntries,
                    )
                }
            }
            return@profiled DENSE_PIVOT_ROW
        }
        var touchedCount = 0
        pivotRow.forEachStored { i, rhoI ->
            if (dropFloor == 0.0 || abs(rhoI) * rowMaxAbs[i] > dropFloor) {
                val from = rowPtr[i]
                val length = rowPtr[i + 1] - from
                touchedCount = SparseSlices.scatterAxpyUnchecked(
                    rhoI, rowCols, from, rowVals, from, length,
                    pivotRowEntries, columnEpochs, nextEpoch, touchedColumns, 0, touchedCount,
                )
            }
        }
        return@profiled touchedCount
    }

    private fun invalidateColumnEligibility() {
        colStateReady = false
        freeColumnCount = 0
        sparseVisitsBeforeIndex = 0
    }

    private fun columnEligibilityState(
        column: Int,
        side: VarStatus,
        model: LpModel,
        enforced: BooleanArray?,
        fixedColumns: BooleanArray?,
    ): Byte {
        if (side == VarStatus.BASIC || side == VarStatus.FIXED || (fixedColumns?.get(column) ?: model.fixed(column))) {
            return COL_BLOCKED
        }
        // An unenforced row's slack never enters — it is conceptually basic forever (and the
        // reconciliation above seats it, so a nonbasic one cannot appear mid-loop).
        if (enforced != null && column >= model.n && !enforced[column - model.n]) return COL_BLOCKED
        return when (side) {
            VarStatus.AT_LOWER -> COL_AT_LOWER
            VarStatus.AT_UPPER -> COL_AT_UPPER
            VarStatus.FREE -> COL_FREE
            VarStatus.BASIC, VarStatus.FIXED -> COL_BLOCKED
        }
    }

    private fun setColumnState(column: Int, next: Byte) {
        val prev = colState[column]
        if (prev == next) return
        if (prev == COL_FREE) freeColumnCount--
        if (next == COL_FREE) freeColumnCount++
        colState[column] = next
    }

    private fun syncColumnEligibility(model: LpModel, enforced: BooleanArray?, fixedColumns: BooleanArray?) {
        val numVars = model.numVars
        if (colState.size < numVars) colState = ByteArray(numVars)
        val states = colState
        var freeCount = 0
        for (j in 0 until numVars) {
            val state = columnEligibilityState(j, status[j], model, enforced, fixedColumns)
            states[j] = state
            if (state == COL_FREE) freeCount++
        }
        freeColumnCount = freeCount
        colStateReady = true
    }

    // Eligibility is the sign rule that keeps reduced costs feasible as the leaving variable moves to its bound.
    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun collectEligibleEntering(
        model: LpModel,
        numerical: LpScalingView,
        touchedCount: Int,
        belowLower: Boolean,
        enforced: BooleanArray?,
        feasibilityOnly: Boolean,
        fixedColumns: BooleanArray?,
    ): Boolean = profiled(SimplexProfilePhase.PRICING) {
        eligibleCount = 0
        smallPivotCols.clear()
        smallPivotSeen = false
        smallPivotCapacity = 0.0
        smallPivotDualStepCeiling = Double.POSITIVE_INFINITY
        smallPivotSafeDualStepCeiling = Double.POSITIVE_INFINITY
        if (touchedCount == 0) return@profiled true
        val numVars = model.numVars
        if (!colStateReady) {
            if (touchedCount < 0) {
                syncColumnEligibility(model, enforced, fixedColumns)
            } else {
                sparseVisitsBeforeIndex += touchedCount
                if (sparseVisitsBeforeIndex >= numVars) {
                    syncColumnEligibility(model, enforced, fixedColumns)
                }
            }
        }
        val elig = eligibleBuf
        if (colStateReady && freeColumnCount == 0 && pivotRowEntryBound.isFinite() &&
            !feasibilityOnly && progressTrace == null
        ) {
            val rawCount = if (touchedCount < 0) {
                if (belowLower) {
                    filterDenseBelowLower(numVars, pivotRowEntries, colState, elig)
                } else {
                    filterDenseAboveUpper(numVars, pivotRowEntries, colState, elig)
                }
            } else {
                if (belowLower) {
                    filterSparseBelowLower(touchedColumns, touchedCount, pivotRowEntries, colState, elig)
                } else {
                    filterSparseAboveUpper(touchedColumns, touchedCount, pivotRowEntries, colState, elig)
                }
            }
            val count = priceFilteredCandidates(
                model, numerical, elig, rawCount, pivotRowEntries, colState, enteringRatios,
            )
            if (count < 0) return@profiled false
            eligibleCount = count
            return@profiled true
        }
        if (colStateReady) {
            collectEligibleWithState(model, numerical, touchedCount, belowLower, feasibilityOnly)
        } else {
            collectEligibleUnindexedSparse(
                model, numerical, touchedCount, belowLower, enforced, feasibilityOnly, fixedColumns,
            )
        }
    }

    // Zero-branch integer eligibility filters for finite pivot rows: `states[j]` is a 2-bit mask
    // (`0b00` blocked, `0b01` AT_LOWER, `0b10` AT_UPPER, `0b11` FREE) matching the positive/negative
    // repairing-entry bit selected by `shift`, while `nonZero` masks out ±0.0 without FP comparisons.
    // `out` has capacity `numVars + 1` so every speculative store stays in bounds.
    private fun filterDenseBelowLower(numVars: Int, entries: DoubleArray, states: ByteArray, out: IntArray): Int {
        var count = 0
        for (j in 0 until numVars) {
            val bits = entries[j].toRawBits()
            val nonZero = (-(bits and Long.MAX_VALUE) ushr SIGN_BIT_SHIFT).toInt()
            val shift = (bits.inv() ushr SIGN_BIT_SHIFT).toInt()
            out[count] = j
            count += (states[j].toInt() ushr shift) and nonZero
        }
        return count
    }

    private fun filterDenseAboveUpper(numVars: Int, entries: DoubleArray, states: ByteArray, out: IntArray): Int {
        var count = 0
        for (j in 0 until numVars) {
            val bits = entries[j].toRawBits()
            val nonZero = (-(bits and Long.MAX_VALUE) ushr SIGN_BIT_SHIFT).toInt()
            val shift = (bits ushr SIGN_BIT_SHIFT).toInt()
            out[count] = j
            count += (states[j].toInt() ushr shift) and nonZero
        }
        return count
    }

    private fun filterSparseBelowLower(
        touched: IntArray,
        touchedCount: Int,
        entries: DoubleArray,
        states: ByteArray,
        out: IntArray,
    ): Int {
        var count = 0
        for (t in 0 until touchedCount) {
            val j = touched[t]
            val bits = entries[j].toRawBits()
            val nonZero = (-(bits and Long.MAX_VALUE) ushr SIGN_BIT_SHIFT).toInt()
            val shift = (bits.inv() ushr SIGN_BIT_SHIFT).toInt()
            out[count] = j
            count += (states[j].toInt() ushr shift) and nonZero
        }
        return count
    }

    private fun filterSparseAboveUpper(
        touched: IntArray,
        touchedCount: Int,
        entries: DoubleArray,
        states: ByteArray,
        out: IntArray,
    ): Int {
        var count = 0
        for (t in 0 until touchedCount) {
            val j = touched[t]
            val bits = entries[j].toRawBits()
            val nonZero = (-(bits and Long.MAX_VALUE) ushr SIGN_BIT_SHIFT).toInt()
            val shift = (bits ushr SIGN_BIT_SHIFT).toInt()
            out[count] = j
            count += (states[j].toInt() ushr shift) and nonZero
        }
        return count
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun priceFilteredCandidates(
        model: LpModel,
        numerical: LpScalingView,
        out: IntArray,
        rawCount: Int,
        entries: DoubleArray,
        states: ByteArray,
        ratios: DoubleArray,
    ): Int {
        val tol = tolerance
        val negTol = -tol
        val negHarris = -harrisTolerance
        val carried = reducedPricing.carried
        var write = 0
        for (i in 0 until rawCount) {
            val j = out[i]
            val magnitude = abs(entries[j])
            val atLower = states[j] == COL_AT_LOWER
            if (magnitude < tol) {
                if (!recordSmallPivot(j, model, numerical, magnitude, atLower, free = false, feasibilityOnly = false)) {
                    return -1
                }
                continue
            }
            val reduced = reducedPricing.price(numerical, j)
            val oriented = if (atLower) reduced else -reduced
            if (!oriented.isFinite() || (carried && oriented < negTol)) return -1
            val ratio = if (oriented > 0.0 || oriented < negHarris) oriented / magnitude else 0.0
            if (!ratio.isFinite()) return -1
            ratios[j] = ratio
            if (write != i) out[write] = j
            write++
        }
        return write
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun collectEligibleWithState(
        model: LpModel,
        numerical: LpScalingView,
        touchedCount: Int,
        belowLower: Boolean,
        feasibilityOnly: Boolean,
    ): Boolean {
        val entries = pivotRowEntries
        val states = colState
        val ratios = enteringRatios
        val elig = eligibleBuf
        var count = 0
        if (touchedCount < 0) {
            val numVars = model.numVars
            for (j in 0 until numVars) {
                val state = states[j]
                if (state == COL_BLOCKED) continue
                val next = visitStateCandidate(
                    j, state, entries[j], model, numerical, belowLower, feasibilityOnly, ratios, elig, count,
                )
                if (next < 0) return false
                count = next
            }
        } else {
            val touched = touchedColumns
            for (t in 0 until touchedCount) {
                val j = touched[t]
                val state = states[j]
                if (state == COL_BLOCKED) continue
                val next = visitStateCandidate(
                    j, state, entries[j], model, numerical, belowLower, feasibilityOnly, ratios, elig, count,
                )
                if (next < 0) return false
                count = next
            }
        }
        eligibleCount = count
        return true
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun collectEligibleUnindexedSparse(
        model: LpModel,
        numerical: LpScalingView,
        touchedCount: Int,
        belowLower: Boolean,
        enforced: BooleanArray?,
        feasibilityOnly: Boolean,
        fixedColumns: BooleanArray?,
    ): Boolean {
        val touched = touchedColumns
        val entries = pivotRowEntries
        val ratios = enteringRatios
        val elig = eligibleBuf
        var count = 0
        for (t in 0 until touchedCount) {
            val j = touched[t]
            val state = columnEligibilityState(j, status[j], model, enforced, fixedColumns)
            if (state == COL_BLOCKED) continue
            val next = visitStateCandidate(
                j, state, entries[j], model, numerical, belowLower, feasibilityOnly, ratios, elig, count,
            )
            if (next < 0) return false
            count = next
        }
        eligibleCount = count
        return true
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount", "NOTHING_TO_INLINE")
    private inline fun visitStateCandidate(
        j: Int,
        state: Byte,
        a: Double,
        model: LpModel,
        numerical: LpScalingView,
        belowLower: Boolean,
        feasibilityOnly: Boolean,
        ratios: DoubleArray,
        elig: IntArray,
        count: Int,
    ): Int {
        if (a == 0.0) return count
        if (!a.isFinite()) return -1
        val atLower = state == COL_AT_LOWER
        val free = state == COL_FREE
        // Moving away from the same side as the leaving violation requires a negative pivot.
        val needsNegative = atLower == belowLower
        if (!free && (a < 0.0) != needsNegative) return count
        val magnitude = abs(a)
        if (magnitude < tolerance) {
            return if (recordSmallPivot(j, model, numerical, magnitude, atLower, free, feasibilityOnly)) count else -1
        }
        progressTrace?.let { it.pricedColumns++ }
        val reduced = if (feasibilityOnly) 0.0 else reducedPricing.price(numerical, j)
        // In the direction of motion, dual feasibility is the same lower bound for every side.
        val oriented = when {
            atLower -> reduced
            free -> -abs(reduced)
            else -> -reduced
        }
        if (!oriented.isFinite() || (reducedPricing.carried && oriented < -tolerance)) return -1
        val ratio = if (oriented > 0.0 || oriented < -harrisTolerance) oriented / magnitude else 0.0
        if (!ratio.isFinite()) return -1
        ratios[j] = ratio
        elig[count] = j
        return count + 1
    }

    @Suppress("ReturnCount")
    private fun tryNumericalRecovery(model: LpModel, progress: SolveProgress): DualPhaseResult? {
        progress.dualNumericalRecoveryTried = true
        if (cancellation()) {
            return stop(
                LpFloatTermination.CANCELLED,
                model.exactState == null,
            )
        }
        if (control.workExhausted()) {
            return stop(LpFloatTermination.WORK, true)
        }
        return when (operations.recoverNumerically()) {
            SimplexBasisRefactor.UNCHANGED -> null
            SimplexBasisRefactor.BASIS_CHANGED -> DualPhaseResult.RESTART
            SimplexBasisRefactor.FAILED -> DualPhaseResult.FAILED
        }
    }

    // Returns the verified small-pivot magnitude for `a = ρ·A_j` on fresh LU factors, or `0.0` when both BTRAN and
    // an independent FTRAN `(B⁻¹A_j)[r]` fall within the BTRAN/cancellation noise floor and either disagree on sign
    // or leading digit or collapse to zero under compensated residual refinement `x_r + ρ·(A_j - B·x)`. Genuine
    // small pivots and non-finite intermediates stay conservative.
    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun verifiedSmallPivotMagnitude(
        column: Int,
        row: Int,
        numerical: LpScalingView,
        pivotRow: IndexedVector,
        pivotRowNorm: Double,
        rowMaxAbs: DoubleArray,
        a: Double,
    ): Double {
        val magnitude = abs(a)
        val btranEntryNoise = dualPivotBtranEntryNoise(pivotRowNorm)
        if (!btranEntryNoise.isFinite()) return Double.POSITIVE_INFINITY
        if (column >= numerical.n) {
            return confirmSmallPivot(numerical, pivotRow, column, row, a, magnitude, btranEntryNoise)
        }
        operations.chargeColumn(column)
        var sumAbs = 0.0
        var touchedCoeffAbs = 0.0
        var terms = 0
        var allBtranNoise = true
        val dropFloor = pivotRowDropFloor
        numerical.forEachInColumn(column) { i, coeff ->
            val rho = pivotRow[i]
            if (rho != 0.0 && (dropFloor == 0.0 || abs(rho) * rowMaxAbs[i] > dropFloor)) {
                val coeffAbs = abs(coeff)
                val product = abs(rho) * coeffAbs
                if (!product.isFinite()) return Double.POSITIVE_INFINITY
                if (abs(rho) > btranEntryNoise) allBtranNoise = false
                sumAbs += product
                touchedCoeffAbs += coeffAbs
                terms++
            }
        }
        if (!sumAbs.isFinite() || !touchedCoeffAbs.isFinite()) return Double.POSITIVE_INFINITY
        if (terms == 0 || sumAbs == 0.0) return magnitude
        if (allBtranNoise) {
            val spikeNoise = btranEntryNoise * touchedCoeffAbs
            return if (!spikeNoise.isFinite()) {
                Double.POSITIVE_INFINITY
            } else {
                confirmSmallPivot(numerical, pivotRow, column, row, a, magnitude, spikeNoise)
            }
        }
        if (terms < 2) return magnitude
        val noiseLimit = dualPivotColumnCancellationNoise(terms, sumAbs)
        return if (!noiseLimit.isFinite()) {
            Double.POSITIVE_INFINITY
        } else {
            confirmSmallPivot(numerical, pivotRow, column, row, a, magnitude, noiseLimit)
        }
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun confirmSmallPivot(
        numerical: LpScalingView,
        pivotRow: IndexedVector,
        column: Int,
        row: Int,
        a: Double,
        magnitude: Double,
        noiseLimit: Double,
    ): Double {
        if (magnitude > noiseLimit) return magnitude
        val spike = operations.spike(column)
        val spikePivot = spike[row]
        if (!spikePivot.isFinite()) return Double.POSITIVE_INFINITY
        val spikeMagnitude = abs(spikePivot)
        if (spikeMagnitude > noiseLimit) return maxOf(magnitude, spikeMagnitude)
        if (spikePivot == 0.0 || (a < 0.0) != (spikePivot < 0.0)) return 0.0
        val scale = maxOf(magnitude, spikeMagnitude)
        if (abs(a - spikePivot) > scale * DUAL_SMALL_PIVOT_CONFIRMATION_TOLERANCE) return 0.0
        val refined = refinedSmallPivot(numerical, pivotRow, column, spike, spikePivot)
        if (!refined.isFinite()) return Double.POSITIVE_INFINITY
        val refinedMagnitude = abs(refined)
        return if (refinedMagnitude <= scale * DUAL_SMALL_PIVOT_CONFIRMATION_TOLERANCE) {
            0.0
        } else {
            maxOf(scale, refinedMagnitude)
        }
    }

    // One step of compensated residual refinement `spike[r] + ρ·(A_j - B·spike)` on fresh LU factors: detects
    // LU backward error `LU = B + E` that fools both BTRAN and FTRAN equally while preserving genuine small pivots.
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun refinedSmallPivot(
        numerical: LpScalingView,
        pivotRow: IndexedVector,
        column: Int,
        spike: IndexedVector,
        spikePivot: Double,
    ): Double {
        val epoch = beginResidualAccumulation()
        var touchedCount = 0
        if (column >= numerical.n) {
            touchedCount = addResidualTerm(epoch, touchedCount, column - numerical.n, 1.0, 0.0)
            if (touchedCount < 0) return Double.NaN
        } else {
            numerical.forEachInColumn(column) { i, coeff ->
                touchedCount = addResidualTerm(epoch, touchedCount, i, coeff, 0.0)
                if (touchedCount < 0) return Double.NaN
            }
        }
        spike.forEachStored { k, xk ->
            val bCol = basicVar[k]
            operations.chargeColumn(bCol)
            if (bCol >= numerical.n) {
                touchedCount = addResidualTerm(epoch, touchedCount, bCol - numerical.n, -xk, 0.0)
                if (touchedCount < 0) return Double.NaN
            } else {
                numerical.forEachInColumn(bCol) { i, bij ->
                    val negBij = -bij
                    val pHi = negBij * xk
                    val pLo = productTail(negBij, xk, pHi)
                    touchedCount = addResidualTerm(epoch, touchedCount, i, pHi, pLo)
                    if (touchedCount < 0) return Double.NaN
                }
            }
        }
        return applyResidualCorrection(pivotRow, touchedCount, spikePivot)
    }

    private fun beginResidualAccumulation(): Int {
        val m = basicVar.size
        if (residualHi.size < m) {
            residualHi = DoubleArray(m)
            residualLo = DoubleArray(m)
            residualEpochs = IntArray(m)
            residualTouched = IntArray(m)
            residualEpoch = 0
        }
        var epoch = residualEpoch + 1
        if (epoch == Int.MAX_VALUE) {
            residualEpochs.fill(0)
            epoch = 1
        }
        residualEpoch = epoch
        return epoch
    }

    @Suppress("ReturnCount")
    private fun addResidualTerm(epoch: Int, touchedCount: Int, row: Int, hi: Double, lo: Double): Int {
        if (!hi.isFinite() || !lo.isFinite()) return -1
        if (residualEpochs[row] != epoch) {
            residualEpochs[row] = epoch
            residualTouched[touchedCount] = row
            residualHi[row] = hi
            residualLo[row] = lo
            return touchedCount + 1
        }
        val s = residualHi[row] + hi
        val e = sumTail(residualHi[row], hi, s)
        val tail = residualLo[row] + lo + e
        if (!s.isFinite() || !tail.isFinite()) return -1
        val normHi = s + tail
        val normLo = sumTail(s, tail, normHi)
        if (!normHi.isFinite() || !normLo.isFinite()) return -1
        residualHi[row] = normHi
        residualLo[row] = normLo
        return touchedCount
    }

    @Suppress("ReturnCount")
    private fun applyResidualCorrection(pivotRow: IndexedVector, touchedCount: Int, spikePivot: Double): Double {
        var corrHi = 0.0
        var corrLo = 0.0
        for (t in 0 until touchedCount) {
            val i = residualTouched[t]
            val rho = pivotRow[i]
            if (rho == 0.0) continue
            val rHi = residualHi[i]
            val rLo = residualLo[i]
            if (rHi == 0.0 && rLo == 0.0) continue
            val pHi = rho * rHi
            val pLo = productTail(rho, rHi, pHi)
            val termLo = pLo + rho * rLo
            if (!pHi.isFinite() || !termLo.isFinite()) return Double.NaN
            val s = corrHi + pHi
            val e = sumTail(corrHi, pHi, s)
            val tail = corrLo + termLo + e
            if (!s.isFinite() || !tail.isFinite()) return Double.NaN
            corrHi = s + tail
            corrLo = sumTail(s, tail, corrHi)
            if (!corrHi.isFinite() || !corrLo.isFinite()) return Double.NaN
        }
        val sum = spikePivot + corrHi
        val sumErr = sumTail(spikePivot, corrHi, sum)
        val refined = sum + (sumErr + corrLo)
        return if (refined.isFinite()) refined else Double.NaN
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun verifySmallPivotRepair(
        model: LpModel,
        numerical: LpScalingView,
        pivotRow: IndexedVector,
        pivotRowNorm: Double,
        rowMaxAbs: DoubleArray,
        r: Int,
        elig: IntArray,
        eligSize: Int,
        worst: Double,
    ): SmallPivotVerification {
        var total = 0.0
        for (i in 0 until eligSize) {
            val col = elig[i]
            val range = artificialBounds.boundRange(model, numerical, col)
            total = if (range >= Double.MAX_VALUE) {
                Double.POSITIVE_INFINITY
            } else {
                total + abs(pivotRowEntries[col]) * range
            }
            if (!total.isFinite()) return SmallPivotVerification.CAN_REPAIR
        }
        val margin = maxOf(recoveryViolationLimit, worst * tolerance)
        if (total >= worst - margin) return SmallPivotVerification.CAN_REPAIR
        for (i in 0 until smallPivotCols.size) {
            if (cancellation()) return SmallPivotVerification.CANCELLED
            if (control.workExhausted()) return SmallPivotVerification.WORK_EXHAUSTED
            val col = smallPivotCols[i]
            val verifiedMagnitude = verifiedSmallPivotMagnitude(
                col, r, numerical, pivotRow, pivotRowNorm, rowMaxAbs, pivotRowEntries[col],
            )
            if (verifiedMagnitude == 0.0) continue
            val range = artificialBounds.boundRange(model, numerical, col)
            if (status[col] == VarStatus.FREE || range >= Double.MAX_VALUE || !verifiedMagnitude.isFinite()) {
                return SmallPivotVerification.CAN_REPAIR
            }
            total += verifiedMagnitude * range
            if (!total.isFinite() || total >= worst - margin) return SmallPivotVerification.CAN_REPAIR
        }
        return SmallPivotVerification.CANNOT_REPAIR
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun verifySmallPivotDualStep(
        numerical: LpScalingView,
        pivotRow: IndexedVector,
        pivotRowNorm: Double,
        rowMaxAbs: DoubleArray,
        r: Int,
        dualStep: Double,
    ): SmallPivotStepVerification {
        var uncertain = false
        for (i in 0 until smallPivotCols.size) {
            if (cancellation()) return SmallPivotStepVerification.CANCELLED
            if (control.workExhausted()) return SmallPivotStepVerification.WORK_EXHAUSTED
            val col = smallPivotCols[i]
            val side = status[col]
            val reduced = reducedPricing.price(numerical, col)
            val oriented = when (side) {
                VarStatus.AT_LOWER -> reduced
                VarStatus.FREE -> -abs(reduced)
                else -> -reduced
            }
            if (!oriented.isFinite()) return SmallPivotStepVerification.BLOCKED
            val rawMagnitude = abs(pivotRowEntries[col])
            if (dualStep <= safeSmallPivotDualStepCeiling(oriented, rawMagnitude)) continue
            val rawCeiling = if (oriented < -tolerance) -1.0 else (oriented + tolerance) / rawMagnitude
            if (dualStep <= rawCeiling) {
                uncertain = true
                continue
            }
            val verifiedMagnitude = verifiedSmallPivotMagnitude(
                col, r, numerical, pivotRow, pivotRowNorm, rowMaxAbs, pivotRowEntries[col],
            )
            if (verifiedMagnitude == 0.0) continue
            if (!verifiedMagnitude.isFinite()) return SmallPivotStepVerification.BLOCKED
            val verifiedCeiling = if (oriented < -tolerance) -1.0 else (oriented + tolerance) / verifiedMagnitude
            if (dualStep > verifiedCeiling) return SmallPivotStepVerification.BLOCKED
            if (dualStep > safeSmallPivotDualStepCeiling(oriented, verifiedMagnitude)) uncertain = true
        }
        return if (uncertain) {
            SmallPivotStepVerification.CLEAR_UNCERTAIN
        } else {
            SmallPivotStepVerification.CLEAR_SAFE
        }
    }

    private fun safeSmallPivotDualStepCeiling(oriented: Double, magnitude: Double): Double = when {
        oriented < -tolerance -> -1.0
        oriented <= tolerance -> 0.0
        else -> (oriented - tolerance) / magnitude
    }

    // Tracks a repairing-direction column skipped because `|a| < tolerance`: its bound span may still
    // cover the leaving violation, and a larger dual step on another entering column can violate its
    // reduced cost.
    @Suppress("LongParameterList")
    private fun recordSmallPivot(
        j: Int,
        model: LpModel,
        numerical: LpScalingView,
        magnitude: Double,
        atLower: Boolean,
        free: Boolean,
        feasibilityOnly: Boolean,
    ): Boolean {
        smallPivotSeen = true
        smallPivotCols.add(j)
        val range = artificialBounds.boundRange(model, numerical, j)
        if (free || range >= Double.MAX_VALUE) {
            smallPivotCapacity = Double.POSITIVE_INFINITY
        } else {
            smallPivotCapacity += magnitude * range
        }
        var valid = true
        if (!feasibilityOnly) {
            progressTrace?.let { it.pricedColumns++ }
            val reduced = reducedPricing.price(numerical, j)
            val oriented = when {
                atLower -> reduced
                free -> -abs(reduced)
                else -> -reduced
            }
            if (!oriented.isFinite() || (reducedPricing.carried && oriented < -tolerance)) {
                valid = false
            } else {
                val ceiling = if (oriented < -tolerance) -1.0 else (oriented + tolerance) / magnitude
                if (ceiling < smallPivotDualStepCeiling) smallPivotDualStepCeiling = ceiling
                val safeCeiling = safeSmallPivotDualStepCeiling(oriented, magnitude)
                if (safeCeiling < smallPivotSafeDualStepCeiling) smallPivotSafeDualStepCeiling = safeCeiling
            }
        }
        return valid
    }

    private fun smallPivotCanRepair(
        model: LpModel,
        numerical: LpScalingView,
        elig: IntArray,
        eligSize: Int,
        worst: Double,
    ): Boolean {
        var total = smallPivotCapacity
        var i = 0
        while (total.isFinite() && i < eligSize) {
            val col = elig[i++]
            val range = artificialBounds.boundRange(model, numerical, col)
            total = if (range >= Double.MAX_VALUE) {
                Double.POSITIVE_INFINITY
            } else {
                total + abs(pivotRowEntries[col]) * range
            }
        }
        val margin = maxOf(recoveryViolationLimit, worst * tolerance)
        return !total.isFinite() || total >= worst - margin
    }

    /*
     * Pick the dual entering variable from the eligible set [elig] (ratios in [ratioBuf], pivot-row
     * coefficients in [pivotRowEntry]). The bound-flipping long step walks the eligible breakpoints in
     * ratio order, flipping each bounded nonbasic whose breakpoint is passed — accumulating `|a_j|·u_j`
     * toward the leaving variable's violation [delta] — until that capacity covers the violation or an
     * unbounded column is reached; that column enters. Harris admits finishing columns below the running
     * scaled bound `max(minimumDelta / |α|, ratio + harrisTolerance / |α|)` and takes the largest pivot.
     * A boxed column whose remaining range cannot finish the step stays flip-only and cannot enter.
     * The chosen step records the flips so the caller can refresh provisional basic values before committing them.
     */
    @Suppress("LongParameterList")
    private fun chooseEntering(
        elig: IntArray,
        eligSize: Int,
        ordered: IntArray,
        theoryCandidates: IntArrayList,
        ratioBuf: DoubleArray,
        pivotRowEntry: DoubleArray,
        delta: Double,
        leavingRow: Int,
        enforced: BooleanArray?,
        model: LpModel,
        numerical: LpScalingView,
        zeroObjective: Boolean,
    ): EnteringChoice = profiled(SimplexProfilePhase.PRICING) {
        var leadingCol = elig[0]
        var leadingRatio = ratioBuf[leadingCol]
        var secondRatio = Double.POSITIVE_INFINITY
        var leadingMag = abs(pivotRowEntry[leadingCol])
        // Every column's relaxed bound is at least its own ratio, so the global minimum across
        // all eligible columns matches the running Harris bound of a ratio-sorted prefix scan.
        var harrisBound = maxOf(minimumDelta / leadingMag, leadingRatio + harrisTolerance / leadingMag)
        for (i in 1 until eligSize) {
            val cand = elig[i]
            val ratio = ratioBuf[cand]
            if (ratio < leadingRatio) {
                secondRatio = leadingRatio
                leadingRatio = ratio
                leadingCol = cand
                leadingMag = abs(pivotRowEntry[cand])
            } else if (ratio < secondRatio) {
                secondRatio = ratio
            }
            if (ratio < harrisBound) {
                val mag = abs(pivotRowEntry[cand])
                val relaxed = maxOf(minimumDelta / mag, ratio + harrisTolerance / mag)
                if (relaxed < harrisBound) harrisBound = relaxed
            }
        }
        val leadingRange = artificialBounds.boundRange(model, numerical, leadingCol)
        val leadingCanFlip =
            eligSize > 1 && leadingRange < Double.MAX_VALUE && leadingMag * leadingRange < delta - tolerance
        if (!leadingCanFlip) {
            val remaining = maxOf(delta, 0.0)
            val best = if (secondRatio > harrisBound) {
                singleHarrisCandidate(leadingCol, leadingMag, leadingRange, remaining, theoryCandidates)
            } else {
                harrisFinishingColumnLinear(
                    elig, eligSize, 0, harrisBound, remaining, theoryCandidates, ratioBuf, pivotRowEntry, model,
                    numerical,
                )
            }
            finalizeEntering(
                best, leadingRatio, 0, theoryCandidates, ratioBuf, leavingRow, enforced, zeroObjective,
            )
        } else {
            chooseBoundFlippingEntering(
                elig, eligSize, ordered, theoryCandidates, ratioBuf, pivotRowEntry, delta, leavingRow, enforced, model,
                numerical, zeroObjective,
            )
        }
    }

    private fun singleHarrisCandidate(
        column: Int,
        magnitude: Double,
        range: Double,
        remaining: Double,
        theoryCandidates: IntArrayList,
    ): Int {
        theoryCandidates.clear()
        val canFinish = range == Double.MAX_VALUE || magnitude * range >= remaining - tolerance
        if (!canFinish) return -1
        if (magnitude >= theoryPivotFloor) theoryCandidates.add(column)
        return column
    }

    // Linear-time Harris scan from `from`: tie-breaking prefers smaller ratio and then earlier
    // position in `elig`, matching a stable ratio-sorted prefix scan when equal ratios stay ordered.
    @Suppress("LongParameterList")
    private fun harrisFinishingColumnLinear(
        elig: IntArray,
        eligSize: Int,
        from: Int,
        harrisBound: Double,
        remaining: Double,
        theoryCandidates: IntArrayList,
        ratioBuf: DoubleArray,
        pivotRowEntry: DoubleArray,
        model: LpModel,
        numerical: LpScalingView,
    ): Int {
        var best = -1
        var bestMag = -1.0
        var bestRatio = Double.POSITIVE_INFINITY
        theoryCandidates.clear()
        for (k in from until eligSize) {
            val cand = elig[k]
            val ratio = ratioBuf[cand]
            if (ratio > harrisBound) continue
            val mag = abs(pivotRowEntry[cand])
            val candRange = artificialBounds.boundRange(model, numerical, cand)
            val canFinish = candRange == Double.MAX_VALUE || mag * candRange >= remaining - tolerance
            if (canFinish) {
                if (mag > bestMag || (mag == bestMag && ratio < bestRatio)) {
                    bestMag = mag
                    bestRatio = ratio
                    best = cand
                }
                if (mag >= theoryPivotFloor) theoryCandidates.add(cand)
            }
        }
        return best
    }

    // Linear-time stable 3-way partition bound-flipping ratio test: locates the breakpoint without sorting
    // the full eligible set while preserving relative eligibility order within every equal-ratio tie group.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun chooseBoundFlippingEntering(
        elig: IntArray,
        size: Int,
        ordered: IntArray,
        theoryCandidates: IntArrayList,
        ratioBuf: DoubleArray,
        pivotRowEntry: DoubleArray,
        delta: Double,
        leavingRow: Int,
        enforced: BooleanArray?,
        model: LpModel,
        numerical: LpScalingView,
        zeroObjective: Boolean,
    ): EnteringChoice {
        val target = delta - tolerance
        val greaterScratch = pricingScratch
        fun finish(from: Int, remaining: Double, ratio: Double = ratioBuf[elig[from]]): EnteringChoice =
            finishBoundFlipping(
                elig, size, from, remaining, ratio, theoryCandidates,
                ratioBuf, pivotRowEntry, leavingRow, enforced, model, numerical, zeroObjective,
            )
        var lo = 0
        var hi = size
        var acc = 0.0
        var slowSplits = 0
        while (hi - lo > DUAL_BFRT_PARTITION_CUTOFF) {
            val span = hi - lo
            val pivot = chooseRatioPivot(elig, ratioBuf, lo, hi, slowSplits)
            var nL = 0
            var nE = 0
            var nG = 0
            var capLess = 0.0
            var capEqual = 0.0
            var unboundedLess = false
            var unboundedEqual = false
            for (i in lo until hi) {
                val col = elig[i]
                val ratio = ratioBuf[col]
                when {
                    ratio < pivot -> {
                        elig[lo + nL] = col
                        nL++
                        if (!unboundedLess && acc + capLess < target) {
                            val range = artificialBounds.boundRange(model, numerical, col)
                            if (range >= Double.MAX_VALUE) {
                                unboundedLess = true
                            } else {
                                capLess += abs(pivotRowEntry[col]) * range
                            }
                        }
                    }

                    ratio == pivot -> {
                        ordered[nE++] = col
                        if (!unboundedEqual && !unboundedLess && acc + capLess + capEqual < target) {
                            val range = artificialBounds.boundRange(model, numerical, col)
                            if (range >= Double.MAX_VALUE) {
                                unboundedEqual = true
                            } else {
                                capEqual += abs(pivotRowEntry[col]) * range
                            }
                        }
                    }

                    else -> greaterScratch[nG++] = col
                }
            }
            val equalStart = lo + nL
            val greaterStart = equalStart + nE
            ordered.copyInto(elig, equalStart, 0, nE)
            greaterScratch.copyInto(elig, greaterStart, 0, nG)

            if (nL > 0 && (unboundedLess || acc + capLess >= target)) {
                slowSplits = if (nL > span - span / DUAL_BFRT_MIN_SHRINK_DIVISOR) slowSplits + 1 else 0
                hi = equalStart
                continue
            }
            acc += capLess
            if (unboundedEqual || acc + capEqual >= target || greaterStart == size) {
                for (idx in equalStart until greaterStart) {
                    val col = elig[idx]
                    val range = artificialBounds.boundRange(model, numerical, col)
                    val cap = abs(pivotRowEntry[col]) * range
                    val last = idx == size - 1
                    if (!last && range < Double.MAX_VALUE && acc + cap < target) {
                        acc += cap
                    } else {
                        return finish(idx, delta - acc)
                    }
                }
                lo = greaterStart
                if (lo >= hi) {
                    if (hi == size) return finish(size - 1, delta - acc)
                    hi = size
                }
                slowSplits = 0
                continue
            }
            acc += capEqual
            lo = greaterStart
            if (lo >= hi) {
                if (hi == size) return finish(size - 1, delta - acc)
                hi = size
                slowSplits = 0
                continue
            }
            slowSplits = if (nG > span - span / DUAL_BFRT_MIN_SHRINK_DIVISOR) slowSplits + 1 else 0
        }
        // Stable insertion sort of the small active slice [lo, hi).
        for (i in lo + 1 until hi) {
            val col = elig[i]
            val ratio = ratioBuf[col]
            var j = i - 1
            while (j >= lo && ratioBuf[elig[j]] > ratio) {
                elig[j + 1] = elig[j]
                j--
            }
            elig[j + 1] = col
        }
        for (idx in lo until hi) {
            val col = elig[idx]
            val range = artificialBounds.boundRange(model, numerical, col)
            val cap = abs(pivotRowEntry[col]) * range
            val last = idx == size - 1
            if (!last && range < Double.MAX_VALUE && acc + cap < target) {
                acc += cap
            } else {
                return finish(idx, delta - acc)
            }
        }
        if (hi < size) {
            var minRatio = ratioBuf[elig[hi]]
            for (k in hi + 1 until size) {
                val r = ratioBuf[elig[k]]
                if (r < minRatio) minRatio = r
            }
            return finish(hi, delta - acc, minRatio)
        }
        return finish(size - 1, delta - acc)
    }

    private fun chooseRatioPivot(
        elig: IntArray,
        ratioBuf: DoubleArray,
        lo: Int,
        hi: Int,
        slowSplits: Int,
    ): Double {
        val span = hi - lo
        if (slowSplits >= DUAL_BFRT_SLOW_SPLIT_LIMIT) {
            val step = ((slowSplits.toLong() * GOLDEN_GAMMA) ushr 33).toInt()
            return ratioBuf[elig[lo + (step % span)]]
        }
        val a = ratioBuf[elig[lo]]
        val b = ratioBuf[elig[lo + (span ushr 1)]]
        val c = ratioBuf[elig[hi - 1]]
        return when {
            a <= b -> when {
                b <= c -> b
                a <= c -> c
                else -> a
            }

            a <= c -> a
            b <= c -> c
            else -> b
        }
    }

    @Suppress("LongParameterList")
    private fun finishBoundFlipping(
        elig: IntArray,
        eligSize: Int,
        from: Int,
        remaining: Double,
        breakpointRatio: Double,
        theoryCandidates: IntArrayList,
        ratioBuf: DoubleArray,
        pivotRowEntry: DoubleArray,
        leavingRow: Int,
        enforced: BooleanArray?,
        model: LpModel,
        numerical: LpScalingView,
        zeroObjective: Boolean,
    ): EnteringChoice {
        var harrisBound = Double.POSITIVE_INFINITY
        for (k in from until eligSize) {
            val cand = elig[k]
            val ratio = ratioBuf[cand]
            if (ratio < harrisBound) {
                val mag = abs(pivotRowEntry[cand])
                val relaxed = maxOf(minimumDelta / mag, ratio + harrisTolerance / mag)
                if (relaxed < harrisBound) harrisBound = relaxed
            }
        }
        val best = harrisFinishingColumnLinear(
            elig, eligSize, from, harrisBound, maxOf(remaining, 0.0), theoryCandidates, ratioBuf, pivotRowEntry, model,
            numerical,
        )
        return finalizeEntering(
            best, breakpointRatio, from, theoryCandidates, ratioBuf, leavingRow, enforced, zeroObjective,
        )
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun finalizeEntering(
        best: Int,
        breakpointRatio: Double,
        flipCount: Int,
        theoryCandidates: IntArrayList,
        ratioBuf: DoubleArray,
        leavingRow: Int,
        enforced: BooleanArray?,
        zeroObjective: Boolean,
    ): EnteringChoice {
        if (best == -1) return EnteringChoice.Selected(null)
        val selected = if (zeroObjective) {
            when (val theory = chooseTheoryEntering(theoryCandidates, leavingRow, enforced)) {
                EnteringChoice.ResourceStopped -> return theory
                is EnteringChoice.Selected -> theory.column ?: best
            }
        } else {
            best
        }
        return EnteringChoice.Selected(
            selected, flipCount, ministep = ratioBuf[selected] > maxOf(0.0, breakpointRatio) + harrisTolerance,
        )
    }

    private fun flipPassedBreakpoints(elig: IntArray, flipCount: Int) {
        val updateState = colStateReady
        for (f in 0 until flipCount) {
            val flipped = elig[f]
            if (status[flipped] == VarStatus.AT_LOWER) {
                status[flipped] = VarStatus.AT_UPPER
                if (updateState) setColumnState(flipped, COL_AT_UPPER)
            } else {
                status[flipped] = VarStatus.AT_LOWER
                if (updateState) setColumnState(flipped, COL_AT_LOWER)
            }
        }
    }

    // Prefers fewer disturbed non-free basics, then source-column sparsity and seeded ties. Selects no column when
    // there is no candidate to sample or a sample declines, which leaves the Harris choice.
    private fun chooseTheoryEntering(
        candidates: IntArrayList,
        leavingRow: Int,
        enforced: BooleanArray?,
    ): EnteringChoice {
        observations.lastTheoryPricingAttempts++
        if (candidates.isEmpty()) {
            observations.lastTheoryPricingDeclines++
            return EnteringChoice.Selected(null)
        }
        addTheoryPricingWork(candidateOrderingWork(candidates.size))
        if (pricingResourceStopped()) return EnteringChoice.ResourceStopped
        val order = argsortBy(candidates.size, pricingOrder, pricingScratch) { a, b ->
            val left = candidates[a]
            val right = candidates[b]
            val sparsity = operations.columnNnz(left).compareTo(operations.columnNnz(right))
            if (sparsity != 0) sparsity else theoryTieRank(left).compareTo(theoryTieRank(right))
        }
        var best = -1
        var bestSupport = Int.MAX_VALUE
        var bestNnz = Int.MAX_VALUE
        var bestTie = Long.MAX_VALUE
        val samples = minOf(tuning.theorySampleLimit, candidates.size)
        for (position in 0 until samples) {
            if (pricingResourceStopped()) return EnteringChoice.ResourceStopped
            val candidate = candidates[order[position]]
            val support = operations.sampleBoundSupport(candidate, leavingRow, enforced)
            when (support) {
                TheoryProbe.ArithmeticDeclined -> {
                    observations.lastTheoryPricingDeclines++
                    return EnteringChoice.Selected(null)
                }

                TheoryProbe.ResourceStopped -> return EnteringChoice.ResourceStopped

                is TheoryProbe.Success -> {
                    val nnz = operations.columnNnz(candidate)
                    val tie = theoryTieRank(candidate)
                    if (support.nonFreeBasics < bestSupport ||
                        (support.nonFreeBasics == bestSupport && nnz < bestNnz) ||
                        (support.nonFreeBasics == bestSupport && nnz == bestNnz && tie < bestTie)
                    ) {
                        best = candidate
                        bestSupport = support.nonFreeBasics
                        bestNnz = nnz
                        bestTie = tie
                    }
                }
            }
        }
        if (best == -1) {
            observations.lastTheoryPricingDeclines++
            return EnteringChoice.Selected(null)
        }
        observations.lastTheoryPricingSelections++
        observations.lastTheorySelectedColumn = best
        return EnteringChoice.Selected(best)
    }

    private fun addTheoryPricingWork(amount: Long) {
        work.add(amount)
        observations.lastTheoryPricingWorkOps += amount
    }

    private fun pricingResourceStopped(): Boolean = control.pricingResourceStopped()

    private fun candidateOrderingWork(size: Int): Long {
        var levels = 0
        var remaining = size - 1
        while (remaining > 0) {
            remaining = remaining ushr 1
            levels++
        }
        return size.toLong() * maxOf(levels, 1)
    }

    // SplitMix64 finalizer: G. L. Steele, D. Lea and C. H. Flood, "Fast splittable pseudorandom number
    // generators", OOPSLA 2014, https://doi.org/10.1145/2660193.2660195.
    private fun theoryTieRank(column: Int): Long {
        var value = pricing.tieSeed + GOLDEN_GAMMA * (column.toLong() + 1L)
        value = (value xor (value ushr 30)) * MIX_MULTIPLIER_1
        value = (value xor (value ushr 27)) * MIX_MULTIPLIER_2
        return value xor (value ushr 31)
    }

    private companion object {
        const val DENSE_PIVOT_ROW: Int = -1
        const val COL_BLOCKED: Byte = 0
        const val COL_AT_LOWER: Byte = 1
        const val COL_AT_UPPER: Byte = 2
        const val COL_FREE: Byte = 3
        const val SIGN_BIT_SHIFT: Int = 63
        const val GOLDEN_GAMMA: Long = -7046029254386353131L
        const val MIX_MULTIPLIER_1: Long = -4658895280553007687L
        const val MIX_MULTIPLIER_2: Long = -7723592293110705685L
    }
}

internal enum class DualPhaseResult {
    OPTIMAL,
    RESTART,
    PRIMAL_HANDOFF,
    STALLED_PRIMAL_HANDOFF,
    STOPPED,
    INFEASIBLE,
    NUMERICAL_FAILURE,
    FAILED,
}

private sealed interface EnteringChoice {
    data class Selected(val column: Int?, val flipCount: Int = 0, val ministep: Boolean = false) : EnteringChoice

    data object ResourceStopped : EnteringChoice
}

private enum class SmallPivotVerification {
    CAN_REPAIR,
    CANNOT_REPAIR,
    CANCELLED,
    WORK_EXHAUSTED,
}

private enum class SmallPivotStepVerification {
    BLOCKED,
    CLEAR_SAFE,
    CLEAR_UNCERTAIN,
    CANCELLED,
    WORK_EXHAUSTED,
}
