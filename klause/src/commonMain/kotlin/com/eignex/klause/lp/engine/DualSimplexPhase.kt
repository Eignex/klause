package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.SparseSlices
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
    private var smallFeasibilityPivot = false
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
        rowPtr: IntArray,
        rowCols: IntArray,
        rowVals: DoubleArray,
        cachedValues: Boolean,
        zeroObjective: Boolean,
        feasibilityOnly: Boolean,
    ): DualPhaseResult {
        infeasibleRow = -1
        publishStoppedBound = false
        betaCurrent = false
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
        val elig = eligibleColumns
        val eligOrdered = eligibleOrdered // scratch for the ratio-ordered permutation of `elig`
        val theoryCandidates = theoryColumns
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

            val dualStallThreshold = maxOf(tuning.dualStallThreshold, 2 * model.m)
            val dualEpochLimit = tuning.dualStallEpochFactor.toLong() * dualStallThreshold.toLong()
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
            epoch++
            val touchedCount = formPivotRow(epoch, pivotRow, rowPtr, rowCols, rowVals)
            if (!collectEligibleEntering(model, numerical, touchedCount, belowLower, enforced, feasibilityOnly)) {
                if (!reducedPricing.carried) return DualPhaseResult.NUMERICAL_FAILURE
                reducedPricing.clear()
                progress.dualIterations--
                continue
            }
            val entering = if (elig.isEmpty()) {
                EnteringChoice.Selected(null)
            } else {
                chooseEntering(
                    elig,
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
                    when (operations.recoverNumerically()) {
                        SimplexBasisRefactor.UNCHANGED -> Unit
                        SimplexBasisRefactor.BASIS_CHANGED -> return DualPhaseResult.RESTART
                        SimplexBasisRefactor.FAILED -> return DualPhaseResult.FAILED
                    }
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
                        ) continue
                        return DualPhaseResult.PRIMAL_HANDOFF
                    }
                    artificialBounds.drop(model, finiteLower, finiteUpper)
                    reducedPricing.clear()
                    progress.dualIterations--
                    continue
                }
                // A coefficient can be unsafe to pivot on yet still repair the violation.
                if (smallFeasibilityPivot) return DualPhaseResult.NUMERICAL_FAILURE
                infeasibleRow = r
                return DualPhaseResult.INFEASIBLE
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
                operations.flipDelta(elig, choice.flipCount)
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
                reducedPricing.advance(pivotRow, pivotRowNorm, epoch, touchedCount, q, leaving, spikePivot)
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
            val dualStep = maxOf(0.0, ratioBuf[q])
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
        elig: IntArrayList,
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
     * ρ·A_j for every column ρ reaches, accumulated over the rows ρ stores, into [pivotRowEntries]; returns how
     * many columns it reached, listed in [touchedColumns]. Costs those rows' entries instead of nnz(A), which is
     * the whole point of ρ staying sparse. A column ρ misses has ρ·A_j = 0 exactly, so the eligibility pass loses
     * no candidate by skipping it. Reached columns are stamped with [epoch] rather than cleared: zeroing
     * [pivotRowEntries] between iterations would reintroduce the pass over every column this removes.
     */
    private fun formPivotRow(
        epoch: Int,
        pivotRow: IndexedVector,
        rowPtr: IntArray,
        rowCols: IntArray,
        rowVals: DoubleArray,
    ): Int = profiled(SimplexProfilePhase.PRICING) {
        var touchedCount = 0
        pivotRow.forEachStored { i, rhoI ->
            val from = rowPtr[i]
            val length = rowPtr[i + 1] - from
            work.add(length)
            observations.dualPivotRowEntries += length
            touchedCount = SparseSlices.scatterAxpyUnchecked(
                rhoI, rowCols, from, rowVals, from, length,
                pivotRowEntries, columnEpochs, epoch, touchedColumns, 0, touchedCount,
            )
        }
        return@profiled touchedCount
    }

    // Eligibility is the sign rule that keeps reduced costs feasible as the leaving variable moves to its bound.
    @Suppress("ReturnCount")
    private fun collectEligibleEntering(
        model: LpModel,
        numerical: LpScalingView,
        touchedCount: Int,
        belowLower: Boolean,
        enforced: BooleanArray?,
        feasibilityOnly: Boolean,
    ): Boolean = profiled(SimplexProfilePhase.PRICING) {
        eligibleColumns.clear()
        smallFeasibilityPivot = false
        for (t in 0 until touchedCount) {
            val j = touchedColumns[t]
            if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
            // An unenforced row's slack never enters — it is conceptually basic forever (and the
            // reconciliation above seats it, so a nonbasic one cannot appear mid-loop).
            if (enforced != null && j >= model.n && !enforced[j - model.n]) continue
            val a = pivotRowEntries[j]
            if (!a.isFinite()) return@profiled false
            val magnitude = abs(a)
            if (magnitude == 0.0 || (!feasibilityOnly && magnitude < tolerance)) continue
            val atLower = status[j] == VarStatus.AT_LOWER
            val eligible = if (status[j] == VarStatus.FREE) {
                true
            } else if (belowLower) {
                (atLower && a < 0) || (!atLower && a > 0)
            } else {
                (atLower && a > 0) || (!atLower && a < 0)
            }
            if (!eligible) continue
            if (magnitude < tolerance) {
                smallFeasibilityPivot = true
                continue
            }
            progressTrace?.let { it.pricedColumns++ }
            val reduced = if (feasibilityOnly) 0.0 else reducedPricing.price(numerical, j)
            val ratio = orientedRatio(status[j], reduced, magnitude)
            if (!reduced.isFinite() || !ratio.isFinite() ||
                (reducedPricing.carried && !status[j].allowsReducedCost(reduced, tolerance))
            ) {
                return@profiled false
            }
            enteringRatios[j] = ratio
            eligibleColumns.add(j)
        }
        true
    }

    private fun orientedRatio(side: VarStatus, reduced: Double, magnitude: Double): Double {
        val oriented = when (side) {
            VarStatus.AT_LOWER -> reduced
            VarStatus.AT_UPPER -> -reduced
            else -> -abs(reduced)
        }
        return when {
            oriented > 0.0 -> oriented / magnitude
            oriented < -harrisTolerance -> oriented / magnitude
            else -> 0.0
        }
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
        elig: IntArrayList,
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
        for (i in 1 until elig.size) {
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
            elig.size > 1 && leadingRange < Double.MAX_VALUE && leadingMag * leadingRange < delta - tolerance
        if (!leadingCanFlip) {
            val remaining = maxOf(delta, 0.0)
            val best = if (secondRatio > harrisBound) {
                singleHarrisCandidate(leadingCol, leadingMag, leadingRange, remaining, theoryCandidates)
            } else {
                harrisFinishingColumnLinear(
                    elig, harrisBound, remaining, theoryCandidates, ratioBuf, pivotRowEntry, model, numerical,
                )
            }
            finalizeEntering(
                best, leadingRatio, 0, theoryCandidates, ratioBuf, leavingRow, enforced, zeroObjective,
            )
        } else {
            chooseBoundFlippingEntering(
                elig, ordered, theoryCandidates, ratioBuf, pivotRowEntry, delta, leavingRow, enforced, model,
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

    // Linear-time Harris scan matching [harrisFinishingColumn] from index 0: tie-breaking prefers
    // smaller ratio and then earlier eligibility position, matching the stable ratio sort.
    @Suppress("LongParameterList")
    private fun harrisFinishingColumnLinear(
        elig: IntArrayList,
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
        for (k in 0 until elig.size) {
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

    @Suppress("LongParameterList")
    private fun chooseBoundFlippingEntering(
        elig: IntArrayList,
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
        sortByRatio(elig, ordered, ratioBuf)
        var acc = 0.0
        var flipCount = 0
        for (idx in 0 until elig.size) {
            val j = elig[idx]
            val range = artificialBounds.boundRange(model, numerical, j)
            val cap = abs(pivotRowEntry[j]) * range
            val last = idx == elig.size - 1
            if (!last && range < Double.MAX_VALUE && acc + cap < delta - tolerance) {
                acc += cap
                flipCount++
            } else {
                val remaining = maxOf(delta - acc, 0.0)
                val best = harrisFinishingColumn(
                    elig, idx, remaining, theoryCandidates, ratioBuf, pivotRowEntry, model, numerical,
                )
                return finalizeEntering(
                    best, ratioBuf[j], flipCount, theoryCandidates, ratioBuf, leavingRow, enforced, zeroObjective,
                )
            }
        }
        return EnteringChoice.Selected(null) // defensive: the loop handles the last element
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

    // Stable, so ratio ties keep their eligibility order.
    private fun sortByRatio(elig: IntArrayList, ordered: IntArray, ratioBuf: DoubleArray) {
        val order = argsortBy(elig.size, pricingOrder, pricingScratch) { a, b ->
            ratioBuf[elig[a]].compareTo(ratioBuf[elig[b]])
        }
        for (position in 0 until elig.size) ordered[position] = elig[order[position]]
        for (position in 0 until elig.size) elig[position] = ordered[position]
    }

    // The largest-pivot column from `from` on that can finish the `remaining` step within the Harris bound, or -1;
    // every finishing column with a usable pivot is listed in `theoryCandidates`.
    @Suppress("LongParameterList")
    private fun harrisFinishingColumn(
        elig: IntArrayList,
        from: Int,
        remaining: Double,
        theoryCandidates: IntArrayList,
        ratioBuf: DoubleArray,
        pivotRowEntry: DoubleArray,
        model: LpModel,
        numerical: LpScalingView,
    ): Int {
        var harrisBound = Double.POSITIVE_INFINITY
        var best = -1
        var bestMag = -1.0
        theoryCandidates.clear()
        var k = from
        while (k < elig.size && ratioBuf[elig[k]] <= harrisBound) {
            val cand = elig[k]
            val mag = abs(pivotRowEntry[cand])
            val candRange = artificialBounds.boundRange(model, numerical, cand)
            val canFinish = candRange == Double.MAX_VALUE || mag * candRange >= remaining - tolerance
            val relaxed = maxOf(minimumDelta / mag, ratioBuf[cand] + harrisTolerance / mag)
            harrisBound = minOf(harrisBound, relaxed)
            if (canFinish) {
                if (mag > bestMag) {
                    bestMag = mag
                    best = cand
                }
                if (mag >= theoryPivotFloor) theoryCandidates.add(cand)
            }
            k++
        }
        return best
    }

    private fun flipPassedBreakpoints(elig: IntArrayList, flipCount: Int) {
        for (f in 0 until flipCount) {
            val flipped = elig[f]
            status[flipped] = if (status[flipped] == VarStatus.AT_LOWER) VarStatus.AT_UPPER else VarStatus.AT_LOWER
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
