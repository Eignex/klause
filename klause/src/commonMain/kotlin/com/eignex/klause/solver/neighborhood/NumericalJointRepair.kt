package com.eignex.klause.solver.neighborhood

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.linear.BooleanColumnModel
import com.eignex.klause.bnb.linear.NumericalDiveDirection
import com.eignex.klause.bnb.linear.NumericalLinearModel
import com.eignex.klause.bnb.linear.NumericalLinearSearch
import com.eignex.klause.bnb.linear.NumericalRepairExit
import com.eignex.klause.bnb.linear.NumericalRepairStep
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import kotlin.math.abs
import kotlin.math.round

internal class NumericalRepairValidation(
    val accept: (Sample, ExecutionControl) -> Boolean,
    val leafToleranceModel: ((ExecutionControl) -> LeafToleranceModel?)?,
)

internal class NumericalJointRepair(
    private val model: Problem,
    private val objective: LinearObjective,
    private val params: TheoryParams,
    private val accept: (Sample, ExecutionControl) -> Boolean,
    maximumSliceInstructions: Long = COMPANION_SLICE_WORK,
    private val leafToleranceModel: ((ExecutionControl) -> LeafToleranceModel?)? = null,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val external: () -> Sample?,
) {
    private enum class FirstWitnessDive(val rens: Boolean, val direction: NumericalDiveDirection) {
        RENS_NEAREST(rens = true, direction = NumericalDiveDirection.NEAREST),
        UNPINNED_UP(rens = false, direction = NumericalDiveDirection.UP),
        UNPINNED_NEAREST(rens = false, direction = NumericalDiveDirection.NEAREST),
        UNPINNED_DOWN(rens = false, direction = NumericalDiveDirection.DOWN),
        RENS_UP(rens = true, direction = NumericalDiveDirection.UP),
    }

    private class BandAttempt(val pose: Sample) {
        var pins: Sample? = null
        var condition: SourceCondition? = null
    }

    private class BandModel(val leaf: LeafToleranceModel, val search: NumericalLinearSearch)

    private val lifetime = params.cancellation or params.timeout

    // The neighborhood driver reserves one instruction to settle the step.
    private val maximumQueryWork = (minOf(
        COMPANION_SLICE_WORK, maximumSliceInstructions, params.maxInstructions ?: Long.MAX_VALUE,
    ) - 1L).coerceAtLeast(0L) * LP_WORK_PER_NODE
    private val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit).also {
        it.grant(it.remainingWork)
    }
    private val state = OpenTheorySolveState(params)
    private val solveContext = LpSolveContext.forProblem(model, numerical = true, tuning = lpTuning.engine)
    private val integralityTolerance = lpIntegralityTolerance(solveContext.feasibilityTolerance)
    private val budget = SourceLpBudget(params.sourceLpOperations, solveContext = { solveContext },
        onWork = state.smt::observeSourceLp, funding = funding, lpTuning = lpTuning)
    private var selection: JointRepairNeighborhood? = null
    private var search: NumericalLinearSearch? = null
    private var root: SourceCondition? = null
    private var rootCenter: List<BigFraction>? = null
    private var rootRelaxation: DoubleArray? = null
    private var rootHasFractional = false
    private var nextDiveIndex = 0
    private var activeDive: FirstWitnessDive? = null
    private var proposal: ExactNeighborhoodCondition? = null
    private var proposalDirection = NumericalDiveDirection.NEAREST
    private var isDiveProposal = false
    private var proposalNodes = 0
    private var proposalBacktracks = 0
    private val integerCount = model.numIntVars + model.numBoolVars
    private var columnBuilder: BooleanColumnModel.Builder? = null
    private var columnModel: BooleanColumnModel? = null
    private val realCount: Int get() = columnModel?.problem?.numRealVars ?: model.numRealVars
    private var stalledCaptures = 0
    private val diveNodeLimit =
        minOf(maxOf(REPAIR_DIVE_MIN_NODES, integerCount + REPAIR_DIVE_NODE_SLACK), REPAIR_DIVE_MAX_NODES)
    private var band: BandAttempt? = null
    private var bandLeaf: LeafToleranceModel? = null
    private var bandModel: BandModel? = null
    private var bandsUnavailable = false
    private val frontier = ArrayDeque<SourceCondition>()
    private var declined = false
    private var preIncumbentFailedProposals = 0
    private var guidedIntegers = 0L
    private var proposals = 0L
    private var sourceChecks = 0L
    private var accepted = 0L
    private var toleranceAttempts = 0L
    private var lpInfeasible = 0L
    private var lpStopped = 0L
    private var prepareDeclined = 0L
    private var branches = 0L
    private var integralProposals = 0L
    private var sampleDeclined = 0L
    private var cutoffDominated = 0L
    private var diveProposals = 0L
    private var diveAborted = 0L
    private var toleranceCaptureFailed = 0L
    private var tolerancePinFailed = 0L
    private var toleranceLpInfeasible = 0L
    private var toleranceLpStopped = 0L
    private var toleranceRestoreFailed = 0L
    private var toleranceSourceRejected = 0L
    val exhausted: Boolean get() = maximumQueryWork == 0L || declined || funding.exhausted || budget.operationDenied ||
        params.sourceLpOperations == 0
    private val work: Long get() = funding.spent / LP_WORK_PER_NODE + (selection?.visitedEntries ?: 0L)

    fun neighborhood(adaptive: Boolean): ExactNeighborhood = ExactNeighborhood(
        boolCount = 0,
        centers = List(integerCount) { BigFraction.ZERO },
        completion = ExactNeighborhoodCompletion { _, _ -> error("joint repair requires a live work grant") },
        objective = objective,
        coordinateValues = ::integers,
        adaptive = adaptive,
        seed = params.randomSeed,
        nodeBudget = params.nodeBudget?.allowance,
        maximumMoves = params.maxFlips,
        maximumInstructions = params.maxInstructions ?: Long.MAX_VALUE,
        maximumImprovementMoves = if (adaptive) params.alnsIterations.toLong() else null,
        nativeWork = { work },
        completionStats = ::stats,
        onClose = {
            try {
                bandModel?.search?.close()
            } finally {
                search?.close()
            }
        },
        prepareCenterWithinWork = ::prepare,
        rootCoordinateValue = { rootCenter?.get(it) },
        completionExhausted = { exhausted },
        centerPreparationPending = { !exhausted && rootCenter == null },
        continuePausedCompletion = { true },
        completeWithinWork = ::complete,
        proposal = ExactNeighborhoodProposal { centers, bools, count, round, radius, cutoff ->
            val shared = external()?.let { it to objective.evaluateExact(it) }
                ?.takeIf { (_, value) -> cutoff == null || value < cutoff }
            if (cutoff == null && shared == null && round > 0L && rootHasFractional) {
                nextFirstWitnessDive(bools)?.let { return@ExactNeighborhoodProposal it }
            }
            activeDive = null
            requireNotNull(selection).propose(
                shared?.first?.let(::integers) ?: centers, bools, count,
                if (shared != null && round == 0L) 1L else round, radius, shared?.second ?: cutoff,
            )
        },
    )

    // Booleans follow the integers as 0/1 values.
    private fun integers(sample: Sample): List<BigFraction> = List(integerCount) {
        if (it < model.numIntVars) BigFraction.of(sample.exactIntValue(it), BIG_ONE)
        else if (sample.boolValue(it - model.numIntVars)) BigFraction.ONE else BigFraction.ZERO
    }

    private fun lowerBound(id: Int): Long? =
        if (id >= model.numIntVars) 0L else model.intBounds.takeIf { it.hasLower(id) }?.lower(id)

    private fun upperBound(id: Int): Long? =
        if (id >= model.numIntVars) 1L else model.intBounds.takeIf { it.hasUpper(id) }?.upper(id)

    private fun nearestInteger(value: Double, id: Int): BigFraction {
        var nearest = round(value).toLong()
        lowerBound(id)?.let { nearest = maxOf(nearest, it) }
        upperBound(id)?.let { nearest = minOf(nearest, it) }
        return BigFraction.ofLong(nearest)
    }

    private fun prepare(slice: ExecutionControl, allowance: () -> Long): Boolean {
        val captureWork = quantum(allowance())
        if (slice() || captureWork == 0L) return false
        if (search == null) {
            val captured = funding.withinWorkAllowance(captureWork) { capture(slice, captureWork < maximumQueryWork) }
            if (!captured) return false
        }
        val offered = external()
        if (offered != null) {
            rootCenter = integers(offered)
            return true
        }
        val rootWork = quantum(allowance())
        if (slice() || rootWork == 0L) return false
        val owner = requireNotNull(search)
        val result = funding.withinWorkAllowance(rootWork) {
            owner.repairPoint(requireNotNull(root), lifetime, slice, rootWork, rootWork < maximumQueryWork)
        }
        if (result == NumericalRepairStep.Paused) return false
        if (lifetime()) return false
        val point = (result as? NumericalRepairStep.RelaxedPoint)?.point
        rootRelaxation = point
        rootHasFractional = point != null && (0 until integerCount).any { id ->
            val value = point[realCount + id]
            value.isFinite() && abs(value - round(value)) > integralityTolerance
        }
        val guidance = buildMap {
            for (id in 0 until integerCount) {
                point?.get(realCount + id)?.takeIf(Double::isFinite)?.let {
                    put(SourceCoordinate(SourceCoordinate.Kind.Integer, id), it)
                }
            }
        }
        guidedIntegers = guidance.size.toLong()
        requireNotNull(selection).guide(guidance)
        rootCenter = List(integerCount) { id ->
            nearestInteger(point?.get(realCount + id)?.takeIf(Double::isFinite) ?: 0.0, id)
        }
        return true
    }

    private fun captureProgress(): Int = (columnBuilder?.statedFactors ?: 0) +
        (if (columnModel == null) 0 else 1) + if (selection == null) 0 else 1

    private fun capture(slice: ExecutionControl, largerOfferPossible: Boolean): Boolean {
        val capture = spending(lifetime or slice)
        val progress = captureProgress()
        if (columnBuilder == null && BooleanColumnModel.isNeeded(model)) {
            columnBuilder = BooleanColumnModel.Builder(model, objective, funding, bnbTuning)
        }
        if (columnModel == null) columnModel = columnBuilder?.advance(capture)
        val columns = columnModel
        if (selection == null && (columnBuilder == null || columns != null)) {
            selection = if (columns == null) JointRepairNeighborhood.prepare(model, capture)
            else JointRepairNeighborhood.prepare(columns, integerCount, capture)
        }
        val numerical = if (selection == null) null else
            NumericalLinearModel.capture(columns?.problem ?: model, columns?.objective ?: objective, funding, capture,
                rangedIndicators = true, columnModel = columns)
        if (numerical == null) {
            val advanced = captureProgress() > progress
            stalledCaptures = if (advanced) 0 else stalledCaptures + 1
            // The remaining stages restart with each slice, so one that outlasts several slices never completes.
            declined = funding.exhausted || (slice() && stalledCaptures >= REPAIR_MAX_STALLED_CAPTURES) ||
                (!slice() && (!funding.paused || (!largerOfferPossible && !advanced)))
            return false
        }
        root = numerical.context.scope.condition
        search = newSearch(numerical, columns)
        return true
    }

    private fun complete(condition: ExactNeighborhoodCondition, slice: ExecutionControl,
        allowance: () -> Long): ExactNeighborhoodResult {
        val quantum = quantum(allowance())
        if (slice() || quantum == 0L) return ExactNeighborhoodResult.Paused
        if (proposal !== condition) startProposal(condition)
        val frame = frontier.last()
        val step = funding.withinWorkAllowance(quantum) {
            if (band != null) completeBand(slice, condition.cutoff)
            else advanceNominal(frame, slice, quantum, condition)
        }
        if (step == NumericalRepairStep.Paused) return ExactNeighborhoodResult.Paused
        return settleFrontierStep(frame, step)
    }

    private fun startProposal(condition: ExactNeighborhoodCondition) {
        val lower = condition.lower.mapKeys { (id, _) -> SourceCoordinate(SourceCoordinate.Kind.Integer, id) }
        val upper = condition.upper.mapKeys { (id, _) -> SourceCoordinate(SourceCoordinate.Kind.Integer, id) }
        frontier.clear()
        frontier.addLast(SourceCondition(lower = lower, upper = upper))
        val dive = activeDive
        isDiveProposal = dive != null
        proposalDirection = dive?.direction ?: NumericalDiveDirection.NEAREST
        proposalNodes = 0
        proposalBacktracks = 0
        if (isDiveProposal) diveProposals++
        proposals++
        proposal = condition
    }

    private fun advanceNominal(
        frame: SourceCondition,
        slice: ExecutionControl,
        quantum: Long,
        condition: ExactNeighborhoodCondition,
    ): NumericalRepairStep {
        val nominal = requireNotNull(search).repair(
            frame, lifetime, slice, quantum, quantum < maximumQueryWork,
            cutoff = condition.cutoff, diveDirection = proposalDirection,
        ).inSourceCoordinates()
        recordNominalExit(nominal)
        return if (nominal is NumericalRepairStep.FixedPose && leafToleranceModel != null && !bandsUnavailable) {
            band = BandAttempt(nominal.sample)
            completeBand(slice, condition.cutoff)
        } else nominal
    }

    private fun NumericalRepairStep.inSourceCoordinates(): NumericalRepairStep {
        val columns = columnModel ?: return this
        return when (this) {
            is NumericalRepairStep.Witness -> NumericalRepairStep.Witness(columns.sourceSample(sample))
            is NumericalRepairStep.FixedPose -> copy(sample = columns.sourceSample(sample))
            else -> this
        }
    }

    private fun settleFrontierStep(frame: SourceCondition, step: NumericalRepairStep): ExactNeighborhoodResult {
        frontier.removeLast()
        proposalNodes++
        if (step is NumericalRepairStep.Witness) {
            accepted++
            preIncumbentFailedProposals = 0
            frontier.clear()
            return ExactNeighborhoodResult.Witness(step.sample)
        }
        if (step is NumericalRepairStep.Branch) {
            if (!isDiveProposal || (proposalNodes < diveNodeLimit && proposalBacktracks < REPAIR_DIVE_MAX_BACKTRACKS)) {
                val lowerChild = frame.bound(step.coordinate, step.threshold + BigFraction.ONE, upper = false)
                val upperChild = frame.bound(step.coordinate, step.threshold, upper = true)
                frontier.addLast(if (step.upperFirst) lowerChild else upperChild)
                frontier.addLast(if (step.upperFirst) upperChild else lowerChild)
            } else {
                diveAborted++
                frontier.clear()
            }
        } else {
            proposalBacktracks++
            if (isDiveProposal &&
                (proposalBacktracks >= REPAIR_DIVE_MAX_BACKTRACKS || proposalNodes >= diveNodeLimit)
            ) {
                diveAborted++
                frontier.clear()
            }
        }
        // Local numerical closures only advance the private neighborhood.
        if (frontier.isEmpty()) {
            if (!isDiveProposal) {
                if (accepted == 0L && external() == null) {
                    preIncumbentFailedProposals++
                    val divesDone = !rootHasFractional || nextDiveIndex >= FirstWitnessDive.entries.size
                    if (divesDone && preIncumbentFailedProposals >= REPAIR_PRE_INCUMBENT_MAX_FAILED_PROPOSALS) {
                        declined = true
                    }
                } else {
                    preIncumbentFailedProposals = 0
                }
            }
            return ExactNeighborhoodResult.Undecided
        }
        return ExactNeighborhoodResult.Paused
    }

    private fun nextFirstWitnessDive(bools: BooleanArray): ExactNeighborhoodCondition? {
        val point = rootRelaxation ?: return null
        val boolMap = bools.indices.associateWith { bools[it] }
        while (nextDiveIndex < FirstWitnessDive.entries.size) {
            val dive = FirstWitnessDive.entries[nextDiveIndex++]
            if (dive.rens) {
                val pins = rensPins(point)
                if (pins.isEmpty() || pins.size == integerCount) continue
                activeDive = dive
                return ExactNeighborhoodCondition(boolMap, pins, pins, null)
            }
            activeDive = dive
            return ExactNeighborhoodCondition(boolMap, emptyMap(), emptyMap(), null)
        }
        return null
    }

    private fun rensPins(point: DoubleArray): Map<Int, BigFraction> = buildMap {
        for (id in 0 until integerCount) {
            val value = point[realCount + id]
            if (!value.isFinite() || abs(value - round(value)) > integralityTolerance) continue
            put(id, nearestInteger(value, id))
        }
    }

    private fun recordNominalExit(step: NumericalRepairStep) {
        when (step) {
            NumericalRepairStep.Paused, is NumericalRepairStep.RelaxedPoint -> Unit
            is NumericalRepairStep.Branch -> branches++
            is NumericalRepairStep.Witness -> integralProposals++
            is NumericalRepairStep.FixedPose -> {
                if (step.fromInfeasible) lpInfeasible++ else integralProposals++
            }
            is NumericalRepairStep.Finished -> when (step.exit) {
                NumericalRepairExit.PREPARE_DECLINED -> prepareDeclined++
                NumericalRepairExit.LP_INFEASIBLE -> lpInfeasible++
                NumericalRepairExit.LP_STOPPED -> lpStopped++
                NumericalRepairExit.CUTOFF_DOMINATED -> cutoffDominated++
                NumericalRepairExit.SPLIT_STOPPED,
                NumericalRepairExit.SAMPLE_DECLINED,
                NumericalRepairExit.BUDGET_PAUSED,
                NumericalRepairExit.BAND_FAILED,
                -> sampleDeclined++
            }
        }
    }

    private fun completeBand(slice: ExecutionControl, cutoff: BigFraction?): NumericalRepairStep {
        if (slice()) return NumericalRepairStep.Paused
        val attempt = requireNotNull(band)
        val checking = spending(lifetime or slice)
        val freshCaptureOfferPossible = funding.availableWork < maximumQueryWork
        val leafWasReady = bandLeaf != null
        val bands = bandModel ?: captureBands(checking) ?: run {
            val leafReady = !leafWasReady && bandLeaf != null
            if (retryBand(slice, freshCaptureOfferPossible || leafReady)) return NumericalRepairStep.Paused
            bandsUnavailable = true
            toleranceCaptureFailed++
            return finishBand()
        }
        val freshPinOfferPossible = funding.availableWork < maximumQueryWork
        val condition = attempt.condition ?: pinBand(attempt, bands.leaf, checking) ?: run {
            if (retryBand(slice, freshPinOfferPossible)) return NumericalRepairStep.Paused
            tolerancePinFailed++
            return finishBand()
        }
        val remaining = funding.availableWork
        if (remaining == 0L) return NumericalRepairStep.Paused
        val result = bands.search.repairPoint(condition, lifetime, slice, remaining, remaining < maximumQueryWork)
        if (result == NumericalRepairStep.Paused || slice()) return NumericalRepairStep.Paused
        val point = (result as? NumericalRepairStep.RelaxedPoint)?.point ?: run {
            if ((result as? NumericalRepairStep.Finished)?.exit == NumericalRepairExit.LP_INFEASIBLE) {
                toleranceLpInfeasible++
            } else {
                toleranceLpStopped++
            }
            return finishBand()
        }
        return validateBandPoint(attempt, bands.leaf, point, cutoff, slice, checking)
    }

    private fun validateBandPoint(
        attempt: BandAttempt,
        leaf: LeafToleranceModel,
        point: DoubleArray,
        cutoff: BigFraction?,
        slice: ExecutionControl,
        checking: ExecutionControl,
    ): NumericalRepairStep {
        val freshValidationOfferPossible = funding.availableWork < maximumQueryWork
        val reals = leaf.restoreReals(requireNotNull(attempt.pins), point.copyOf(leaf.problem.numRealVars), checking)
        val sample = reals?.takeIf { it.size == model.numRealVars }?.let {
            attempt.pose.copy(reals = it, exactReals = null)
        }
        val withinCutoff = sample != null && (cutoff == null || objective.evaluateExact(sample) < cutoff)
        val sourceAccepted = sample != null && withinCutoff && !checking() && checkSource(sample, checking)
        return when {
            sourceAccepted && !checking() -> {
                band = null
                NumericalRepairStep.Witness(requireNotNull(sample))
            }
            retryBand(slice, freshValidationOfferPossible) -> NumericalRepairStep.Paused
            else -> {
                if (sample == null) toleranceRestoreFailed++
                else if (withinCutoff) toleranceSourceRejected++
                else cutoffDominated++
                finishBand()
            }
        }
    }

    private fun retryBand(slice: ExecutionControl, freshOfferPossible: Boolean): Boolean =
        slice() || (freshOfferPossible && funding.paused && !funding.exhausted)

    private fun captureBands(checking: ExecutionControl): BandModel? {
        val leaf = bandLeaf ?: requireNotNull(leafToleranceModel)(checking)?.also { bandLeaf = it } ?: return null
        val numerical = NumericalLinearModel.capture(leaf.problem, leaf.objective, funding, checking,
            rangedIndicators = true)
            ?: return null
        // A side choice is not a coordinate of the pose, so nothing here can pin it.
        if (numerical.context.coordinates.any {
                it.kind == SourceCoordinate.Kind.Boolean && it.id >= leaf.problem.numBoolVars
            }) return null
        return BandModel(leaf, newSearch(numerical, columns = null)).also { bandModel = it }
    }

    private fun pinBand(attempt: BandAttempt, leaf: LeafToleranceModel, checking: ExecutionControl): SourceCondition? {
        val pose = attempt.pins ?: leaf.reconstruct(attempt.pose).also { attempt.pins = it }
        if (pose.numIntVars != leaf.problem.numIntVars || pose.exactInts?.any { !it.fitsLong() } == true) return null
        val pins = buildMap {
            for (id in 0 until pose.numIntVars) {
                if (checking()) return null
                checking.charge(1L)
                put(SourceCoordinate(SourceCoordinate.Kind.Integer, id), BigFraction.ofLong(pose.intValue(id)))
            }
        }
        toleranceAttempts++
        val bools = (0 until pose.numBoolVars).associateWith(pose::boolValue)
        return SourceCondition(bools, lower = pins, upper = pins).also { attempt.condition = it }
    }

    private fun finishBand(): NumericalRepairStep {
        band = null
        return NumericalRepairStep.Finished(NumericalRepairExit.BAND_FAILED)
    }

    // `columns` maps the search's points back to the source; a band already searches source variables.
    private fun newSearch(numerical: NumericalLinearModel, columns: BooleanColumnModel?) =
        NumericalLinearSearch(numerical, budget, tolerance = null, accept = { sample, stop ->
            checkSource(columns?.sourceSample(sample) ?: sample, spending(stop))
        }, checkRay = { _, _, _ -> false }, publish = { _, _ -> })

    private fun checkSource(sample: Sample, checking: ExecutionControl): Boolean {
        sourceChecks++
        return accept(sample, checking)
    }

    private fun spending(stop: ExecutionControl): ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = stop() || funding.paused
        override fun deadline() = stop.deadline()
        override val accounting = WorkMeter { amount -> funding.charge(amount) }
    }

    private fun stats(): SolveStats {
        val bands = bandModel?.search
        val stages = mapOf(
            "numericalJointRepairGuidedIntegers" to guidedIntegers,
            "numericalJointRepairProposals" to proposals,
            "numericalJointRepairSourceChecks" to sourceChecks,
            "numericalJointRepairAccepted" to accepted,
            "numericalJointRepairToleranceAttempts" to toleranceAttempts,
            "numericalJointRepairLpInfeasible" to lpInfeasible,
            "numericalJointRepairLpStopped" to lpStopped,
            "numericalJointRepairPrepareDeclined" to prepareDeclined,
            "numericalJointRepairBranches" to branches,
            "numericalJointRepairIntegralProposals" to integralProposals,
            "numericalJointRepairSampleDeclined" to sampleDeclined,
            "numericalJointRepairCutoffDominated" to cutoffDominated,
            "numericalJointRepairDiveProposals" to diveProposals,
            "numericalJointRepairDiveAborted" to diveAborted,
            "numericalJointRepairToleranceCaptureFailed" to toleranceCaptureFailed,
            "numericalJointRepairTolerancePinFailed" to tolerancePinFailed,
            "numericalJointRepairToleranceLpInfeasible" to toleranceLpInfeasible,
            "numericalJointRepairToleranceLpStopped" to toleranceLpStopped,
            "numericalJointRepairToleranceRestoreFailed" to toleranceRestoreFailed,
            "numericalJointRepairToleranceSourceRejected" to toleranceSourceRejected,
            "numericalJointRepairLpPreparations" to ((search?.preparations ?: 0L) + (bands?.preparations ?: 0L)),
            "numericalJointRepairLpReuses" to ((search?.reuses ?: 0L) + (bands?.reuses ?: 0L)),
            "numericalJointRepairFundedWork" to funding.spent,
            "numericalJointRepairFundedAllocation" to funding.allocated,
        )
        return SolveStats(smt = state.smt.snapshot().copy(completeSearchStages = stages))
    }

    private fun quantum(work: Long): Long = minOf(work, maximumQueryWork / LP_WORK_PER_NODE) * LP_WORK_PER_NODE
}
