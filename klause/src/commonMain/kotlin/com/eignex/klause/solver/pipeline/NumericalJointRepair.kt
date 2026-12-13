package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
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
    private val external: () -> Sample?,
) {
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
    private val budget = SourceLpBudget(params.sourceLpOperations, solveContext = { LpSolveContext.finite(true) },
        onWork = state.smt::observeSourceLp, funding = funding)
    private val affine by lazy {
        model.withFactors(model.factors.filterNot { it is DifferenceSystem }.toTypedArray())
    }
    private var selection: JointRepairNeighborhood? = null
    private var search: NumericalLinearSearch? = null
    private var root: SourceCondition? = null
    private var rootCenter: List<BigFraction>? = null
    private var proposal: ExactNeighborhoodCondition? = null
    private var band: BandAttempt? = null
    private var bandLeaf: LeafToleranceModel? = null
    private var bandModel: BandModel? = null
    private var bandsUnavailable = false
    private val frontier = ArrayDeque<SourceCondition>()
    private var declined = false
    private var guidedIntegers = 0L
    private var proposals = 0L
    private var sourceChecks = 0L
    private var accepted = 0L
    private var toleranceAttempts = 0L
    val exhausted: Boolean get() = maximumQueryWork == 0L || declined || funding.exhausted || budget.operationDenied ||
        params.sourceLpOperations == 0
    private val work: Long get() = funding.spent / LP_WORK_PER_NODE + (selection?.visitedEntries ?: 0L)

    fun neighborhood(adaptive: Boolean): ExactNeighborhood = ExactNeighborhood(
        boolCount = 0,
        centers = List(model.numIntVars) { BigFraction.ZERO },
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
            requireNotNull(selection).propose(
                shared?.first?.let(::integers) ?: centers, bools, count,
                if (shared != null && round == 0L) 1L else round, radius, shared?.second ?: cutoff,
            )
        },
    )

    private fun integers(sample: Sample): List<BigFraction> =
        List(model.numIntVars) { BigFraction.ofLong(sample.intValue(it)) }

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
            owner.repair(requireNotNull(root), lifetime, slice, rootWork, rootWork < maximumQueryWork,
                pointOnly = true, cutoff = null)
        }
        if (result == NumericalRepairStep.Paused) return false
        if (lifetime()) return false
        val point = (result as? NumericalRepairStep.RelaxedPoint)?.point
        val guidance = buildMap {
            for (id in 0 until model.numIntVars) {
                point?.get(model.numRealVars + id)?.takeIf(Double::isFinite)?.let {
                    put(SourceCoordinate(SourceCoordinate.Kind.Integer, id), it)
                }
            }
        }
        guidedIntegers = guidance.size.toLong()
        requireNotNull(selection).guide(guidance)
        rootCenter = List(model.numIntVars) { id ->
            val bounds = model.intBounds
            val value = point?.get(model.numRealVars + id)?.takeIf(Double::isFinite)?.let(::round)
            BigFraction.ofLong((value?.toLong() ?: 0L).coerceIn(bounds.lower(id), bounds.upper(id)))
        }
        return true
    }

    private fun capture(slice: ExecutionControl, largerOfferPossible: Boolean): Boolean {
        val capture = spending(lifetime or slice)
        val selectionWasReady = selection != null
        if (selection == null) selection = JointRepairNeighborhood.prepare(affine, capture)
        val numerical = if (selection == null) null else
            NumericalLinearModel.capture(affine, objective, funding, capture, rangedIndicators = true)
        if (numerical == null || numerical.context.coordinates.any { it.kind == SourceCoordinate.Kind.Boolean }) {
            val selectionReady = !selectionWasReady && selection != null
            declined = funding.exhausted ||
                (!slice() && (!funding.paused || (!largerOfferPossible && !selectionReady)))
            return false
        }
        root = numerical.context.scope.condition
        search = newSearch(numerical)
        return true
    }

    private fun complete(condition: ExactNeighborhoodCondition, slice: ExecutionControl,
        allowance: () -> Long): ExactNeighborhoodResult {
        val quantum = quantum(allowance())
        if (slice() || quantum == 0L) return ExactNeighborhoodResult.Paused
        if (proposal !== condition) {
            val lower = condition.lower.mapKeys { (id, _) -> SourceCoordinate(SourceCoordinate.Kind.Integer, id) }
            val upper = condition.upper.mapKeys { (id, _) -> SourceCoordinate(SourceCoordinate.Kind.Integer, id) }
            frontier.clear()
            frontier.addLast(SourceCondition(condition.bools, lower, upper))
            proposals++
            proposal = condition
        }
        val frame = frontier.last()
        val step = funding.withinWorkAllowance(quantum) {
            if (band != null) completeBand(slice, condition.cutoff) else {
                val nominal = requireNotNull(search).repair(frame, lifetime, slice, quantum,
                    quantum < maximumQueryWork, pointOnly = false, cutoff = condition.cutoff)
                if (nominal is NumericalRepairStep.FixedPose && leafToleranceModel != null && !bandsUnavailable) {
                    band = BandAttempt(nominal.sample)
                    completeBand(slice, condition.cutoff)
                } else nominal
            }
        }
        if (step == NumericalRepairStep.Paused) return ExactNeighborhoodResult.Paused
        frontier.removeLast()
        if (step is NumericalRepairStep.Witness) {
            accepted++
            frontier.clear()
            return ExactNeighborhoodResult.Witness(step.sample)
        }
        if (step is NumericalRepairStep.Branch) {
            val lowerChild = frame.bound(step.coordinate, step.threshold + BigFraction.ONE, upper = false)
            val upperChild = frame.bound(step.coordinate, step.threshold, upper = true)
            frontier.addLast(if (step.upperFirst) lowerChild else upperChild)
            frontier.addLast(if (step.upperFirst) upperChild else lowerChild)
        }
        // Local numerical closures only advance the private neighborhood.
        return if (frontier.isEmpty()) ExactNeighborhoodResult.Undecided else ExactNeighborhoodResult.Paused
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
            return finishBand()
        }
        val freshPinOfferPossible = funding.availableWork < maximumQueryWork
        val condition = attempt.condition ?: pinBand(attempt, bands.leaf, checking)
            ?: return if (retryBand(slice, freshPinOfferPossible)) NumericalRepairStep.Paused else finishBand()
        val remaining = funding.availableWork
        if (remaining == 0L) return NumericalRepairStep.Paused
        val result = bands.search.repair(condition, lifetime, slice, remaining, remaining < maximumQueryWork,
            pointOnly = true, cutoff = null)
        if (result == NumericalRepairStep.Paused || slice()) return NumericalRepairStep.Paused
        val point = (result as? NumericalRepairStep.RelaxedPoint)?.point ?: return finishBand()
        val freshValidationOfferPossible = funding.availableWork < maximumQueryWork
        val reals = bands.leaf.restoreReals(requireNotNull(attempt.pins),
            point.copyOf(bands.leaf.problem.numRealVars), checking)
        val sample = reals?.takeIf { it.size == model.numRealVars }?.let {
            attempt.pose.copy(reals = it, exactReals = null)
        }
        val accepted = sample != null && (cutoff == null || objective.evaluateExact(sample) < cutoff) &&
            !checking() && checkSource(sample, checking)
        return if (accepted && !checking()) {
            band = null
            NumericalRepairStep.Witness(requireNotNull(sample))
        } else if (retryBand(slice, freshValidationOfferPossible)) NumericalRepairStep.Paused else finishBand()
    }

    private fun retryBand(slice: ExecutionControl, freshOfferPossible: Boolean): Boolean =
        slice() || (freshOfferPossible && funding.paused && !funding.exhausted)

    private fun captureBands(checking: ExecutionControl): BandModel? {
        val leaf = bandLeaf ?: requireNotNull(leafToleranceModel)(checking)?.also { bandLeaf = it } ?: return null
        val numerical = NumericalLinearModel.capture(leaf.problem, leaf.objective, funding, checking,
            rangedIndicators = true)
            ?: return null
        if (numerical.context.coordinates.any { it.kind == SourceCoordinate.Kind.Boolean }) return null
        return BandModel(leaf, newSearch(numerical)).also { bandModel = it }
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
        return SourceCondition(lower = pins, upper = pins).also { attempt.condition = it }
    }

    private fun finishBand(): NumericalRepairStep {
        band = null
        return NumericalRepairStep.Finished
    }

    private fun newSearch(numerical: NumericalLinearModel) =
        NumericalLinearSearch(numerical, budget, tolerance = null, accept = { sample, stop ->
            checkSource(sample, spending(stop))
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
            "numericalJointRepairLpPreparations" to ((search?.preparations ?: 0L) + (bands?.preparations ?: 0L)),
            "numericalJointRepairLpReuses" to ((search?.reuses ?: 0L) + (bands?.reuses ?: 0L)),
            "numericalJointRepairFundedWork" to funding.spent,
            "numericalJointRepairFundedAllocation" to funding.allocated,
        )
        return SolveStats(smt = state.smt.snapshot().copy(completeSearchStages = stages))
    }

    private fun quantum(work: Long): Long = minOf(work, maximumQueryWork / LP_WORK_PER_NODE) * LP_WORK_PER_NODE
}
