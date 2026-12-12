package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.SOURCE_LP_ADMISSION_WORK
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveCursor
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.openLeafToleranceSolve
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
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
    private val leafToleranceModel: ((ExecutionControl) -> LeafToleranceModel?)? = null,
    private val external: () -> Sample?,
) {
    private class BandAttempt(val pose: Sample) {
        var cursor: LpSolveCursor<LeafRealResult>? = null
    }

    private val lifetime = params.cancellation or params.timeout
    // The neighborhood driver reserves one instruction to settle the step.
    private val maximumQueryWork = (minOf(COMPANION_SLICE_WORK, params.maxInstructions ?: Long.MAX_VALUE) - 1L)
        .coerceAtLeast(0L) * LP_WORK_PER_NODE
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
    private var bandChecking = ExecutionControl.Never
    private val frontier = ArrayDeque<SourceCondition>()
    private var declined = false
    private var proposals = 0L
    private var accepted = 0L
    private var toleranceAttempts = 0L
    val exhausted: Boolean get() = declined || funding.exhausted || budget.operationDenied ||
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
                band?.cursor?.close()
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
        if (search == null && !funding.withinWorkAllowance(captureWork) { capture(slice) }) return false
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
                root = true, cutoff = null)
        }
        if (result == NumericalRepairStep.Paused) return false
        if (lifetime()) return false
        val point = (result as? NumericalRepairStep.Root)?.point
        val guidance = buildMap {
            for (id in 0 until model.numIntVars) {
                point?.get(model.numRealVars + id)?.takeIf(Double::isFinite)?.let {
                    put(SourceCoordinate(SourceCoordinate.Kind.Integer, id), it)
                }
            }
        }
        requireNotNull(selection).guide(guidance)
        rootCenter = List(model.numIntVars) { id ->
            val bounds = model.intBounds
            val value = point?.get(model.numRealVars + id)?.takeIf(Double::isFinite)?.let(::round)
            BigFraction.ofLong((value?.toLong() ?: 0L).coerceIn(bounds.lower(id), bounds.upper(id)))
        }
        return true
    }

    private fun capture(slice: ExecutionControl): Boolean {
        val capture = spending(lifetime or slice)
        if (selection == null) selection = JointRepairNeighborhood.prepare(affine, capture)
        val numerical = if (selection == null) null else
            NumericalLinearModel.capture(affine, objective, funding, capture)
        if (numerical == null || numerical.context.coordinates.any { it.kind == SourceCoordinate.Kind.Boolean }) {
            declined = funding.exhausted || (!slice() && !funding.paused)
            return false
        }
        root = numerical.context.scope.condition
        search = NumericalLinearSearch(numerical, budget, tolerance = null, accept = { sample, stop ->
            accept(sample, spending(stop))
        }, checkRay = { _, _, _ -> false }, publish = { _, _ -> })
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
                    quantum < maximumQueryWork, root = false, cutoff = condition.cutoff)
                if (nominal is NumericalRepairStep.FixedPose && leafToleranceModel != null) {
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
        // Local numerical closures never drive refutation guidance or leave the neighborhood.
        return if (frontier.isEmpty()) ExactNeighborhoodResult.Undecided else ExactNeighborhoodResult.Paused
    }

    private fun completeBand(slice: ExecutionControl, cutoff: BigFraction?): NumericalRepairStep {
        if (slice()) return NumericalRepairStep.Paused
        val attempt = requireNotNull(band)
        if (attempt.cursor == null && funding.availableWork <= SOURCE_LP_ADMISSION_WORK &&
            funding.canOfferMoreWork
        ) return NumericalRepairStep.Paused
        bandChecking = spending(lifetime or slice)
        try {
            val cursor = attempt.cursor ?: openBand(attempt, slice) ?: return finishBand(attempt)
            val remaining = funding.availableWork
            if (remaining == 0L) return NumericalRepairStep.Paused
            var reported = cursor.work
            fun meter() {
                budget.observe(floatWork = cursor.work - reported)
                reported = cursor.work
            }
            val step = cursor.advance(remaining) {
                meter()
                slice() || funding.paused
            }
            meter()
            if (step is LpSolveStep.Paused) return NumericalRepairStep.Paused
            val result = (step as LpSolveStep.Completed).value
            val reals = if (result.verdict == LpVerdict.TOLERANCE_OPTIMUM) result.reals else result.uncertifiedReals
            finishBand(attempt)
            if (reals == null || reals.size != model.numRealVars || lifetime()) return NumericalRepairStep.Finished
            val sample = attempt.pose.copy(reals = reals, exactReals = null)
            return if (cutoff == null || objective.evaluateExact(sample) < cutoff) NumericalRepairStep.Witness(sample)
            else NumericalRepairStep.Finished
        } finally {
            bandChecking = ExecutionControl.Never
        }
    }

    private fun openBand(attempt: BandAttempt, slice: ExecutionControl): LpSolveCursor<LeafRealResult>? {
        if (funding.availableWork <= SOURCE_LP_ADMISSION_WORK || slice()) {
            return null
        }
        val model = requireNotNull(leafToleranceModel)
        val check = FiniteSourceAcceptance({ sample -> accept(sample, bandChecking) }, permitsToleranceOptimum = true,
            leafToleranceModel = { stop -> model(spending(stop or bandChecking)) })
        return budget.run(emptyList(), 0, lifetime) {
            toleranceAttempts++
            check.openLeafToleranceSolve(attempt.pose, lifetime.withAccounting(spending(lifetime)),
                budget.context, LpPricingOptions(), componentSplit = true, sink = null)
        }?.also { attempt.cursor = it }
    }

    private fun finishBand(attempt: BandAttempt): NumericalRepairStep {
        band = null
        attempt.cursor?.close()
        return NumericalRepairStep.Finished
    }

    private fun spending(stop: ExecutionControl): ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = stop() || funding.paused
        override fun deadline() = stop.deadline()
        override val accounting = WorkMeter { amount -> funding.charge(amount) }
    }

    private fun stats() = SolveStats(smt = state.smt.snapshot().copy(completeSearchStages = mapOf(
        "numericalJointRepairProposals" to proposals,
        "numericalJointRepairAccepted" to accepted,
        "numericalJointRepairToleranceAttempts" to toleranceAttempts,
        "numericalJointRepairLpPreparations" to (search?.preparations ?: 0L),
        "numericalJointRepairLpReuses" to (search?.reuses ?: 0L),
        "numericalJointRepairFundedWork" to funding.spent,
        "numericalJointRepairFundedAllocation" to funding.allocated,
    )))

    private fun quantum(work: Long): Long = minOf(work, maximumQueryWork / LP_WORK_PER_NODE) * LP_WORK_PER_NODE
}
