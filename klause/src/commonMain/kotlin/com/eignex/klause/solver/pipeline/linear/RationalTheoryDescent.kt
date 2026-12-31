package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.BranchOptimum
import com.eignex.klause.lp.DescendingDirection
import com.eignex.klause.lp.objectiveUnboundedBelow
import com.eignex.klause.lp.optimization.checkWitness
import com.eignex.klause.lp.optimizeContinuousBranch
import com.eignex.klause.lp.statesOneBranch
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.rationalSample
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.OpenTheorySolveState
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cleanupOnFailure
import com.eignex.klause.util.numeric.floorDouble
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// A model at which the objective has [value] and from which it decreases without limit along [direction], over real
// columns followed by integer ones.
internal class UnboundedDescent(val sample: Sample, val value: BigFraction, val direction: List<BigFraction>)

internal class RationalTheoryDescent(
    private val source: Problem,
    private val objective: LinearObjective,
    private val params: TheoryParams,
    private val publicationInvocation: EngineInvocation? = null,
    private val gapTolerance: OptimalityTolerance? = source.semantics.effective.optimalityTolerance,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val external: () -> Sample? = { null },
) : ResumableSearch {
    init {
        require(
            publicationInvocation == null ||
                (
                    (
                        publicationInvocation.sourceModel.sameModel(ModelIdentity.of(source)) ||
                            publicationInvocation.preparedPlan.model === source
                        ) &&
                        publicationInvocation.model.matches(ModelIdentity.of(source, objective))
                    ),
        ) {
            "rational witness publication has a different source invocation"
        }
    }

    private val state = OpenTheorySolveState(params)
    private var witnessContext: SourceProofContext? = null
    var objectiveGapBound: BigFraction? = null
        private set
    var unbounded: UnboundedDescent? = null
        private set
    var provedLimit: BigFraction? = null
        private set

    private var round: ResumableOpenTheory? = null
    private var incumbent: Sample? = null
    private var value: BigFraction? = null
    private var roundGapBound: BigFraction? = null
    private var limitBound: BigFraction? = null
    private var roundLimitBound: BigFraction? = null
    private var rayRefusedForEveryWitness = false
    private var nativeStats = SolveStats.EMPTY
    private var result: MinimizeResult? = null
    private var closed = false
    override val isDone: Boolean get() = result != null
    override val stats: SolveStats get() = state.stats(round?.session, nativeStats)
    override val work: Long get() = state.work.spent

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        result?.let { return it }
        check(!closed)
        val stop = global or params.timeout.withAccounting(params.cancellation) or params.cancellation
        val startWork = work
        val deadline = if (sliceMillis == Long.MAX_VALUE) {
            null
        } else {
            TimeSource.Monotonic.markNow() + sliceMillis.milliseconds
        }
        val endWork = if (sliceNodes < 0) Long.MAX_VALUE else work + minOf(sliceNodes, Long.MAX_VALUE - work)
        var advanced = work > startWork
        while (!(global or params.cancellation or params.timeout)()) {
            if (!state.work.hasAllowance() || state.work.snapshot().openTheoryChecks >= params.maxLeaves) {
                return finish(TerminationReason.BudgetExhausted)
            }
            if (advanced && (work >= endWork || deadline?.hasPassedNow() == true)) return null
            val current = round ?: run {
                external()?.let { sample ->
                    val exact = objective.evaluateExact(sample)
                    if (value == null || exact < requireNotNull(value)) adopt(sample, exact)
                }
                val model = value?.let { incumbentValue ->
                    val cutoff = gapTolerance?.takeUnless { it.isExact }
                        ?.let { OptimalityGap(it).floor(incumbentValue) } ?: incumbentValue
                    val activeLimit = limitBound?.takeIf { it < cutoff }
                    val boundRow = if (activeLimit != null) {
                        roundLimitBound = activeLimit
                        roundGapBound = null
                        objective.atMost(activeLimit)
                    } else {
                        roundLimitBound = null
                        roundGapBound = cutoff.takeIf { it < incumbentValue }
                        objective.below(cutoff)
                    }
                    source.withAppendedFactors(listOf(boundRow))
                } ?: source
                val route = model.componentPlan().theoryPipeline
                if (route == ProblemPipeline.UNSUPPORTED_OPEN || route == ProblemPipeline.FINITE_CP) {
                    return finish(TerminationReason.Unsupported)
                }
                val engine = OpenTheoryEngine(
                    model, route, PresolveConfig.NONE, true, ExecutionControl.Never, null,
                    lpTuning = tuning.lp,
                )
                ResumableOpenTheory(
                    engine,
                    params.copy(
                        maxLeaves = (params.maxLeaves - state.work.snapshot().openTheoryChecks).coerceAtLeast(0),
                    ),
                    state
                )
                    .also { round = it }
            }
            val remainingMillis = deadline?.let {
                (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds.coerceAtLeast(0)
            }
                ?: Long.MAX_VALUE
            val verdict = current.runSlice(global, remainingMillis, (endWork - work).coerceAtLeast(0)) ?: return null
            advanced = true
            nativeStats = verdict.stats.copy(lp = nativeStats.lp.mergedWith(verdict.stats.lp))
            round = null
            current.close()
            when (verdict) {
                is OpenTheoryResult.Sat -> {
                    val sample = verdict.assignment.toSample(source)
                    val exact = objective.evaluateExact(sample)
                    check(value == null || exact < requireNotNull(value))
                    adopt(sample, exact)
                    val reported = exact.toDouble()
                    attestWitness(sample, reported, stop)
                    publish(improvement(sample, reported), onIncumbent)
                    refineBranch(sample, exact, stop, onIncumbent)?.let { return it }
                }

                is OpenTheoryResult.Unsat -> {
                    val activeLimit = roundLimitBound
                    if (activeLimit != null && incumbent != null) {
                        provedLimit = activeLimit
                        result = MinimizeResult.BestFound(
                            requireNotNull(incumbent),
                            requireNotNull(value).toDouble(),
                            TerminationReason.Unsupported,
                            stats,
                        )
                        return result
                    }
                    objectiveGapBound = roundGapBound
                    result = incumbent?.let {
                        MinimizeResult.Optimal(it, requireNotNull(value).toDouble(), stats,
                            gapBound = roundGapBound?.floorDouble())
                    }
                        ?: MinimizeResult.Infeasible(stats = stats)
                    return result
                }

                is OpenTheoryResult.Unknown -> return finish(verdict.reason)
            }
        }
        return finish(interruption())
    }

    private fun adopt(sample: Sample, exact: BigFraction) {
        incumbent = sample
        value = exact
        if (limitBound != null && exact <= requireNotNull(limitBound)) limitBound = null
    }

    private fun improvement(sample: Sample, reported: Double): MinimizeResult.WithSample =
        MinimizeResult.BestFound(sample, reported, TerminationReason.BudgetExhausted, stats)

    private fun refineBranch(
        sample: Sample,
        exact: BigFraction,
        stop: ExecutionControl,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val exactWitness = OpenTheoryAssignment.Sampled(sample).exactWitness(source.numRealVars) ?: return null
        val hasRealObjective = objective.realCoefficientValues.any { it != 0.0 }
        if (!hasRealObjective && rayRefusedForEveryWitness) return null
        val branchStop = stop.shorten(OPEN_BRANCH_REFINEMENT_TIME_SHARE)
        if (!hasRealObjective) {
            val ray = source.objectiveUnboundedBelow(
                objective,
                exactWitness,
                branchStop,
                state.smt::observeSourceLp,
                tuning.lp,
            )
            if (ray is DescendingDirection.Found) return finishUnbounded(sample, exact, ray.direction)
            if (ray == DescendingDirection.None && source.statesOneBranch()) rayRefusedForEveryWitness = true
            return null
        }
        return when (
            val branch = source.optimizeContinuousBranch(
                objective,
                exactWitness,
                branchStop,
                state.smt::observeSourceLp,
                tuning.lp,
            )
        ) {
            is BranchOptimum.Unbounded -> finishUnbounded(sample, exact, branch.direction)
            is BranchOptimum.Attained -> {
                if (source.statesOneBranch()) rayRefusedForEveryWitness = true
                if (branch.objective < exact) {
                    val optSample = sampleAt(sample, branch.point)
                    adopt(optSample, branch.objective)
                    val reported = branch.objective.toDouble()
                    attestWitness(optSample, reported, stop)
                    publish(improvement(optSample, reported), onIncumbent)
                }
                null
            }
            is BranchOptimum.Limit -> {
                if (source.statesOneBranch()) rayRefusedForEveryWitness = true
                if (branch.bound < exact && (limitBound == null || branch.bound < requireNotNull(limitBound))) {
                    limitBound = branch.bound
                }
                null
            }
            BranchOptimum.Undecided -> null
        }
    }

    private fun finishUnbounded(sample: Sample, exact: BigFraction, direction: List<BigFraction>): MinimizeResult {
        unbounded = UnboundedDescent(sample, exact, direction)
        result = MinimizeResult.Unbounded(sample, exact.toDouble(), emptyList(), stats)
        return requireNotNull(result)
    }

    // The Booleans of [base] with the numeric columns of [point], real columns first.
    private fun sampleAt(base: Sample, point: List<BigFraction>): Sample = rationalSample(
        BooleanArray(base.numBoolVars, base::boolValue),
        point.drop(source.numRealVars).map { it.num },
        point.take(source.numRealVars),
    )

    private fun interruption(): TerminationReason =
        if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled

    private fun attestWitness(sample: Sample, reportedValue: Double, cancellation: ExecutionControl) {
        val original = witnessContext ?: source.linearAuthorityContext(
            LinearObjective(),
            ObjectiveSense.MINIMIZE,
            cancellation,
            numericalIndicators = true,
        )?.also { witnessContext = it } ?: return
        if (original.checkWitness(sample, cancellation) != SourceEvidenceCheck.Checked) return
        sample.witnessCertificate = publicationInvocation?.let { binding ->
            EvidenceCertificate.published(
                CompletedEnginePublication.Witness(
                    binding,
                    sample,
                    reportedValue,
                )
            )
        }
    }

    @Suppress("TooGenericExceptionCaught") // Publication failure closes the retained search before propagating.
    private fun publish(candidate: MinimizeResult.WithSample, callback: (MinimizeResult.WithSample) -> Unit) {
        cleanupOnFailure({ close() }) {
            callback(candidate)
        }
    }

    private fun finish(reason: TerminationReason): MinimizeResult {
        result = incumbent?.let { MinimizeResult.BestFound(it, objective.evaluateExact(it).toDouble(), reason, stats) }
            ?: MinimizeResult.Unknown(reason, stats)
        return requireNotNull(result)
    }

    override fun close() {
        if (closed) return
        round?.let { pending -> nativeStats = pending.stats.copy(lp = nativeStats.lp.mergedWith(pending.stats.lp)) }
        round?.close()
        round = null
        closed = true
    }
}

internal fun MinimizeResult.openOptimum(
    objective: LinearObjective,
    exactGapBound: BigFraction? = null,
    unbounded: UnboundedDescent? = null,
): OpenTheoryOptimum = when (this) {
    is MinimizeResult.Optimal -> OpenTheoryOptimum.Optimal(
        OpenTheoryAssignment.Sampled(sample),
        objective.evaluateExact(sample),
        stats,
        gapBound = exactGapBound ?: gapBound?.let(BigFraction::ofDouble),
    )

    is MinimizeResult.BestFound -> OpenTheoryOptimum.Bounded(
        OpenTheoryAssignment.Sampled(sample),
        objective.evaluateExact(sample),
        reason,
        stats,
    )

    is MinimizeResult.Infeasible -> OpenTheoryOptimum.Infeasible(stats)

    is MinimizeResult.Unknown -> OpenTheoryOptimum.Bounded(null, null, reason, stats)

    is MinimizeResult.Unbounded -> {
        val ray = requireNotNull(unbounded) { "rational feasibility descent supplies no recession certificate" }
        OpenTheoryOptimum.Unbounded(OpenTheoryAssignment.Sampled(ray.sample), ray.value, stats,
            direction = ray.direction)
    }
}
