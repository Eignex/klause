package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.bnb.linear.NumericalLinearModel
import com.eignex.klause.bnb.linear.NumericalLinearSearch
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.provesUnboundedWithinTolerance
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.objective
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction

internal fun executeNumericalOpenLinear(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): OpenTheoryExecution {
    val linear = invocation.linearSource
    val model = linear?.view?.model ?: request.preparedPlan.sourceModel ?: request.model
    val retained = params.copy(cancellation = params.cancellation.retainStop(), timeout = params.timeout.retainStop())
    val stop = retained.cancellation.includingStop(retained.timeout)
    val selection = request.componentPlan.factorProjections.forEngineView(model)
    val layout = selection.independentLayout(stop, request.presolveBudget)
    // Auxiliary columns and extension rows require the source owner's coordinate checks and ranged-indicator capture.
    if (layout.groups.size > 1 && model === request.model &&
        linear?.quadratic == null &&
        linear?.view?.source?.extensions.isNullOrEmpty() &&
        (linear == null || model.numIntVars == 0) &&
        invocation.request.engine != FiniteEngine.LOCAL_SEARCH && invocation.request.engine != FiniteEngine.ALNS
    ) {
        val blocks = selection.projectBlocks(layout.groups, stop)
        if (blocks != null) {
            val publication = SourcePublicationObserver(onAccepted)
            val values = request.objective?.let {
                OpenSourceObjective(requireNotNull(request.minimizedObjective), it, request.maximize)
            }
            return publication.execute {
                composeOpenBlocks(request, layout, retained, blocks, values, publication) { index, controls ->
                    numericalLinearSearch(
                        invocation, request, controls, null, blocks[index], bnbTuning, lpEngineTuning,
                    )
                }.withSourceSemantics(invocation.source.semantics)
            }
        }
    }
    return numericalLinearSearch(
        invocation, request, retained, onAccepted, null, bnbTuning, lpEngineTuning,
    ).mapComponentStats {
        it.copy(presolve = (it.presolve ?: PresolveStats()).copy(components = layout.stats))
    }
}

private fun numericalLinearSearch(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    block: IndependentSourceProjection?,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): OpenTheoryExecution {
    val semantics = invocation.source.semantics
    val policy = checkNotNull(semantics.effective.feasibilityTolerance)
    val cancellation = params.cancellation
    val timeout = params.timeout
    val stop = cancellation.includingStop(timeout)
    val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
    funding.grant(funding.remainingWork)
    val linear = invocation.linearSource.takeIf { block == null }
    val objective = request.minimizedObjective?.let { block?.objective(it) ?: it }
    val problem = block?.selection?.problem ?: linear?.view?.model ?: request.preparedPlan.sourceModel ?: request.model
    fun incomplete(reason: TerminationReason) =
        incompleteOpenExecution(request.objective, reason).withSourceSemantics(semantics)
    if (invocation.request.engine == FiniteEngine.LOCAL_SEARCH || invocation.request.engine == FiniteEngine.ALNS) {
        return incomplete(TerminationReason.Unsupported)
    }
    val source = NumericalLinearModel.capture(
        problem, objective, funding, stop,
        rangedIndicators = linear?.view?.source?.extensions?.isNotEmpty() == true,
    ) ?: return incomplete(when {
        timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        funding.exhausted -> TerminationReason.BudgetExhausted
        else -> TerminationReason.Unsupported
    })
    val tolerance = linear?.workingGapTolerance() ?: request.gapTolerance
    fun accepted(sample: Sample, checking: ExecutionControl): Boolean = if (linear != null) {
        linear.check(sample, checking) is LinearSourceCheck.Accepted
    } else {
        source.checksDiscreteRows(sample, checking) &&
            verifyCapturedRealTolerance(problem, sample, policy, checking, integerRows = false) is Verification.Accepted
    }
    fun originalDirection(direction: List<BigFraction>): List<BigFraction> =
        checkNotNull(linear).view.columns.map { reference ->
            when {
                Term.isBool(reference) -> BigFraction.ZERO
                Term.isReal(reference) -> direction[Term.realVar(reference)]
                else -> direction[problem.numRealVars + Term.intVar(reference)]
            }
        }
    fun checkedRay(sample: Sample, direction: List<BigFraction>, checking: ExecutionControl): Boolean =
        if (linear != null) {
            val base = (linear.check(sample, checking) as? LinearSourceCheck.Accepted)?.witness
            base != null && checkLinearSourceRecession(
                base, originalDirection(direction), checking, withinRounding = true,
            )
        } else {
            objective?.let {
                problem.provesUnboundedWithinTolerance(it, sample, direction.take(problem.numRealVars), policy,
                    checking, integers = direction.drop(problem.numRealVars))
            } == true
        }

    val publication = SourcePublicationObserver(onAccepted)
    fun originalSample(sample: Sample): Sample =
        (linear?.originalNumericalSample(sample) ?: sample).withSourceSemantics(semantics)
    val numericalContext = LpSolveContext.finite(
        numerical = true,
        feasibilityTolerance = policy.simplexFeasibilityTolerance(),
        tuning = lpEngineTuning,
    )
    return publication.execute {
        LinearAuthorityInvocation(source.context, params, funding = funding,
            gapTolerance = tolerance, useSourceGap = false, solveContext = { numericalContext },
            numerical = { budget, publish ->
                NumericalLinearSearch(source, budget, tolerance, ::accepted, ::checkedRay, publish)
            }, bnbTuning = bnbTuning).use { search ->
            val result = search.run { sample, workingValue ->
                if (request.objective != null) {
                    val value = if (request.maximize) workingValue.negated() else workingValue
                    val original = linear?.let { value * it.view.objectiveScale.reciprocal() } ?: value
                    publication.accepted(originalSample(sample), SourceValue.Rational(original))
                }
            }
            val numerical = checkNotNull(search.numericalSearch)
            val complete = result.reason == TerminationReason.SearchExhausted
            val stats = search.stats
            val assignment = result.incumbent?.let {
                OpenTheoryAssignment.Sampled(originalSample(it))
            }
            if (request.objective == null) {
                val verdict = when {
                    assignment != null -> OpenTheoryResult.Sat(assignment, stats, semantics)
                    complete && !numerical.hasUnresolvedLeaves -> OpenTheoryResult.Unsat(stats, semantics)
                    else -> OpenTheoryResult.Unknown(
                        if (complete) TerminationReason.RepresentationDeclined else result.reason, stats, semantics)
                }
                return@use OpenTheoryExecution.Satisfy(verdict)
            }

            val value = result.value
            val recession = numerical.unbounded?.takeIf { complete }
            val optimum = when {
                recession != null -> OpenTheoryOptimum.Unbounded(
                    OpenTheoryAssignment.Sampled(originalSample(recession.witness.sample)),
                    recession.witness.value, stats,
                    semantics = semantics)
                complete && value == null && !numerical.hasUnresolvedLeaves ->
                    OpenTheoryOptimum.Infeasible(stats, semantics = semantics)
                complete && value != null && numerical.covers(value) ->
                    OpenTheoryOptimum.Optimal(checkNotNull(assignment), value, stats,
                        semantics = semantics, gapBound = numerical.gapBound(value))
                else -> OpenTheoryOptimum.Bounded(
                    assignment, value, if (complete) TerminationReason.RepresentationDeclined else result.reason,
                    stats, semantics = semantics,
                )
            }
            OpenTheoryExecution.Optimize(optimum, OpenEvidence(
                publication = publication.latest,
                recessionDirection = recession?.direction?.let {
                    if (linear != null) originalDirection(it) else it.takeIf { block != null }
                },
            ))
        }
    }
}

private fun ExecutionControl.retainStop(): ExecutionControl {
    val owner = this
    return object : ExecutionControl(owner) {
        private var stopped = false

        override fun isCancelled(): Boolean {
            if (!stopped) stopped = owner()
            return stopped
        }
    }
}
