package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.bnb.linear.NumericalLinearModel
import com.eignex.klause.bnb.linear.NumericalLinearSearch
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.exactForm
import com.eignex.klause.lp.relaxation.provesUnboundedWithinTolerance
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.projection.FactorProjectionProviders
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
import com.eignex.klause.solver.validation.ExactRealPoint
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction

internal fun executeNumericalOpenLinear(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): OpenTheoryExecution {
    val linear = invocation.linearSource
    val model = linear?.view?.model ?: request.preparedPlan.sourceModel ?: request.model
    val retained = params.copy(cancellation = params.cancellation.retainStop(), timeout = params.timeout.retainStop())
    val stop = retained.cancellation.includingStop(retained.timeout)
    val presolveStop = request.presolveCancellation.includingStop(stop)
    val prepared = if (invocation.request.engine != FiniteEngine.LOCAL_SEARCH &&
        invocation.request.engine != FiniteEngine.ALNS
    ) {
        PresolvePipeline.prepareSource(
            problem = model,
            config = request.presolveConfig,
            linearObjective = request.minimizedObjective,
            solutionSetSensitive = request.solutionSetSensitive,
            cancellation = presolveStop,
            presolveBudget = request.presolveBudget,
            allowRealColumnReductions = !request.solutionSetSensitive && linear?.quadratic == null,
        )
    } else {
        PreparedSource.unchanged(model, request.presolveBudget)
    }
    if (prepared.infeasible) {
        val stats = SolveStats(presolve = prepared.stats)
        return if (request.objective == null) {
            OpenTheoryExecution.Satisfy(OpenTheoryResult.Unsat(stats, invocation.source.semantics))
        } else {
            OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(stats, semantics = invocation.source.semantics))
        }
    }
    val workingModel = prepared.problem
    val selection = if (prepared.changed) {
        FactorProjectionProviders.Default.prepare(workingModel)
    } else {
        request.componentPlan.factorProjections.forEngineView(model)
    }
    val layout = selection.independentLayout(stop, request.presolveBudget)
    val presolveStats = prepared.stats.copy(components = layout.stats)
    // Auxiliary columns, extension rows, and presolve reconstructions require the source owner's coordinate checks.
    if (!prepared.changed && layout.groups.size > 1 && model === request.model &&
        linear?.quadratic == null &&
        linear?.hasNumericalAuxiliaries != true &&
        linear?.view?.source?.extensions.isNullOrEmpty() &&
        invocation.request.engine != FiniteEngine.LOCAL_SEARCH && invocation.request.engine != FiniteEngine.ALNS
    ) {
        val blocks = selection.projectBlocks(layout.groups, stop)
        val hasPositiveTolerance = invocation.source.semantics.effective.feasibilityTolerance?.isExact == false
        val parentScale = if (blocks != null && hasPositiveTolerance) model.toleranceRowScale(stop) else null
        val scalesMatch = blocks != null && (!hasPositiveTolerance || (parentScale != null && blocks.indices.all { i ->
            val projected = parentScale.projectGroups(layout.groups[i])
            val own = blocks[i].selection.problem.toleranceRowScale(stop)
            own != null && projected.sameExponents(own)
        }))
        if (blocks != null && scalesMatch) {
            val publication = SourcePublicationObserver(onAccepted)
            val values = request.objective?.let {
                OpenSourceObjective(requireNotNull(request.minimizedObjective), it, request.maximize)
            }
            val composed = publication.execute {
                composeOpenBlocks(request, layout, retained, blocks, values, publication) { index, controls ->
                    numericalLinearSearch(
                        invocation, request, controls, null, blocks[index], null, bnbTuning, lpTuning,
                    )
                }.withSourceSemantics(invocation.source.semantics)
            }.mapComponentStats {
                it.copy(presolve = presolveStats)
            }
            return if (linear != null && composed is OpenTheoryExecution.Optimize &&
                composed.evidence.recessionDirection != null
            ) {
                val rawDir = checkNotNull(composed.evidence.recessionDirection)
                val mapped = linear.view.columns.map { reference ->
                    when {
                        Term.isBool(reference) -> BigFraction.ZERO
                        Term.isReal(reference) -> rawDir[Term.realVar(reference)]
                        else -> rawDir[model.numRealVars + Term.intVar(reference)]
                    }
                }
                OpenTheoryExecution.Optimize(
                    composed.result,
                    composed.evidence.copy(recessionDirection = mapped),
                    composed.semantics,
                )
            } else {
                composed
            }
        }
    }
    return numericalLinearSearch(
        invocation, request, retained, onAccepted, null, prepared, bnbTuning, lpTuning,
    ).mapComponentStats {
        it.copy(presolve = presolveStats)
    }
}

private fun numericalLinearSearch(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    block: IndependentSourceProjection?,
    prepared: PreparedSource?,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): OpenTheoryExecution {
    val semantics = invocation.source.semantics
    val policy = checkNotNull(semantics.effective.feasibilityTolerance)
    val cancellation = params.cancellation
    val timeout = params.timeout
    val stop = cancellation.includingStop(timeout)
    val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
    funding.grant(funding.remainingWork)
    val linear = invocation.linearSource.takeIf { block == null }
    val activePrepared = prepared.takeIf { block == null }
    val hasPresolveChange = activePrepared?.changed == true
    val originalProblem = block?.selection?.problem ?: linear?.view?.model ?: request.preparedPlan.sourceModel
        ?: request.model
    val problem = if (hasPresolveChange) checkNotNull(activePrepared).problem else originalProblem
    val objective = if (block != null) {
        request.minimizedObjective?.let { block.objective(it) }
    } else {
        activePrepared?.objective ?: request.minimizedObjective
    }
    val objectiveOffset = if (hasPresolveChange) {
        checkNotNull(activePrepared).mapping.objectiveAdjustment.offset
    } else {
        BigFraction.ZERO
    }
    fun incomplete(reason: TerminationReason) =
        incompleteOpenExecution(request.objective, reason).withSourceSemantics(semantics)
    if (invocation.request.engine == FiniteEngine.LOCAL_SEARCH || invocation.request.engine == FiniteEngine.ALNS) {
        return incomplete(TerminationReason.Unsupported)
    }
    val rangedIndicators = linear?.view?.source?.extensions?.isNotEmpty() == true
    val source = NumericalLinearModel.capture(
        problem, objective, funding, stop,
        rangedIndicators = rangedIndicators,
        objectiveOffset = objectiveOffset,
    ) ?: return incomplete(when {
        timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        funding.exhausted -> TerminationReason.BudgetExhausted
        else -> TerminationReason.Unsupported
    })
    val tolerance = linear?.workingGapTolerance() ?: request.gapTolerance
    fun liftSample(sample: Sample): Sample =
        if (hasPresolveChange) checkNotNull(activePrepared).mapping.reconstructFrom(problem, sample) else sample
    fun accepted(sample: Sample, checking: ExecutionControl): Boolean {
        val lifted = liftSample(sample)
        return when {
            linear != null -> linear.check(lifted, checking) is LinearSourceCheck.Accepted
            hasPresolveChange -> checksOriginalDiscreteFactors(originalProblem, lifted, checking) &&
                (verifyCapturedRealTolerance(originalProblem, lifted, policy, checking, integerRows = false) is
                    Verification.Accepted)
            else -> {
                val allRowsTolerated = invocation.linearSource != null && semantics.effective.floats == null
                (if (allRowsTolerated) true else source.checksDiscreteRows(sample, checking)) &&
                    (verifyCapturedRealTolerance(
                        problem, sample, policy, checking, integerRows = allRowsTolerated,
                    ) is Verification.Accepted)
            }
        }
    }
    fun liftDirection(direction: List<BigFraction>): List<BigFraction>? {
        if (!hasPresolveChange || activePrepared.rebuild.isEmpty) return direction
        val nReal = problem.numRealVars
        val nInt = problem.numIntVars
        if (direction.size != nReal + nInt) return null
        val (liftedReals, liftedInts) = activePrepared.rebuild.liftDirection(
            realDirection = direction.take(nReal),
            intDirection = direction.drop(nReal),
            numSourceReals = originalProblem.numRealVars,
            numSourceInts = originalProblem.numIntVars,
        ) ?: return null
        return liftedReals + liftedInts
    }
    fun originalDirection(direction: List<BigFraction>): List<BigFraction> =
        checkNotNull(linear).view.columns.map { reference ->
            when {
                Term.isBool(reference) -> BigFraction.ZERO
                Term.isReal(reference) -> direction[Term.realVar(reference)]
                else -> direction[originalProblem.numRealVars + Term.intVar(reference)]
            }
        }
    fun checkedRay(sample: Sample, direction: List<BigFraction>, checking: ExecutionControl): Boolean {
        val lifted = liftSample(sample)
        val liftedDir = liftDirection(direction) ?: return false
        return if (linear != null) {
            val base = (linear.check(lifted, checking) as? LinearSourceCheck.Accepted)?.witness
            base != null && checkLinearSourceRecession(
                base, originalDirection(liftedDir), checking, withinRounding = true,
            )
        } else {
            val originalObj = if (block != null) objective else request.minimizedObjective
            originalObj?.let {
                originalProblem.provesUnboundedWithinTolerance(
                    it, lifted, liftedDir.take(originalProblem.numRealVars), policy,
                    checking, integers = liftedDir.drop(originalProblem.numRealVars),
                )
            } == true
        }
    }

    val publication = SourcePublicationObserver(onAccepted)
    fun originalSample(sample: Sample): Sample {
        val lifted = liftSample(sample)
        return (linear?.originalNumericalSample(lifted) ?: lifted).withSourceSemantics(semantics)
    }
    val numericalContext = LpSolveContext.finite(
        numerical = true,
        feasibilityTolerance = policy.simplexFeasibilityTolerance(),
        tuning = lpTuning.engine,
    )
    return publication.execute {
        LinearAuthorityInvocation(source.context, params, funding = funding,
            gapTolerance = tolerance, useSourceGap = false, solveContext = { numericalContext },
            numerical = { budget, publish ->
                NumericalLinearSearch(source, budget, tolerance, ::accepted, ::checkedRay, publish, bnbTuning)
            }, bnbTuning = bnbTuning, lpTuning = lpTuning).use { search ->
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
                recessionDirection = recession?.direction?.let { rawDir ->
                    val liftedDir = liftDirection(rawDir)
                    when {
                        liftedDir == null -> null
                        linear != null -> originalDirection(liftedDir)
                        else -> liftedDir.takeIf { block != null }
                    }
                },
            ))
        }
    }
}

private fun checksOriginalDiscreteFactors(
    original: Problem,
    lifted: Sample,
    stop: ExecutionControl,
): Boolean {
    val exactReals = lifted.exactReals ?: return false
    val point = ExactRealPoint(lifted, exactReals)
    for (factor in original.factors) {
        if (stop()) return false
        when (factor) {
            is Clause -> if (factor.literals.none { Lit.evaluate(it, lifted.boolValue(Lit.variable(it))) }) return false
            is Cardinality -> {
                val count = factor.literals.count { Lit.evaluate(it, lifted.boolValue(Lit.variable(it))) }
                if (count !in factor.min..factor.max) return false
            }
            is Xor -> {
                var parity = 0
                for (literal in factor.literals) {
                    if (Lit.evaluate(literal, lifted.boolValue(Lit.variable(literal)))) parity = parity xor 1
                }
                if (parity != factor.targetParity) return false
            }
            else -> {
                if (factor.variables.reals.isNotEmpty()) continue
                if (factor is Linear && factor.isImplied &&
                    !Lit.evaluate(factor.activatorLit, lifted.boolValue(Lit.variable(factor.activatorLit)))
                ) {
                    continue
                }
                val form = (if (factor is Linear && factor.isImplied) factor.guardedForm else factor.linearForm)
                    ?: return false
                if (form is LinearForm.Relaxation) return false
                fun holds(row: LinearRow): Boolean {
                    val active = row.activator == LinearRow.ALWAYS || lifted.boolValue(row.activator)
                    return row.exactForm(original.numRealVars).comparison(active, lifted::boolValue).holdsAt(point)
                }
                when (form) {
                    is LinearForm.Conjunction -> if (!form.rows.all(::holds)) return false
                    is LinearForm.Disjunction -> if (!form.rows.any(::holds)) return false
                    is LinearForm.Relaxation -> return false
                }
            }
        }
    }
    return true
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
