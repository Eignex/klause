package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Term
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.relaxation.provesUnboundedWithinTolerance
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

internal fun executeNumericalOpenLinear(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
): OpenTheoryExecution {
    val linear = invocation.linearSource
    val model = linear?.view?.model ?: request.preparedPlan.sourceModel ?: request.model
    val retained = params.copy(cancellation = params.cancellation.retainStop(), timeout = params.timeout.retainStop())
    val stop = retained.cancellation.includingStop(retained.timeout)
    val selection = request.componentPlan.factorProjections.forEngineView(model)
    val layout = selection.independentLayout(stop, request.presolveBudget)
    // Auxiliary columns and widened source rows require the source owner's original coordinate checks.
    if (layout.groups.size > 1 && model === request.model && linear?.workingToleranceDeclarations == null &&
        linear?.quadratic == null && (linear == null || (linear.claimsCoverTolerance && model.numIntVars == 0)) &&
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
                    numericalLinearSearch(invocation, request, controls, null, blocks[index])
                }.withSourceSemantics(invocation.source.semantics)
            }
        }
    }
    return numericalLinearSearch(invocation, request, retained, onAccepted, null).mapComponentStats {
        it.copy(presolve = (it.presolve ?: PresolveStats()).copy(components = layout.stats))
    }
}

private fun numericalLinearSearch(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    block: IndependentSourceProjection?,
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
    val projected = linear?.takeIf { it.workingToleranceDeclarations != null }
    val problem = block?.selection?.problem ?: linear?.view?.model ?: request.preparedPlan.sourceModel ?: request.model
    fun incomplete(reason: TerminationReason) =
        incompleteOpenExecution(request.objective, reason).withSourceSemantics(semantics)
    if (invocation.request.engine == FiniteEngine.LOCAL_SEARCH || invocation.request.engine == FiniteEngine.ALNS) {
        return incomplete(TerminationReason.Unsupported)
    }
    val source = NumericalLinearModel.capture(
        problem, objective, funding, stop,
        rangedIndicators = projected != null,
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
    fun sourceScore(sample: Sample, checking: ExecutionControl): BigFraction? {
        val plan = checkNotNull(projected)
        val witness = (plan.check(sample, checking) as? LinearSourceCheck.Accepted)?.witness ?: return null
        if (request.objective == null) return BigFraction.ZERO
        val original = witness.objective ?: return null
        return (if (request.maximize) original.negated() else original) * plan.view.objectiveScale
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
            direction.subList(problem.numRealVars, direction.size).all { it.isZero } &&
                objective?.let {
                    problem.provesUnboundedWithinTolerance(it, sample, direction.take(problem.numRealVars), policy,
                        checking)
                } == true
        }

    val publication = SourcePublicationObserver(onAccepted)
    fun originalSample(sample: Sample): Sample =
        (linear?.originalNumericalSample(sample) ?: sample).withSourceSemantics(semantics)
    return publication.execute {
        LinearAuthorityInvocation(source.context, params, funding = funding,
            gapTolerance = tolerance, useSourceGap = false, numerical = { budget, publish ->
                NumericalLinearSearch(source, budget, tolerance, ::accepted, ::checkedRay, publish,
                    inwardPoint = projected?.let { it::inwardDeclarationPoint },
                    checkedValue = if (projected == null) null else ::sourceScore,
                    recoverBoundary = projected?.recoverNumericalBoundary == true)
            }).use { search ->
            val result = search.run { sample, workingValue ->
                if (request.objective != null) {
                    val value = if (request.maximize) workingValue.negated() else workingValue
                    val original = projected?.let { value * it.view.objectiveScale.reciprocal() } ?: value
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
            OpenTheoryExecution.Optimize(optimum).also {
                it.terminalValueMinimized = true
                it.retainPublication(publication.latest)
                if (recession != null && (linear != null || block != null)) {
                    it.numericalRecessionDirection = if (linear == null) recession.direction
                    else originalDirection(recession.direction)
                }
            }
        }
    }
}

internal fun PreparedLinearSource.inwardDeclarationPoint(sample: Sample, stop: ExecutionControl): Sample? {
    val declarations = checkNotNull(workingToleranceDeclarations)
    val approximations = DoubleArray(sample.numRealVars, sample::approximateRealValue)
    val coordinates = sample.exactReals?.toMutableList() ?: approximations.mapTo(ArrayList(approximations.size)) {
        BigFraction.ofDouble(it) ?: return null
    }
    var changed = false
    for ((index, reference) in view.columns.withIndex()) {
        stop.charge(1L)
        if (stop()) return null
        if (!Term.isReal(reference)) continue
        val id = Term.realVar(reference)
        val variable = declarations[index]
        val lower = variable.lower?.let { BigFraction.of(it.numerator, it.denominator) }
        val upper = variable.upper?.let { BigFraction.of(it.numerator, it.denominator) }
        val value = coordinates[id]
        val inward = when {
            lower != null && value < lower -> lower.inwardDouble(upper = false)
            upper != null && value > upper -> upper.inwardDouble(upper = true)
            else -> continue
        } ?: return null
        val dyadic = BigFraction.ofDouble(inward) ?: return null
        if ((lower != null && dyadic < lower) || (upper != null && dyadic > upper)) return null
        approximations[id] = inward
        coordinates[id] = dyadic
        changed = true
    }
    return if (changed) sample.copy(reals = approximations, exactReals = coordinates) else null
}

private fun BigFraction.inwardDouble(upper: Boolean): Double? {
    val value = toDouble()
    val rounded = BigFraction.ofDouble(value) ?: return null
    return when {
        upper && rounded > this -> value.nextDown()
        !upper && rounded < this -> value.nextUp()
        else -> value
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
