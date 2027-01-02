package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.SourceIntDomains
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.numericalBudget
import com.eignex.klause.solver.open.numericalStopReason
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.NumericalOpenLocalSearch
import com.eignex.klause.solver.plan.FactorPolynomialProjection
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedFactorQuadratic
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.solver.validation.publishableSample
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class NumericalIntegerLocalSearch(
    projection: FactorPolynomialProjection,
    params: NonlinearIntegerTheoryParams,
    tuning: EngineTuning,
    private val quadratic: PreparedFactorQuadratic? = null,
) {
    private val source = projection.original
    private val tolerance = checkNotNull(source.semantics.effective.feasibilityTolerance)
    private val realScope = RealToleranceScope.of(source)
    private val workBudget = params.polynomial.numericalBudget(concurrent = false)
    private val strategy = params.polynomial.strategy
    private val base = strategy.localSearch
    private val controls = base.copy(
        assumptions = strategy.assumptions(FiniteEngine.LOCAL_SEARCH),
        randomSeed = base.randomSeed ?: 1L,
        maxFlips = minOf(params.maximumMoves, base.maxFlips),
        cancellation = workBudget or base.cancellation,
        nodeBudget = params.nodeBudget ?: strategy.nodeBudget(FiniteEngine.LOCAL_SEARCH),
    )
    private val discreteIds = source.factors.indices.filter { source.factors[it].variables.reals.isEmpty() }
    private val discrete = source.withFactors(source.factorsAt(discreteIds), source.impliedMaskAt(discreteIds))
    private val selection = projection.projections.projected(discrete, discreteIds.toIntArray())
    private val walk = NumericalOpenLocalSearch(
        LocalSearchModel.open(projection.model, projection.projections), controls,
        CandidateCompletion(::complete), tuning.localSearch, ::original,
        stopped = { if (base.cancellation()) TerminationReason.Cancelled else params.polynomial.numericalStopReason() },
        nonlinear = true,
    )

    private fun original(sample: Sample): Sample =
        (quadratic?.projectSample(sample) ?: sample).withSourceSemantics(source.semantics)

    // Singleton domains let the source check both open integer relations and their finite peers without
    // imposing any search window on a declaration. Only the original real rows read feasibility slack.
    private fun complete(sample: Sample, stop: ExecutionControl): Completion {
        val point = original(sample)
        val bounds = source.intBounds
        val domains = Array(source.numIntVars) { id ->
            if (stop()) return Completion.Undecided()
            val value = point.intValue(id)
            if ((bounds.hasLower(id) && value < bounds.lower(id)) ||
                (bounds.hasUpper(id) && value > bounds.upper(id)) ||
                source.intDomainOrNull(id)?.contains(value) == false
            ) return Completion.Refuted()
            IntDomain(value, value)
        }
        val fixed = discrete.withDeclaredIntDomains(SourceIntDomains.ofDomains(domains))
        val checker = FinitePointCheck(fixed.bake(selection.forEngineView(fixed), stop))
        val before = workBudget.spent
        val checked = checker.check(Candidate(point, Unit), stop, controls.assumptions, onWork = { stop.charge(it) })
        val verdict = if (checked is Verification.Accepted) {
            realScope.verify(source, point, tolerance, stop, integerRows = false)
        } else checked
        val published = if (verdict is Verification.Accepted) {
            realScope.publishableSample(source, point, tolerance, stop)
        } else null
        val work = (workBudget.spent - before).coerceAtLeast(1L)
        return when (verdict) {
            is Verification.Accepted -> if (published == null) {
                Completion.Refuted(work = work)
            } else {
                val accepted = if (published === point) sample
                else if (quadratic == null) published
                else quadratic.completeLoweredSample(published, stop) ?: return Completion.Refuted(work = work)
                Completion.Witness(accepted, work)
            }
            is Verification.Rejected -> Completion.Refuted(work = work)
            is Verification.Indeterminate -> Completion.Undecided(work)
        }
    }

    fun satisfy(): PolynomialTheoryExecution = PolynomialTheoryExecution(
        walk.satisfy(), PolynomialTheoryStats(workSpent = workBudget.spent),
        nativeWorkScope = "numerical-nonlinear-integer",
    )

    fun optimize(
        objective: LinearObjective,
        maximize: Boolean,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    ): OpenTheoryExecution {
        fun directed(value: BigFraction) = if (maximize) value.negated() else value
        val minimized = if (maximize) objective.copy(constant = 0L).negatedOrNull() else objective
        if (minimized == null) {
            return OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(null, null, TerminationReason.Unsupported, SolveStats.EMPTY),
                OpenEvidence(),
            ).withSourceSemantics(source.semantics)
        }
        return walk.optimize(minimized, onAccepted, { SourceValue.Rational(directed(it)) }) { sample ->
            if (quadratic == null) directed(objective.evaluateExact(sample))
            else quadratic.evaluateExact(original(sample), controls.cancellation)?.let(::directed)
        }.withSourceSemantics(source.semantics)
    }
}
