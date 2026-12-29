package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.incompleteReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.QuadraticWitnessPublication
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// A search the source brings itself as a worker of a quadratic portfolio. It states the points and claims of that
// search for the objective [invocation] binds, with the certificates the portfolio checks. A point without a rational
// value has no cost the search could undercut, so the search goes on as if it did not stand.
internal class QuadraticSourceSearch(
    private val label: String,
    private val identity: ModelIdentity,
    private val invocation: QuadraticEngineInvocation,
    private val arithmetic: AlgebraicArithmetic,
    private val native: QuadraticNativeScope,
    private val accepted: () -> QuadraticIncumbent?,
    open: (SourcePool) -> SourceMinimization,
) : QuadraticPortfolioSearch {
    private val sense: ObjectiveSense get() = invocation.sense

    private val search: SourceMinimization = open(
        SourcePool(
            standing = { accepted()?.sample },
            costOf = { sample -> incumbentOf(sample).value.rational?.let(::directed) },
            reportedValueOf = { sample -> quadraticScalar(incumbentOf(sample), sense, SolveStats.EMPTY).objective },
        ),
    )

    override var completion: QuadraticOptimizationResult? = null
        private set

    override val isDone: Boolean get() = completion != null
    override val stats: SolveStats get() = search.stats
    override val work: Long get() = search.work

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val ended = completion ?: try {
            search.runSlice(global, sliceMillis, sliceNodes) { found ->
                onIncumbent(quadraticScalar(incumbentOf(found.sample), sense, stats))
            }?.let(::completionOf)
        } catch (_: PolynomialInterrupted) {
            undecided(null)
        } catch (stop: PolynomialResourceLimit) {
            native.decline(stop.resource)
            undecided(null)
        }
        completion = ended
        return when (ended) {
            null -> null
            is QuadraticOptimizationResult.WithIncumbent -> quadraticScalar(ended.incumbent, sense, stats)
            else -> MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats)
        }
    }

    private fun completionOf(result: MinimizeResult): QuadraticOptimizationResult = when {
        result is MinimizeResult.Infeasible -> QuadraticOptimizationResult.Infeasible(
            certificate(QuadraticClaim.Infeasible), sense, stats,
        )
        result is MinimizeResult.Optimal -> optimumAt(incumbentOf(result.sample))
        result is MinimizeResult.Unbounded -> QuadraticOptimizationResult.Unbounded(
            incumbentOf(result.sample), certificate(QuadraticClaim.Unbounded), sense, stats,
        )
        // Nothing is cheaper than the point that stands.
        result.incompleteReason == TerminationReason.SearchExhausted ->
            accepted()?.let(::optimumAt) ?: undecided(null)
        else -> search.provedLimit?.let(::limitAt) ?: undecided(null)
    }

    private fun optimumAt(point: QuadraticIncumbent): QuadraticOptimizationResult = QuadraticOptimizationResult.Optimal(
        point, QuadraticObjectiveBound(point.value, false, certificate(QuadraticClaim.Bound)),
        certificate(QuadraticClaim.Optimal), sense, stats,
    )

    private fun limitAt(cost: BigFraction): QuadraticOptimizationResult {
        val bound = QuadraticObjectiveBound(
            arithmetic.rational(directed(cost)), true, certificate(QuadraticClaim.Bound),
        )
        val point = accepted() ?: return undecided(bound)
        return QuadraticOptimizationResult.UnattainedLimit(
            point, bound, certificate(QuadraticClaim.UnattainedLimit), sense, stats,
        )
    }

    private fun undecided(bound: QuadraticObjectiveBound?): QuadraticOptimizationResult =
        QuadraticOptimizationResult.Unknown(bound, native.reason(), sense, stats)

    // Takes an objective value to its cost and back.
    private fun directed(value: BigFraction): BigFraction =
        if (sense == ObjectiveSense.MINIMIZE) value else value.negated()

    private fun incumbentOf(sample: Sample): QuadraticIncumbent =
        sample.witnessCertificate?.quadraticPublication?.incumbent
            ?: QuadraticIncumbent(sample, invocation.objective.evaluateExact(sample, arithmetic)).also {
                sample.witnessCertificate =
                    EvidenceCertificate.published(identity, QuadraticWitnessPublication(invocation, it))
            }

    private fun certificate(claim: QuadraticClaim): QuadraticCertificate =
        QuadraticCertificate.engine(identity, invocation, claim, QuadraticEngineDerivation.SourceSearch(label))

    override fun close() = search.close()
}
