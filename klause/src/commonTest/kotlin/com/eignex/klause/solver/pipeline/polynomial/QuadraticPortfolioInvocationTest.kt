package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.portfolio.AcceptedPortfolioIncumbent
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.QuadraticWitnessPublication
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.QuadraticPublicationObserver
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.preparePolynomialExecutionPlan
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertSame

class QuadraticPortfolioInvocationTest {
    @Test
    fun `foreign containing source invocation should not start quadratic workers`() {
        val source = Problem(0, 0, emptyArray(), emptyArray())
        val foreign = Problem(0, 0, emptyArray(), emptyArray())
        val objective = QuadraticObjectiveSpec(emptyList())
        val plan = source.preparePolynomialExecutionPlan().withObjective(objective)
        val invocation = requireNotNull(
            foreign.preparePolynomialExecutionPlan().quadraticEngineInvocation(
                objective,
                ObjectiveSense.MINIMIZE,
                Assumptions.None,
            ),
        )
        val params = PolynomialTheoryParams()
        var entered = 0

        val result = QuadraticPortfolioInvocation(
            plan, objective, ObjectiveSense.MINIMIZE, params,
            QuadraticNativeScope(params), FiniteEngine.MIXED, 1, Assumptions.None, invocation,
        )
            .execute { _, _, _, _ ->
                entered++
                error("foreign invocation constructed a worker")
            }

        assertIs<QuadraticOptimizationResult.Unknown>(result)
        assertEquals(TerminationReason.Unsupported, result.reason)
        assertEquals(0, entered)
    }

    @Test
    fun `copied native publication should not admit a different quadratic point`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(2.0))
        val objective = singleReal(weight = 1)
        val original = assertIs<QuadraticOptimizationResult.WithIncumbent>(backtrack(source, objective)).incumbent
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            exactReals = listOf(BigFraction.ofLong(2)),
        )
        point.witnessCertificate = original.sample.witnessCertificate
        val run = SingleWorkerRun(source, objective)

        val result = run.execute(FiniteEngine.LOCAL_SEARCH, provesResults = false) { arm ->
            PortfolioWorker.ofMinimize("copied", arm) { _, _, _, _ ->
                sequenceOf(MinimizeResult.BestFound(point, 2.0, TerminationReason.BudgetExhausted))
            }
        }

        assertIs<QuadraticOptimizationResult.Unknown>(result)
    }

    @Test
    fun `conditional source refutation should not finish a weaker quadratic invocation`() {
        val result = runInfeasibleClaim(
            FiniteEngine.BACKTRACK,
            Assumptions(bools = mapOf(0 to false)),
            provesResults = true,
        )

        assertIs<QuadraticOptimizationResult.Unknown>(result)
        assertEquals(1L, result.stats.portfolio.arms.single().faults)
    }

    @Test
    fun `heuristic worker should not finish a quadratic source proof`() {
        val result = runInfeasibleClaim(FiniteEngine.LOCAL_SEARCH, Assumptions.None, provesResults = false)

        assertIs<QuadraticOptimizationResult.Unknown>(result)
        assertEquals(1L, result.stats.portfolio.arms.single().faults)
    }

    @Test
    fun `ray certificate should keep its private witness without republishing over the accepted incumbent`() {
        val source = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY))
        val objective = singleReal(weight = -1)
        val terminal = assertIs<QuadraticOptimizationResult.Unbounded>(backtrack(source, objective))
        val arithmetic = AlgebraicArithmetic()
        val point = Sample(
            booleanArrayOf(),
            longArrayOf(),
            doubleArrayOf(2.0),
            algebraicReals = listOf(arithmetic.rational(BigFraction.ofLong(2))),
        )
        val run = SingleWorkerRun(source, objective)
        point.witnessCertificate = EvidenceCertificate.published(
            run.identity,
            QuadraticWitnessPublication(
                requireNotNull(run.invocation()),
                QuadraticIncumbent(point, arithmetic.rational(BigFraction.ofLong(-2))),
            ),
        )
        val observer = QuadraticPublicationObserver(null)

        val result = run.execute(
            FiniteEngine.BACKTRACK,
            onAccepted = { observer.accepted(it.objective, it.version) },
        ) { arm ->
            completingWorker("complete", arm, terminal) { onIncumbent ->
                onIncumbent(MinimizeResult.BestFound(point, -2.0, TerminationReason.BudgetExhausted))
                MinimizeResult.BestFound(terminal.incumbent.sample, 0.0, TerminationReason.BudgetExhausted)
            }
        }
        val execution = QuadraticOptimizationExecution(result, PolynomialTheoryStats(), 0, 0).also {
            it.retainPublication(observer.latest)
        }

        assertSame(point, execution.acceptedIncumbent?.incumbent?.sample)
        assertEquals(BigFraction.ofLong(-2), execution.acceptedIncumbent?.incumbent?.value?.rational)
        assertSame(terminal.incumbent.sample, assertIs<QuadraticOptimizationResult.Unbounded>(result).incumbent.sample)
        assertEquals(1L, execution.acceptedIncumbent?.version)
    }

    private fun singleReal(weight: Long) = QuadraticObjectiveSpec(
        listOf(QuadraticObjectiveTerm(SemanticRational.ofLong(weight), realVariable())),
    )

    private fun backtrack(source: Problem, objective: QuadraticObjectiveSpec) =
        OpenTheoryPipeline.minimize(source.pipelineRequest(), objective, engine = FiniteEngine.BACKTRACK).result

    private fun runInfeasibleClaim(
        engine: FiniteEngine,
        claimed: Assumptions,
        provesResults: Boolean,
    ): QuadraticOptimizationResult {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val objective = QuadraticObjectiveSpec(emptyList())
        val run = SingleWorkerRun(source, objective)
        val certificate = QuadraticCertificate.engine(
            run.identity,
            requireNotNull(run.invocation(claimed)),
            QuadraticClaim.Infeasible,
            QuadraticEngineDerivation.Branches(emptyList()),
        )
        val terminal = QuadraticOptimizationResult.Infeasible(certificate, ObjectiveSense.MINIMIZE, SolveStats.EMPTY)
        return run.execute(engine, provesResults) { arm ->
            completingWorker("conditional", arm, terminal) { MinimizeResult.Unknown(TerminationReason.BudgetExhausted) }
        }
    }

    private fun completingWorker(
        label: String,
        arm: Int,
        terminal: QuadraticOptimizationResult,
        slice: ((MinimizeResult.WithSample) -> Unit) -> MinimizeResult,
    ) = PortfolioWorker.ofMinimize(label, arm, resumable = {
        object : QuadraticPortfolioSearch {
            private var done = false
            override val completion: QuadraticOptimizationResult? get() = if (done) terminal else null
            override val isDone: Boolean get() = done
            override val stats: SolveStats get() = SolveStats.EMPTY
            override fun runSlice(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult = slice(onIncumbent).also { done = true }
        }
    }) { _, _, _, _ -> error("fixture runs by slice") }

    private class SingleWorkerRun(source: Problem, private val objective: QuadraticObjectiveSpec) {
        private val plan = source.preparePolynomialExecutionPlan().withObjective(objective)
        val identity = ModelIdentity.of(source, objective)

        fun invocation(assumptions: Assumptions = Assumptions.None) =
            plan.quadraticEngineInvocation(objective, ObjectiveSense.MINIMIZE, assumptions)

        fun execute(
            engine: FiniteEngine,
            provesResults: Boolean = true,
            onAccepted: ((AcceptedPortfolioIncumbent<QuadraticIncumbent>) -> Unit)? = null,
            create: (arm: Int) -> PortfolioWorker,
        ): QuadraticOptimizationResult {
            val params = PolynomialTheoryParams()
            return QuadraticPortfolioInvocation(
                plan, objective, ObjectiveSense.MINIMIZE, params,
                QuadraticNativeScope(params), engine, 1, Assumptions.None,
            ).execute(onAccepted) { strategy, _, _, _ ->
                create(strategy.arm).bindSource(
                    SourceWorkerBinding(
                        identity,
                        provesResults = provesResults,
                        preparedPlan = plan,
                        quadraticInvocation = invocation(),
                    ),
                )
            }
        }
    }
}
