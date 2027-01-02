package com.eignex.klause.portfolio
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.validation.finite.finiteWitnessVerifier
import com.eignex.klause.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class WeightedClauseProofTest {
    @Test
    fun `guarded exhaustion under the improved source cutoff should prove the source optimum`() {
        val ready = assertIs<DeferredSourceOutcome.Ready>(
            Dimacs.parseWcnf("h -1 0\nh -2 0\nh 3 0\n7 1 2 0\n11 2 3 0\n")
                .prepare(KlauseConfig.current.problemSettings()),
        )
        val source = assertNotNull(ready.attachment.weightedClauses)
        val hard = source.problem.bake()
        val objective = WeightedClauseObjective(source)
        val stop = ExecutionControl.Never
        val relaxation = assertNotNull(WeightedClauseRelaxation.prepare(hard, objective, stop))
        val native = EngineInvocation(
            relaxation.problem.prepareExecutionPlan(relaxation.objective),
            ModelIdentity.of(relaxation.problem, relaxation.objective),
        )
        val overpaid = Sample(booleanArrayOf(false, false, true, true, true), longArrayOf())
        val backtrack = BacktrackSolver(relaxation.problem)
        val child = PortfolioWorker.ofMinimize("guarded", 0) { cutoff, _, _, _ ->
            sequence {
                yield(MinimizeResult.BestFound(overpaid, 18.0, TerminationReason.BudgetExhausted))
                assertEquals(7.0, cutoff())
                val params = BacktrackPresets.satOptimized(randomSeed = 1L).copy(objectiveBoundSupplier = cutoff)
                val exhaustion = assertIs<MinimizeResult.Unknown>(backtrack.minimize(relaxation.objective, params))
                assertEquals(TerminationReason.SearchExhausted, exhaustion.reason)
                yield(exhaustion)
            }
        }.bindSource(SourceWorkerBinding(native, sharingInvocation = native)).also { it.controlsObjectiveCutoff = true }
        val canonical = EngineInvocation(hard.prepareExecutionPlan(), ModelIdentity.of(source))
        val worker = child.projectWeightedClauses(canonical.model, relaxation, stop)
            .bindSource(SourceWorkerBinding(canonical))
        val incumbents = PortfolioIncumbents.exact { sample -> objective.evaluateExact(sample) }

        val result = Portfolio.thompson(listOf(worker)).use {
            it.evidenceVerification = PortfolioEvidence(canonical.model, finiteWitnessVerifier(hard, null))
                .bindInvocation(canonical)
            it.minimize(stop, null, incumbents)
        }

        val optimum = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(7.0, optimum.objective)
        assertEquals(Sample(booleanArrayOf(false, false, true), longArrayOf()), optimum.sample)
    }
}
