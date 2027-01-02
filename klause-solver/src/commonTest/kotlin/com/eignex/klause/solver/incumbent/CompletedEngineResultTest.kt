package com.eignex.klause.solver.incumbent
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class CompletedEngineResultTest {
    private val scope = SourceScope(SourceRevision("original", "exact-affine"))
    private val identity = ModelIdentity.of(Any())

    @Test
    fun `search exhaustion without a cutoff should not issue a bound`() {
        val scoped = scope.copy(objective = SourceObjective("x", ObjectiveSense.MINIMIZE))
        val result = MinimizeResult.Unknown(TerminationReason.SearchExhausted, SolveStats.EMPTY)

        val certificate = EvidenceCertificate.completed(
            identity,
            EvidenceKind.Bound,
            CompletedEngineResult.Minimize(scoped, result),
        )

        assertNull(certificate)
    }

    @Test
    fun `unbounded completion should issue a witness certificate`() {
        val scoped = scope.copy(objective = SourceObjective("negative-x", ObjectiveSense.MINIMIZE))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), exactReals = listOf(BigFraction.ZERO))
        val result = MinimizeResult.Unbounded(point, 0.0, listOf(BigFraction.ONE))
        val completion = CompletedEngineResult.Minimize(scoped, result)

        val certificate = EvidenceCertificate.completed(identity, EvidenceKind.Witness, completion)

        assertNotNull(certificate)
    }

    @Test
    fun `exhausted runtime optimization should issue a bound only with its execution cutoff`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val plan = source.prepareExecutionPlan(objective)
        val model = ModelIdentity.of(source, objective)
        val binding = EngineInvocation(plan, model, objective)
        val result = MinimizeResult.Unknown(TerminationReason.SearchExhausted)

        val certificate = EvidenceCertificate.completed(
            model,
            EvidenceKind.Bound,
            CompletedEngineResult.Minimize(binding, result, executionCutoff = 2.0),
        )

        assertNotNull(certificate)
        assertNull(
            EvidenceCertificate.completed(
                model,
                EvidenceKind.Bound,
                CompletedEngineResult.Minimize(binding, result),
            ),
        )
    }
}
