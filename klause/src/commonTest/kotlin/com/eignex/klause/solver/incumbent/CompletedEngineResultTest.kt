package com.eignex.klause.solver.incumbent

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceResultEvidence
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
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
    fun `derivations from another scope should not issue a certificate`() {
        val foreign = scope.copy(condition = SourceCondition(bools = mapOf(0 to true)))
        val evidence = SourceResultEvidence(
            scope,
            listOf(
                SourceEvidence(
                    foreign,
                    SourceClaim.Refutation,
                    SourceDerivation.Unavailable("conditional traversal"),
                ),
            ),
        )
        val result = SolveResult.Unsat(evidence = evidence)

        val certificate = EvidenceCertificate.completed(
            identity,
            EvidenceKind.Infeasible,
            CompletedEngineResult.Solve(scope, result),
        )

        assertNull(certificate)
    }

    @Test
    fun `unbounded completion should issue a witness certificate`() {
        val scoped = scope.copy(objective = SourceObjective("negative-x", ObjectiveSense.MINIMIZE))
        val point = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), exactReals = listOf(BigFraction.ZERO))
        val evidence = SourceResultEvidence(
            scoped,
            listOf(
                SourceEvidence(
                    scoped,
                    SourceClaim.Witness(point),
                    SourceDerivation.SourceWitness,
                ),
            ),
        )
        val result = MinimizeResult.Unbounded(point, 0.0, listOf(BigFraction.ONE), evidence = evidence)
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
