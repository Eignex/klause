package com.eignex.klause.solver.result

import com.eignex.klause.evidence.QuadraticEngineSource
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import kotlin.test.Test
import kotlin.test.assertFalse

class QuadraticOptimizationResultTest {
    @Test
    fun `engine certificate should not match changed invocation fields`() {
        val model = Problem(1, 0, emptyArray(), emptyArray())
        val objective = QuadraticObjectiveSpec(emptyList())
        val source = QuadraticEngineSource.ExactIr(model)
        val invocation = QuadraticEngineInvocation(source, objective, ObjectiveSense.MINIMIZE, SourceCondition())
        val certificate = QuadraticCertificate.engine(
            ModelIdentity.of(model, objective),
            invocation,
            QuadraticClaim.Infeasible,
            SourceDerivation.Unavailable("source traversal capture unavailable"),
        )
        val otherSource = QuadraticEngineSource.ExactIr(Problem(1, 0, emptyArray(), emptyArray()))
        val others = listOf(
            QuadraticEngineInvocation(otherSource, objective, invocation.sense, invocation.condition),
            QuadraticEngineInvocation(
                source,
                QuadraticObjectiveSpec(emptyList()),
                invocation.sense,
                invocation.condition,
            ),
            QuadraticEngineInvocation(source, objective, ObjectiveSense.MAXIMIZE, invocation.condition),
            QuadraticEngineInvocation(source, objective, invocation.sense, SourceCondition(bools = mapOf(0 to true))),
        )

        for (other in others) assertFalse(certificate.matchesInvocation(other))
    }
}
