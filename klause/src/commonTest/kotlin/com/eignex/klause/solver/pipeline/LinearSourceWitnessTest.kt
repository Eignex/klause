package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.premise
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.RationalTheoryDescent
import com.eignex.klause.solver.pipeline.linear.linearWitnessVerifier
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertIs

class LinearSourceWitnessTest {
    private val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val scope = SourceScope(
        SourceRevision("source-witness", "exact-affine"),
        objective = SourceObjective("cost", ObjectiveSense.MINIMIZE),
    )

    @Test
    fun `an IR witness attestation should not admit a strict source closure endpoint`() {
        val weak = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val result = RationalTheoryDescent(weak, objective, TheoryParams()).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) { _ -> }
        }
        val sample = assertIs<MinimizeResult.Optimal>(result).sample
        val source = SourceProofContext(
            scope,
            setOf(real),
            mapOf("positive" to premise(0L, real to -1L, strict = true)),
            mapOf(real to BigFraction.ONE),
        )

        val checked = source.linearWitnessVerifier(ExecutionControl.Never).verify(Candidate(sample, 0.0))

        assertIs<Verification.Rejected>(checked)
    }

    @Test
    fun `source Boolean values should select the guarded witness requirements`() {
        val bool = SourceCoordinate(SourceCoordinate.Kind.Boolean, 0)
        val source = SourceProofContext(
            scope,
            setOf(bool, real),
            mapOf("positive" to premise(0L, real to -1L, strict = true, guards = mapOf(0 to false))),
            mapOf(real to BigFraction.ONE),
        )
        for (value in listOf(false, true)) {
            val sample = Sample(
                booleanArrayOf(value),
                longArrayOf(),
                doubleArrayOf(0.0),
                exactReals = listOf(BigFraction.ZERO),
            )

            val checked = source.linearWitnessVerifier(ExecutionControl.Never).verify(Candidate(sample, 0.0))

            if (value) {
                assertIs<Verification.Accepted<Sample, Double?>>(checked)
            } else {
                assertIs<Verification.Rejected>(checked)
            }
        }
    }

    @Test
    fun `cancelled witness checking should stay indeterminate`() {
        val source = SourceProofContext(scope, emptySet(), emptyMap(), emptyMap())
        val sample = Sample(booleanArrayOf(), longArrayOf())

        val checked = source.linearWitnessVerifier(ExecutionControl { true }).verify(Candidate(sample, 0.0))

        assertIs<Verification.Indeterminate>(checked)
    }
}
