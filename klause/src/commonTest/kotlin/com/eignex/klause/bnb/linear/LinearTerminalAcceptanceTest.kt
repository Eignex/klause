package com.eignex.klause.bnb.linear

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.evidence.premise
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.linear.optimizeLinear
import com.eignex.klause.solver.pipeline.linear.restrictedTo
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class LinearTerminalAcceptanceTest {
    private val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
    private val scope = SourceScope(
        SourceRevision("terminal-source", "exact-affine"),
        objective = SourceObjective("cost", ObjectiveSense.MINIMIZE),
    )
    private val source = SourceProofContext(
        scope,
        setOf(real),
        mapOf("positive" to premise(0L, real to -1L, strict = true)),
        mapOf(real to BigFraction.ONE),
    )

    @Test
    fun `typed terminal replay should honor caller work budget`() {
        val result = OpenTheoryPipeline.optimizeLinear(source)
        val terminal = assertNotNull(result.terminal)
        val captured = source.withLinearAuthority()
        fun budget(limit: Long): ExecutionControl {
            var used = 0L
            return ExecutionControl(Cancellation { used >= limit }, WorkMeter { units -> used += units })
        }
        val sufficient = listOf(1L, 2L, 4L, 8L, 16L, 32L, 64L, 128L, 256L).first { limit ->
            SourceEvidenceVerifier(captured).verify(terminal, budget(limit)) == SourceEvidenceCheck.Checked
        }

        for (limit in listOf(1L, sufficient)) {
            val checked = result.verifyTerminal(source, budget(limit), SourceEvidenceVerifier(captured))

            if (limit == sufficient) assertIs<Verification.Accepted<Unit, Unit>>(checked)
            else assertIs<Verification.Indeterminate>(checked)
        }
    }

    @Test
    fun `a checked strict limit should be accepted in its original invocation`() {
        val result = OpenTheoryPipeline.optimizeLinear(source)

        val checked = result.verifyTerminal(source, ExecutionControl.Never)

        assertIs<Verification.Accepted<Unit, Unit>>(checked)
    }

    @Test
    fun `a restricted invocation should not terminate its weaker parent`() {
        val restricted = source.restrictedTo(SourceCondition(lower = mapOf(real to BigFraction.ONE)))
        val result = OpenTheoryPipeline.optimizeLinear(restricted)

        val checked = result.verifyTerminal(source, ExecutionControl.Never)

        assertIs<Verification.Rejected>(checked)
    }

    @Test
    fun `a changed objective identity should not reuse a terminal`() {
        val changed = SourceProofContext(
            scope.copy(
                objective = SourceObjective(
                    "another-cost",
                    ObjectiveSense.MINIMIZE,
                ),
            ),
            source.coordinates,
            source.premises,
            source.objective,
        )
        val result = OpenTheoryPipeline.optimizeLinear(source)

        val checked = result.verifyTerminal(changed, ExecutionControl.Never)

        assertIs<Verification.Rejected>(checked)
    }

    @Test
    fun `cancelled terminal verification should withhold acceptance`() {
        val result = OpenTheoryPipeline.optimizeLinear(source)

        val checked = result.verifyTerminal(source, ExecutionControl { true })

        assertIs<Verification.Indeterminate>(checked)
    }

    @Test
    fun `a conditional refutation should not terminate a feasible parent`() {
        val restricted = source.restrictedTo(SourceCondition(upper = mapOf(real to BigFraction.ZERO)))
        val result = OpenTheoryPipeline.optimizeLinear(restricted)

        val checked = result.verifyTerminal(source, ExecutionControl.Never)

        assertIs<Verification.Rejected>(checked)
    }
}
