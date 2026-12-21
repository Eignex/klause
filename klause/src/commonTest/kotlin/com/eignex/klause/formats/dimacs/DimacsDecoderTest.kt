package com.eignex.klause.formats.dimacs

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.WeightedClauseRelaxation
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class DimacsDecoderTest {
    @Test
    fun `Boolean source documents should retain their declared format semantics`() {
        val documents = listOf(
            SourceFormat.DIMACS to Dimacs.parse("p cnf 1 1\n1 0\n"),
            SourceFormat.WCNF to Dimacs.parseWcnf("3 1 0\n"),
        )

        for ((format, document) in documents) {
            assertEquals(format, document.semantics.effective.format)
            assertEquals(document.semantics.declared, document.semantics.effective)
        }
    }

    @Test
    fun `Boolean source parsing should reject inapplicable semantic overrides`() {
        val overrides = listOf(
            SemanticOverrides(floats = FloatSemantics.Continuous),
            SemanticOverrides(undeclaredIntegers = BoundsOverride(lower = BoundOverride.Open)),
            SemanticOverrides(undeclaredReals = BoundsOverride(upper = BoundOverride.Open)),
            SemanticOverrides(feasibilityTolerance = SourceTolerance()),
            SemanticOverrides(pinAbsentOptionalValues = false),
        )

        for (policy in overrides) {
            assertFailsWith<IllegalArgumentException> {
                Dimacs.parse("p cnf 1 1\n1 0\n", semanticOverrides = policy)
            }
            assertFailsWith<IllegalArgumentException> {
                Dimacs.parseWcnf("3 1 0\n", semanticOverrides = policy)
            }
        }
    }

    @Test
    fun `opposite soft literals should drop tautology penalties during preparation`() {
        val doc = Dimacs.parseWcnf("3 1 1 -1 -1 0\n7 -2 0\n")
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        val weighted = assertNotNull(ready.attachment.weightedClauses)

        assertEquals(1, weighted.numSoftClauses)
        assertEquals(BigFraction.ZERO, weighted.evaluateCost(Sample(booleanArrayOf(false, false), longArrayOf())))
        assertEquals(BigFraction.of(7L, 1L), weighted.evaluateCost(Sample(booleanArrayOf(true, true), longArrayOf())))
    }

    @Test
    fun `saturated fixed cost and wide weights should preserve exact source costs`() {
        val doc = Dimacs.parseWcnf("${Long.MAX_VALUE} 0\n1 1 0\n")
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        val weighted = assertNotNull(ready.attachment.weightedClauses)

        val expectedFalse = BigFraction.of(Long.MAX_VALUE, 1L) + BigFraction.ONE
        assertEquals(expectedFalse, weighted.evaluateCost(Sample(booleanArrayOf(false), longArrayOf())))
        val expectedTrue = BigFraction.of(Long.MAX_VALUE, 1L)
        assertEquals(expectedTrue, weighted.evaluateCost(Sample(booleanArrayOf(true), longArrayOf())))
    }

    @Test
    fun `unit coefficient overflow should keep weighted relaxation exact`() {
        val doc = Dimacs.parseWcnf("4611686018427387904 -1 0\n4611686018427387904 -1 0\n")
        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(KlauseConfig.current.problemSettings()))
        val weighted = assertNotNull(ready.attachment.weightedClauses)
        val relaxation = assertNotNull(
            WeightedClauseRelaxation.prepare(
                weighted.problem.bake(), WeightedClauseObjective(weighted), ExecutionControl.Never,
            ),
        )

        assertEquals(
            BigFraction.ZERO,
            weighted.evaluateCost(Sample(booleanArrayOf(false), longArrayOf())),
        )
        assertEquals(2, relaxation.problem.numBoolVars)
    }

    @Test
    fun `cancelling CNF preparation should leave the parsed document reusable`() {
        val doc = Dimacs.parse(
            """
            p cnf 3 4
            1 2 0
            -1 3 0
            -2 3 0
            1 2 3 0
            """.trimIndent(),
        )
        val attachment = SourceAttachment(doc)
        var polls = 0
        val stop = ExecutionControl { ++polls > 2 }

        val interrupted = SourceSetup.prepare(
            SourceSetupRequest(attachment, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK, cancellation = stop),
        )
        val declined = assertIs<SourceExecutionResult.Declined>(
            SourceSetup.execute(SourceExecutionRequest(interrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, declined.reason)

        val enumInterrupted = SourceSetup.prepare(
            SourceSetupRequest(
                attachment, ExecutionOperation.ENUMERATE, FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl { true },
            ),
        )
        val enumDeclined = assertIs<SourceExecutionResult.Declined>(
            SourceSetup.execute(SourceExecutionRequest(enumInterrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, enumDeclined.reason)

        val retried = SourceSetup.prepare(
            SourceSetupRequest(attachment, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
        )
        var witness: Sample? = null
        val solved = assertIs<SourceExecutionResult.Finite>(
            SourceSetup.execute(
                SourceExecutionRequest(retried, ExecutionOptions()),
                SourceExecutionCallbacks(
                    finite = FiniteSolveCallbacks(onSample = { witness = it }, onImprovement = {}),
                ),
            ),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.result.outcome)
        assertEquals(FiniteSolveVerdict.SAT, completed.verdict)
        assertEquals(true, assertNotNull(witness).boolValue(2))
    }

    @Test
    fun `cancelling WCNF preparation should preserve raw clauses and leave the document reusable`() {
        val doc = Dimacs.parseWcnf(
            """
            h 1 2 0
            5 -1 2 2 0
            3 -2 0
            2 1 -1 0
            """.trimIndent(),
        )
        val firstSoftBefore = doc.softClauses[0].literals.copyOf()
        val attachment = SourceAttachment(doc)
        var polls = 0
        val stop = ExecutionControl { ++polls > 2 }

        val interrupted = SourceSetup.prepare(
            SourceSetupRequest(attachment, ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK, cancellation = stop),
        )
        val declined = assertIs<SourceExecutionResult.Declined>(
            SourceSetup.execute(SourceExecutionRequest(interrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, declined.reason)
        assertContentEquals(firstSoftBefore, doc.softClauses[0].literals)

        val retried = SourceSetup.prepare(
            SourceSetupRequest(attachment, ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK),
        )
        val solved = assertIs<SourceExecutionResult.Finite>(
            SourceSetup.execute(SourceExecutionRequest(retried, ExecutionOptions())),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val exactCost = assertNotNull(retried.exactObjectiveValue)
        assertEquals(BigFraction.of(3L, 1L), exactCost(assertNotNull(completed.bestSample)))
    }
}
