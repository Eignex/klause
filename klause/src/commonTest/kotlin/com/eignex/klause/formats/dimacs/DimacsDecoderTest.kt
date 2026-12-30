package com.eignex.klause.formats.dimacs

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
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

        val interrupted = prepareSource(attachment, cancellation = stop)
        val declined = assertDeclined(
            SourceSetup.execute(SourceExecutionRequest(interrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, declined)

        val enumInterrupted = prepareSource(
            attachment, ExecutionOperation.ENUMERATE, cancellation = ExecutionControl { true },
        )
        val enumDeclined = assertDeclined(
            SourceSetup.execute(SourceExecutionRequest(enumInterrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, enumDeclined)

        val retried = prepareSource(attachment)
        var witness: Sample? = null
        val solved = assertFinite(
            SourceSetup.execute(
                SourceExecutionRequest(retried, ExecutionOptions()),
                SourceExecutionCallbacks(
                    finite = FiniteSolveCallbacks(onSample = { witness = it }, onImprovement = {}),
                ),
            ),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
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

        val interrupted = prepareSource(attachment, ExecutionOperation.OPTIMIZE, cancellation = stop)
        val declined = assertDeclined(
            SourceSetup.execute(SourceExecutionRequest(interrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, declined)
        assertContentEquals(firstSoftBefore, doc.softClauses[0].literals)

        val retried = prepareSource(attachment, ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(
            SourceSetup.execute(SourceExecutionRequest(retried, ExecutionOptions())),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val exactCost = assertNotNull(retried.exactObjectiveValue)
        assertEquals(BigFraction.of(3L, 1L), exactCost(assertNotNull(completed.bestSample)))
    }

    @Test
    fun `programmatic wcnf preparation should reject out of range soft literals`() {
        val settings = KlauseConfig.current.problemSettings()
        val parsed = Dimacs.parseWcnf("1 2 0\n")
        val invalid = listOf(
            parsed.copy(numOriginalBoolVars = 1),
            WcnfDocument(
                numOriginalBoolVars = 1,
                hardClauses = emptyList(),
                softClauses = listOf(WeightedCnfClause(0L, intArrayOf(Lit.make(1, true)))),
                triviallyUnsat = false,
                fixedCost = 0L,
            ),
            WcnfDocument(
                numOriginalBoolVars = 1,
                hardClauses = emptyList(),
                softClauses = listOf(
                    WeightedCnfClause(1L, intArrayOf(Lit.make(0, true), Lit.make(0, false), Lit.make(1, true))),
                ),
                triviallyUnsat = false,
                fixedCost = 0L,
            ),
            WcnfDocument(
                numOriginalBoolVars = 1,
                hardClauses = emptyList(),
                softClauses = listOf(WeightedCnfClause(1L, intArrayOf(Lit.NONE))),
                triviallyUnsat = false,
                fixedCost = 0L,
            ),
            Dimacs.parseWcnf("h 0\n1 2 0\n").copy(numOriginalBoolVars = 1),
        )

        for (doc in invalid) {
            assertFailsWith<IllegalArgumentException> { doc.prepare(settings) }
        }

        val ready = assertIs<DeferredSourceOutcome.Ready>(parsed.prepare(settings))
        val weighted = assertNotNull(ready.attachment.weightedClauses)
        assertEquals(BigFraction.ONE, weighted.evaluateCost(Sample(booleanArrayOf(false, false), longArrayOf())))
    }

    @Test
    fun `zero weight and tautological soft clauses should be dropped without activating variables`() {
        val settings = KlauseConfig.current.problemSettings()
        val doc = WcnfDocument(
            numOriginalBoolVars = 2,
            hardClauses = emptyList(),
            softClauses = listOf(
                WeightedCnfClause(0L, intArrayOf(Lit.make(0, true))),
                WeightedCnfClause(2L, intArrayOf(Lit.make(1, true), Lit.make(1, false))),
            ),
            triviallyUnsat = false,
            fixedCost = 0L,
        )

        val ready = assertIs<DeferredSourceOutcome.Ready>(doc.prepare(settings))
        val weighted = assertNotNull(ready.attachment.weightedClauses)

        assertEquals(0, weighted.numSoftClauses)
        assertEquals(0, weighted.problem.numBoolVars)
        assertEquals(BigFraction.ZERO, weighted.evaluateCost(Sample(booleanArrayOf(false, false), longArrayOf())))
    }

    @Test
    fun `programmatic wcnf preparation should reject negative soft clause penalties`() {
        val settings = KlauseConfig.current.problemSettings()
        val parsed = Dimacs.parseWcnf("1 2 0\n")
        val unitLiterals = parsed.softClauses.single().literals
        val invalid = listOf(
            parsed.copy(softClauses = listOf(WeightedCnfClause(-1L, unitLiterals))),
            WcnfDocument(
                numOriginalBoolVars = 1,
                hardClauses = emptyList(),
                softClauses = listOf(WeightedCnfClause(-1L, intArrayOf())),
                triviallyUnsat = false,
                fixedCost = 0L,
            ),
            WcnfDocument(
                numOriginalBoolVars = 1,
                hardClauses = emptyList(),
                softClauses = listOf(WeightedCnfClause(-1L, intArrayOf(Lit.make(0, true), Lit.make(0, false)))),
                triviallyUnsat = false,
                fixedCost = 0L,
            ),
            WcnfDocument(
                numOriginalBoolVars = 1,
                hardClauses = emptyList(),
                softClauses = listOf(WeightedCnfClause(-1L, intArrayOf(Lit.make(0, true)))),
                triviallyUnsat = true,
                fixedCost = 0L,
            ),
        )

        for (doc in invalid) {
            assertFailsWith<IllegalArgumentException> { doc.prepare(settings) }
        }

        val ready = assertIs<DeferredSourceOutcome.Ready>(parsed.prepare(settings))
        val weighted = assertNotNull(ready.attachment.weightedClauses)
        assertEquals(BigFraction.ONE, weighted.evaluateCost(Sample(booleanArrayOf(false, false), longArrayOf())))
    }

    @Test
    fun `programmatic wcnf preparation should reject a negative fixed cost`() {
        val settings = KlauseConfig.current.problemSettings()
        val valid = Dimacs.parseWcnf("1 1 0\n")
        val unsat = Dimacs.parseWcnf("h 0\n1 1 0\n")

        assertFailsWith<IllegalArgumentException> { valid.copy(fixedCost = -1L).prepare(settings) }
        assertFailsWith<IllegalArgumentException> { unsat.copy(fixedCost = -1L).prepare(settings) }

        val ready = assertIs<DeferredSourceOutcome.Ready>(valid.copy(fixedCost = 0L).prepare(settings))
        assertEquals(
            BigFraction.ONE,
            assertNotNull(ready.attachment.weightedClauses).evaluateCost(Sample(booleanArrayOf(false), longArrayOf())),
        )
        assertIs<DeferredSourceOutcome.Refuted>(unsat.copy(fixedCost = 0L).prepare(settings))
    }
}
