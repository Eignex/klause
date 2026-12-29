package com.eignex.klause.formats.opb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertRefuted
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.sourceObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class OpbDecoderTest {

    private fun prepareReady(document: OpbDocument): DeferredSourceOutcome.Ready =
        assertIs(document.prepare(KlauseConfig.current.problemSettings()))

    @Test
    fun `hard rows should share their canonical constants across literal orders`() {
        val text = "2 x1 -3 x2 >= 1 ; -3 x4 2 x3 >= 1 ;"

        val problem = assertIs<Problem>(prepareReady(Opb.parse(text)).attachment.originalSource)
        val (first, second) = problem.factors.filterIsInstance<PseudoBoolean>()

        assertSame(first.constants, second.constants)
    }

    @Test
    fun `hard rows with colliding coefficient hashes should keep distinct constants`() {
        val text = "1 x1 >= 2 ; 4294967296 x2 >= 2 ;"

        val problem = assertIs<Problem>(prepareReady(Opb.parse(text)).attachment.originalSource)
        val rows = problem.factors.filterIsInstance<PseudoBoolean>()

        assertEquals(listOf(1L, 4294967296L), rows.map { it.coeff(0) })
    }

    @Test
    fun `unit weight clause shaped hard rows should decode directly to clauses`() {
        val text = """
            +1 x1 +1 ~x2 >= 1 ;
            +1 x1 +1 x2 <= 1 ;
            +1 x3 = 1 ;
            +1 x4 = 0 ;
            +2 x1 +1 x2 >= 1 ;
            [3] +1 x1 +1 x2 >= 1 ;
        """.trimIndent()

        val problem = assertIs<Problem>(prepareReady(Opb.parse(text)).attachment.originalSource)
        val clauses = problem.factors.filterIsInstance<Clause>()

        assertEquals(
            listOf(
                listOf(Lit.make(0, true), Lit.make(1, false)),
                listOf(Lit.make(0, false), Lit.make(1, false)),
                listOf(Lit.make(2, true)),
                listOf(Lit.make(3, false)),
            ),
            clauses.map { it.literals.toList() },
        )
        assertEquals(1, problem.factors.filterIsInstance<PseudoBoolean>().size)
        assertEquals(1, problem.factors.filterIsInstance<ReifiedPseudoBoolean>().size)
    }

    @Test
    fun `unrepresentable normalized objective coefficients should decline during preparation`() {
        val objectives = listOf(
            "${Long.MAX_VALUE} x1 ${Long.MAX_VALUE} x1",
            "${Long.MIN_VALUE} x1 -1 x1",
            "${Long.MIN_VALUE} ~x1",
            "${Long.MAX_VALUE} x1 -1 ~x1",
            "${Long.MIN_VALUE} x1 1 ~x1",
            "${Long.MAX_VALUE} x1 x2 1 x2 x1",
        )

        for (terms in objectives) {
            val document = Opb.parse("min: $terms ;")

            val declined = assertIs<DeferredSourceOutcome.Declined>(
                document.prepare(KlauseConfig.current.problemSettings()),
            )

            assertEquals(TerminationReason.RepresentationDeclined, declined.reason, terms)
            assertTrue("objective coefficient" in declined.detail.orEmpty(), terms)
        }
    }

    @Test
    fun `cancelling repeated terms should normalize before range checking`() {
        val objectives = listOf(
            Triple("${Long.MAX_VALUE} x1 1 x1 -1 x1", Long.MAX_VALUE, 0L),
            Triple("${Long.MIN_VALUE} x1 -1 x1 1 x1", Long.MIN_VALUE, 0L),
            Triple("9223372036854775808 x1 -1 x1", Long.MAX_VALUE, 0L),
            Triple("-9223372036854775809 x1 1 x1", Long.MIN_VALUE, 0L),
            Triple("9223372036854775808 x1 -9223372036854775808 x1", 0L, 0L),
            Triple("${Long.MAX_VALUE} ~x1 1 ~x1 -1 ~x1", -Long.MAX_VALUE, Long.MAX_VALUE),
            Triple("${Long.MIN_VALUE} ~x1 -1 ~x1 1 ~x1 -1 x1", Long.MAX_VALUE, Long.MIN_VALUE),
            Triple("9223372036854775808 ~x1 -1 ~x1", -Long.MAX_VALUE, Long.MAX_VALUE),
            Triple("${Long.MAX_VALUE} x1 ${Long.MAX_VALUE} ~x1", 0L, Long.MAX_VALUE),
            Triple("${Long.MIN_VALUE} ~x1 ${Long.MIN_VALUE} x1", 0L, Long.MIN_VALUE),
        )

        for ((terms, coefficient, constant) in objectives) {
            val document = Opb.parse("min: $terms ;")

            val objective = assertNotNull(prepareReady(document).objective)

            assertEquals(coefficient, objective.boolWeightValues.single(), terms)
            assertEquals(constant, objective.constant, terms)
        }
    }

    @Test
    fun `unrepresentable normalized objective offsets should decline during preparation`() {
        val objectives = listOf(
            "min: ${Long.MAX_VALUE} ~x1 1 ~x2 ;",
            "min: ${Long.MIN_VALUE} ~x1 -1 x1 -1 ~x2 ;",
        )

        for (text in objectives) {
            val document = Opb.parse(text)

            val declined = assertIs<DeferredSourceOutcome.Declined>(
                document.prepare(KlauseConfig.current.problemSettings()),
            )

            assertEquals(TerminationReason.RepresentationDeclined, declined.reason, text)
            assertTrue("objective constant" in declined.detail.orEmpty(), text)
        }
    }

    @Test
    fun `objective statements should combine before range checking`() {
        val document = Opb.parse("min: 9223372036854775808 ~x1 ; min: -1 ~x1 ;")

        val objective = assertNotNull(prepareReady(document).objective)

        assertEquals(-Long.MAX_VALUE, objective.boolWeightValues.single())
        assertEquals(Long.MAX_VALUE, objective.constant)
    }

    @Test
    fun `exact product costs should be shared and agree with source objectives for every assignment`() {
        val document = Opb.parse(
            "min: ${Long.MAX_VALUE} x1 ~x2 1 ~x2 x1 -${Long.MAX_VALUE} x1 ~x2 " +
                "${Long.MIN_VALUE} ~x1 -1 x1 ;",
        )

        val ready = prepareReady(document)
        val problem = assertIs<Problem>(ready.attachment.originalSource)
        val folds = assertNotNull(ready.attachment.definitionReferences).folds
        assertEquals(1, folds.size)
        val objective = assertNotNull(ready.objective)
        for (mask in 0 until 4) {
            val assignment = BooleanArray(problem.numBoolVars) { (mask and (1 shl it)) != 0 }
            for (fold in folds) {
                assignment[fold.out] = fold.lits.all { Lit.evaluate(it, assignment[Lit.variable(it)]) }
            }
            var sourceValue = BIG_ZERO
            for (statement in document.statements.filterIsInstance<OpbStatement.Objective>()) {
                for (term in statement.terms) {
                    if (term.literals.all { Lit.evaluate(it, assignment[Lit.variable(it)]) }) {
                        sourceValue += term.coefficient
                    }
                }
            }
            var loweredValue = bigIntOf(objective.constant)
            objective.boolWeightValues.forEachIndexed { variable, weight ->
                if (assignment[variable]) loweredValue += bigIntOf(weight)
            }

            assertEquals(sourceValue, loweredValue, "assignment $mask")
        }
    }

    @Test
    fun `soft penalty values should be preserved after exact offset cancellation`() {
        val document = Opb.parse(
            "[${Long.MAX_VALUE}] 1 x1 >= 1 ; [1] 1 x2 >= 1 ; " +
                "min: -1 ~x1 ;",
        )

        val ready = prepareReady(document)
        val problem = assertIs<Problem>(ready.attachment.originalSource)
        val objective = assertNotNull(ready.objective)
        assertEquals(Long.MAX_VALUE, objective.constant)
        assertEquals(2, problem.numBoolVars)
        for (mask in 0 until 4) {
            val x1 = (mask and 1) != 0
            val x2 = (mask and 2) != 0
            val assignment = BooleanArray(problem.numBoolVars)
            assignment[0] = x1
            assignment[1] = x2
            var loweredValue = bigIntOf(objective.constant)
            objective.boolWeightValues.forEachIndexed { variable, weight ->
                if (assignment[variable]) loweredValue += bigIntOf(weight)
            }
            val sourceValue = bigIntOf(if (x1) 0L else Long.MAX_VALUE - 1) + bigIntOf(if (x2) 0 else 1)

            assertEquals(sourceValue, loweredValue, "assignment $mask")
        }
    }

    @Test
    fun `a negative document penalty can offset a cost at or above the top`() {
        val document = Opb.parse("soft: 5; [8] 1 x1 >= 1; [4] 1 x2 >= 1;")
        val statements = document.statements.toMutableList()
        val second = statements[2] as OpbStatement.Constraint
        statements[2] = second.copy(softCost = -4L)

        val ready = prepareReady(document.copy(statements = statements))
        val problem = assertIs<Problem>(ready.attachment.originalSource)

        val top = assertIs<PseudoBoolean>(problem.factors.single())
        assertEquals(listOf(8L, -4L), top.weights.toList())
        assertEquals(4L, top.bound)
    }

    @Test
    fun `cancelling OPB and WBO preparation should leave the parsed document reusable`() {
        val text = """
            soft: 10 ;
            min: 2 x1 ~x2 +3 x3 ;
            [4] +1 x1 x2 +1 x3 >= 1 ;
            +1 x2 +1 x3 >= 1 ;
        """.trimIndent()
        val document = Opb.parse(text)
        assertEquals(3, document.numDeclaredVars)
        val attachment = SourceAttachment(document)
        var polls = 0
        val stop = ExecutionControl { ++polls > 3 }

        val interrupted = prepareSource(attachment, ExecutionOperation.OPTIMIZE, cancellation = stop)
        val declined = assertDeclined(
            SourceSetup.execute(SourceExecutionRequest(interrupted, ExecutionOptions())),
        )
        assertEquals(TerminationReason.Cancelled, declined)

        val retried = prepareSource(attachment, ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(
            SourceSetup.execute(SourceExecutionRequest(retried, ExecutionOptions())),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertEquals(0L, assertNotNull(retried.sourceObjective).evaluateLong(sample))
        assertEquals(true, sample.boolValue(0))
        assertEquals(true, sample.boolValue(1))
        assertEquals(false, sample.boolValue(2))
    }

    @Test
    fun `a hard-only wbo instance with a non-positive soft top should refute`() {
        val inputs = listOf(
            "soft: 0 ; +1 x1 >= 1 ;",
            "soft: -1 ; +1 x1 >= 1 ;",
            "soft: ${Long.MIN_VALUE} ; +1 x1 >= 1 ;",
            "soft: 0 ; [1] +1 x1 >= 1 ;",
        )
        for (text in inputs) {
            val document = Opb.parse(text)
            assertTrue(document.hasObjective, text)
            assertEquals(ObjectiveSense.MINIMIZE, document.embeddedObjectiveSense, text)
            assertIs<DeferredSourceOutcome.Refuted>(document.prepare(KlauseConfig.current.problemSettings()), text)

            val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
            val result = SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions()))

            assertRefuted(result, text)
        }
    }

    @Test
    fun `a hard-only wbo instance with a positive or omitted soft top should optimize to zero`() {
        val inputs = listOf(
            "soft: 1 ; +1 x1 >= 1 ;",
            "soft: ; +1 x1 >= 1 ;",
        )
        for (text in inputs) {
            val document = Opb.parse(text)
            assertTrue(document.hasObjective, text)
            assertEquals(ObjectiveSense.MINIMIZE, document.embeddedObjectiveSense, text)

            val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
            val solved = assertFinite(
                SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())),
                text,
            )
            val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome, text)

            assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict, text)
            val sample = assertNotNull(completed.bestSample, text)
            assertEquals(0L, assertNotNull(invocation.sourceObjective, text).evaluateLong(sample), text)
            assertEquals(true, sample.boolValue(0), text)
        }
    }

    @Test
    fun `a negative document soft cost should still satisfy a zero soft top`() {
        val document = Opb.parse("soft: 0 ; [2] +1 x1 >= 1 ;")
        val statements = document.statements.toMutableList()
        val constraint = statements[1] as OpbStatement.Constraint
        statements[1] = constraint.copy(softCost = -2L)
        val negative = document.copy(statements = statements)

        val invocation = prepareSource(SourceAttachment(negative), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(
            SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())),
        )
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)

        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertEquals(-2L, assertNotNull(invocation.sourceObjective).evaluateLong(sample))
        assertEquals(false, sample.boolValue(0))
    }

    @Test
    fun `large penalties with a representable optimum should optimize to zero`() {
        val cost = 1L shl 62
        val document = Opb.parse("soft: ${Long.MAX_VALUE}; [$cost] 1 x1 >= 1; [$cost] 1 x2 >= 1;")

        val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)

        assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
        val sample = assertNotNull(completed.bestSample)
        assertTrue(sample.boolValue(0) && sample.boolValue(1))
        assertEquals(0L, assertNotNull(invocation.sourceObjective).evaluateLong(sample))
    }

    @Test
    fun `large soft equality costs should charge violations on either side of the bound`() {
        val cost = 1L shl 62
        for (sum in 0..2) {
            val document = Opb.parse(
                "soft: ${Long.MAX_VALUE}; [$cost] 1 x1 1 x2 = 1; [$cost] 1 x3 1 x4 = 1; " +
                    "1 x1 1 x2 = $sum; 1 x3 1 x4 = 1;",
            )

            val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
            val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
            val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)

            val sample = assertNotNull(completed.bestSample)
            val actual = assertNotNull(invocation.sourceObjective).evaluateLong(sample)
            assertEquals(if (sum == 1) 0L else cost, actual)
        }
    }

    @Test
    fun `unary preferences should share source literals and charge constant violations once`() {
        val document = Opb.parse(
            "soft: 10; [2] 1 x1 >= 1; [3] 1 ~x2 >= 1; [4] -2 x1 <= -2; " +
                "[1] 1 x1 = 0; [2] 9223372036854775808 x2 = 1; [9] 1 ~x1 >= 0;",
        )

        val ready = prepareReady(document)
        val problem = assertIs<Problem>(ready.attachment.originalSource)
        val objective = assertNotNull(ready.objective)

        assertEquals(2, problem.numBoolVars)
        assertEquals(listOf(-5L, 3L), objective.boolWeightValues.toList())
        assertEquals(8L, objective.constant)
        val top = assertIs<PseudoBoolean>(problem.factors.single())
        assertEquals(7L, top.bound)
    }

    @Test
    fun `repeated penalties beyond a word should keep the cheaper assignment`() {
        val cost = 1L shl 62
        val document = Opb.parse(
            "soft: ${Long.MAX_VALUE}; [$cost] 1 x1 = 0; [$cost] 1 x1 = 0; [1] 1 x1 = 0; min: -1 x1;",
        )

        val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val completed = assertIs<FiniteSolveOutcome.Completed>(solved.outcome)

        assertEquals(false, assertNotNull(completed.bestSample).boolValue(0))
    }

    @Test
    fun `complementary products should cancel before allocating objective gates`() {
        val document = Opb.parse(
            "min: 9223372036854775808 x2 x1 x1 -1 x1 x2; " +
                "min: ${Long.MAX_VALUE} x1 ~x2 -${Long.MAX_VALUE} x1 +2 x1 ~x1;",
        )

        val ready = prepareReady(document)
        val problem = assertIs<Problem>(ready.attachment.originalSource)

        assertEquals(2, problem.numBoolVars)
        assertTrue(problem.factors.isEmpty())
        assertEquals(listOf(0L, 0L), assertNotNull(ready.objective).boolWeightValues.toList())
    }

    @Test
    fun `merging products into a full objective column should preserve separate prices`() {
        val document = Opb.parse("min: ${Long.MAX_VALUE} x1 1 x1 x2 1 x1 ~x2;")

        val ready = prepareReady(document)
        val objective = assertNotNull(ready.objective)

        assertEquals(listOf(Long.MAX_VALUE, 0L, 1L, 1L), objective.boolWeightValues.toList())
    }

    @Test
    fun `complementary products should reduce to a unit across successive degrees`() {
        val document = Opb.parse("1 x1 x2 x3 1 ~x2 x3 x1 1 ~x3 x1 >= 1;")

        val problem = assertIs<Problem>(prepareReady(document).attachment.originalSource)

        assertEquals(listOf(Lit.make(0, true)), assertIs<Clause>(problem.factors.single()).literals.toList())
    }

    @Test
    fun `a product at the last accepted id should leave room for its indicator`() {
        val document = Opb.parse("+1 x1 x1073741824 >= 1;")
        val problem = assertIs<Problem>(prepareReady(document).attachment.originalSource)
        assertEquals(3, problem.numBoolVars)

        val pins = Assumptions.None.withBool(1, false).withBool(92, true)
        val result = BacktrackSolver(problem.bake()).solve(BacktrackParams(assumptions = pins))

        val sample = assertIs<SolveResult.Sat>(result).assignment
        assertEquals(document.numDeclaredVars, sample.numBoolVars)
        assertTrue(sample.boolValue(0) && sample.boolValue(1_073_741_823))
        assertEquals(false, sample.boolValue(1))
        assertTrue(sample.boolValue(92))
    }

    @Test
    fun `a sparse objective should price the original coordinate without a dense vector`() {
        val document = Opb.parse("min: -7 x10000;")
        val prepared = prepareReady(document)
        assertEquals(1, assertIs<Problem>(prepared.attachment.originalSource).numBoolVars)
        val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
        val objective = assertNotNull(invocation.sourceObjective)
        assertEquals(1, objective.boolWeightValues.size)

        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val sample = assertNotNull(assertIs<FiniteSolveOutcome.Completed>(solved.outcome).bestSample)

        assertEquals(document.numDeclaredVars, sample.numBoolVars)
        assertTrue(sample.boolValue(9_999))
        assertEquals(-7L, objective.evaluateLong(sample))
    }

    @Test
    fun `a dense copy of a sparse witness should retain its objective value`() {
        val document = Opb.parse("min: -7 x5;")
        val invocation = prepareSource(SourceAttachment(document), ExecutionOperation.OPTIMIZE)
        val solved = assertFinite(SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions())))
        val sample = assertNotNull(assertIs<FiniteSolveOutcome.Completed>(solved.outcome).bestSample)

        val copy = sample.copy(bools = sample.bools)

        assertEquals(-7L, assertNotNull(invocation.sourceObjective).evaluateLong(copy))
    }
}
