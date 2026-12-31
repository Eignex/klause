package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.finite.finite
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.freeIntegerSource
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SourceExecutionControlsTest {
    private fun FiniteSolveRequest.scenario(kind: Kind) =
        buildPortfolioScenario(executionOptions.reader(), randomSeed, cores, kind, EngineMix.MIXED, defaultArms)

    @Test
    fun `finite execution should reject limits without an applicable companion`() {
        val source = admitSmt("(declare-const b Bool) (assert b)").source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)
        for (pair in listOf("max-flips=1", "max-instructions=1", "alns-iterations=1")) {
            val options = ExecutionOptions.parse(listOf(pair))
            val finite = SourceExecutionRequest(invocation, options).finite()

            assertFailsWith<PipelineConfigException> { finite.scenario(Kind.CSP) }
        }
    }

    @Test
    fun `open linear execution should reject malformed portfolio progress controls`() {
        val invocation = prepareSource(freeIntegerSource(), engine = FiniteEngine.MIXED)
        assertEquals(SourceExecutionKind.LINEAR, invocation.executionKind)

        val failure = assertFailsWith<PipelineConfigException> {
            SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf("portfolio-progress=invalid")))
        }

        assertTrue("portfolio-progress" in assertNotNull(failure.message))
    }

    @Test
    fun `source options should keep node and native arithmetic allowances independent`() {
        val source = admitSmt("(declare-const x Real) (assert (> x 0))").source
        val invocation = prepareSource(source)

        val request = SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf(
            "node-limit=0", "open-work-limit=unlimited",
        )))
        val result = assertLinear(SourceSetup.execute(request))

        assertEquals(0L, assertNotNull(request.nodeBudget).limit)
        assertEquals(Long.MAX_VALUE, request.theory.openWorkLimit)
        assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(result).result)
        assertEquals(0L, request.nodeBudget.spent)
    }

    @Test
    fun `native source unlimited limits should preserve their native sentinels`() {
        val source = admitSmt("(declare-const x Int) (assert (= (* x x) 2))").source
        val invocation = prepareSource(source)

        val request = SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf(
            "nia-candidates=unlimited", "nia-moves=unlimited", "nra-work-limit=unlimited",
            "nra-dense-coefficients=unlimited", "nra-matrix-cells=unlimited",
        )))

        assertEquals(Long.MAX_VALUE, assertNotNull(request.nonlinearInteger).maximumCandidates)
        assertEquals(Long.MAX_VALUE, request.nonlinearInteger.maximumMoves)
        assertNull(request.polynomial.maximumWork)
        assertNull(request.polynomial.maximumDenseCoefficients)
        assertNull(request.polynomial.maximumMatrixCells)
    }

    @Test
    fun `source options should reject conflicting containing allowances`() {
        val source = admitSmt("(declare-const x Real) (assert (> x 0))").source
        val invocation = prepareSource(source)
        val budget = NodeBudget(3)
        for (options in listOf(
            ExecutionOptions(ExecutionOption.nodeLimit(2L)),
            ExecutionOptions(ExecutionOption.nodeLimit(null)),
            ExecutionOptions.parse(listOf("node-limit=3", "node-limit=4")),
        )) {
            assertFailsWith<PipelineConfigException> {
                SourceExecutionRequest(invocation, options, nodeBudget = budget)
            }
        }
        assertEquals(0L, budget.spent)
    }

    @Test
    fun `source execution should reject unknown options across source families`() {
        for (text in listOf(
            "(declare-const b Bool) (assert b)",
            "(declare-const x Real) (assert (> x 0))",
            "(declare-const x Real) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Real) (assert (= (sin x) 0))",
        )) {
            val invocation = prepareSource(admitSmt(text).source)

            val failure = assertFailsWith<PipelineConfigException> {
                SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf("unknown=1"))))
            }

            assertTrue("unknown" in assertNotNull(failure.message))
        }
    }

    // The settings only the application around a solve reads, given to the library instead.
    private fun assertRefusesCallerSettings(kind: SourceExecutionKind, text: String) {
        val invocation = prepareSource(admitSmt(text).source)
        assertEquals(kind, invocation.executionKind)
        for (options in listOf(
            ExecutionOptions(ExecutionOption.openBoundProof(false)),
            ExecutionOptions(ExecutionOption.presolveWorkLimit(5L)),
            ExecutionOptions.parse(listOf("presolve-work-limit=5")),
        )) {
            assertFailsWith<PipelineConfigException> {
                SourceSetup.execute(SourceExecutionRequest(invocation, options))
            }
        }
    }

    @Test
    fun `finite source execution should refuse the settings of the calling application`() {
        assertRefusesCallerSettings(SourceExecutionKind.FINITE, "(declare-const b Bool) (assert b)")
        // Refuted while its route was selected, so no plan is left to notice an unread setting.
        assertRefusesCallerSettings(
            SourceExecutionKind.REFUTED,
            "(declare-const x1 Int) (declare-const x2 Int) (declare-const x3 Int) (declare-const x4 Int) " +
                "(assert (= (+ x1 x2) 8)) (assert (= x1 (* 3 x3))) (assert (= x2 (* 6 x4)))",
        )
    }

    @Test
    fun `open linear source execution should refuse the settings of the calling application`() {
        assertRefusesCallerSettings(SourceExecutionKind.LINEAR, "(declare-const x Real) (assert (> x 0))")
    }

    @Test
    fun `explicit presolve policy should allow declined preparation to report unknown without config error`() {
        val unrepresentable = SmtLib.parse("(declare-const x (_ BitVec 10000000000)) (assert (= x x)) (check-sat)")
        val invocation =
            prepareSource(SourceAttachment(unrepresentable, ProblemSettings()), engine = FiniteEngine.MIXED)

        val request = SourceExecutionRequest(
            invocation,
            SourceExecutionPolicy(explicitPresolve = true),
            presolveConfig = PresolveConfig.DEFAULT,
        )

        assertEquals(TerminationReason.RepresentationDeclined, assertDeclined(SourceSetup.execute(request)))
    }
}
