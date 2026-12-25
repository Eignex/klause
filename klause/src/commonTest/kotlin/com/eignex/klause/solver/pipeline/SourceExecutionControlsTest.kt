package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.freeIntegerSource
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SourceExecutionControlsTest {
    // A caller either supplies its own finite factory for the captured engine or relies on the resolved options.
    private fun executionRequest(
        invocation: PreparedSourceInvocation,
        options: ExecutionOptions,
        supplied: Boolean,
    ): SourceExecutionRequest {
        val factory = { shape: FiniteSolveShape ->
            SourceExecutionPolicy().finiteRequest(shape, invocation.request.engine, executionOptions = options)
        }
        return SourceExecutionRequest(invocation, options, finiteRequest = if (supplied) factory else null)
    }

    private fun SourceExecutionRequest.finite(): FiniteSolveRequest =
        assertNotNull(finiteRequest).invoke(invocation.finiteShape())

    private fun FiniteSolveRequest.scenario(kind: Kind) =
        buildPortfolioScenario(executionOptions.reader(), randomSeed, cores, kind, EngineMix.MIXED, defaultArms)

    @Test
    fun `resolved native controls should retain the captured invocation stop`() {
        var stopped = false
        val cancellation = ExecutionControl { stopped }
        val source = admitSmt("(declare-const x Real) (declare-const y Real) (assert (<= (+ x y) 1))").source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED, cancellation = cancellation)
        val request = SourceExecutionRequest(invocation, ExecutionOptions())

        stopped = true

        assertTrue(request.theory.cancellation())
    }

    @Test
    fun `incremental linear control should bind to ordinary source execution`() {
        val parsed = admitSmt("(declare-const x Real) (declare-const y Real) " +
            "(assert (<= (+ (* 2 x) (* 3 y)) 1))")
        val invocation = prepareSource(parsed.source)
        for ((options, expected) in listOf(emptyList<String>() to true,
            listOf("open-linear-incremental=true") to true, listOf("open-linear-incremental=false") to false)) {
            val request = SourceExecutionRequest(invocation, ExecutionOptions.parse(options))

            assertEquals(expected, request.theory.openLinearIncremental)
        }
    }

    @Test
    fun `companion and numerical repair limits should stop at the finite source boundary`() {
        for ((numerical, format) in listOf(false to SourceFormat.MPS, true to SourceFormat.MPS,
            true to SourceFormat.LP)) {
            val tolerance = if (numerical) SemanticRational.of(BIG_ONE, bigIntOf(10_000_000)) else SemanticRational.ZERO
            val source = LinearSourceProblem(
                listOf(sourceVariable("i", true, 0L, 1L), sourceVariable("r", false, 0L, 1L)),
                emptyList(),
                LinearSourceObjective(sourceTerms(1 to 1L)),
                SourceSemantics(format, feasibilityTolerance = SourceTolerance(absolute = tolerance)).resolve(),
            )
            val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)
            assertEquals(numerical, invocation.requestsNumericalJointRepair)
            assertEquals(!numerical, invocation.requestsFiniteNumericalCompanions)
            val options = ExecutionOptions.parse(listOf(
                "max-flips=11", "max-instructions=17", "source-lp-operations=4", "seed=7",
            ))
            for (supplied in listOf(false, true)) {
                val request = executionRequest(invocation, options, supplied)

                val scenario = request.finite().scenario(Kind.COP)

                assertEquals(11L, request.theory.maxFlips)
                assertEquals(17L, request.theory.maxInstructions)
                assertEquals(4, request.theory.sourceLpOperations)
                assertEquals(7L, scenario.seed)
            }
        }
    }

    @Test
    fun `finite execution should reject limits without an applicable companion`() {
        val source = admitSmt("(declare-const b Bool) (assert b)").source
        val invocation = prepareSource(source, engine = FiniteEngine.MIXED)
        for (pair in listOf("max-flips=1", "max-instructions=1", "alns-iterations=1", "source-lp-operations=4",
            "source-cuts=false")) {
            val options = ExecutionOptions.parse(listOf(pair))
            for (supplied in listOf(false, true)) {
                val finite = executionRequest(invocation, options, supplied).finite()

                assertFailsWith<PipelineConfigException> { finite.scenario(Kind.CSP) }
            }
        }
    }

    @Test
    fun `ordinary source cut controls should configure companions without changing the finite recipe`() {
        val source = LinearSourceProblem(listOf(
            sourceVariable("i", true, 0L, 1L),
            sourceVariable("r", false, 0L, 1L),
        ), emptyList(), LinearSourceObjective(sourceTerms(1 to 1L)))
        for ((supplied, options, expected) in listOf(
            Triple(false, emptyList<String>(), true),
            Triple(true, emptyList<String>(), true),
            Triple(false, listOf("source-cuts=false"), false),
            Triple(true, listOf("source-cuts=false"), false),
        )) {
            val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED)
            val request = executionRequest(invocation, ExecutionOptions.parse(options), supplied)

            val scenario = request.finite().scenario(Kind.COP)

            assertTrue(invocation.requestsFiniteNumericalCompanions)
            assertEquals(expected, request.theory.sourceCuts)
            assertFalse(scenario.explicitArms)
            assertEquals(4_000L, scenario.companionActiveMillis)
        }
    }

    @Test
    fun `incremental linear control should leave finite source solving available`() {
        val source = admitSmt("(declare-const b Bool) (assert b)").source
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK, FiniteEngine.MIXED)) {
            for (enabled in listOf(false, true)) {
                for (applicationFactory in listOf(false, true)) {
                    val invocation = prepareSource(source, engine = engine)
                    val options = ExecutionOptions.parse(listOf("open-linear-incremental=$enabled"))
                    val request = executionRequest(invocation, options, applicationFactory)

                    val result = assertFinite(SourceSetup.execute(request))

                    assertEquals(FiniteSolveVerdict.SAT,
                        assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
                }
            }
        }
    }

    @Test
    fun `finite source execution should reject malformed incremental linear controls`() {
        val invocation = prepareSource(
            admitSmt("(declare-const b Bool) (assert b)").source, engine = FiniteEngine.MIXED,
        )

        val failure = assertFailsWith<PipelineConfigException> {
            SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf("open-linear-incremental=invalid")))
        }

        assertTrue("open-linear-incremental" in assertNotNull(failure.message))
    }

    @Test
    fun `retired numerical resolution settings should be rejected during source setup`() {
        val invocation = prepareSource(freeIntegerSource(), engine = FiniteEngine.FIXED)
        val settings = listOf(
            ExecutionOptions.parse(listOf("source-refutation-resolution=true")),
            ExecutionOptions.parse(listOf("source-refutation-resolution=false")),
        )
        for (options in settings) {
            val failure = assertFailsWith<PipelineConfigException> { SourceExecutionRequest(invocation, options) }

            assertTrue("source-refutation-resolution" in assertNotNull(failure.message))
        }
    }

    @Test
    fun `portfolio progress control should leave non finite source solving available`() {
        val cases = listOf(
            freeIntegerSource() to SourceExecutionKind.LINEAR,
            admitSmt("(declare-const x Real) (assert (> x 0))").source to SourceExecutionKind.LINEAR,
            admitSmt("(declare-const x Real) (assert (= (* x x) 2))").source to SourceExecutionKind.POLYNOMIAL,
            admitSmt("(declare-const x Int) (assert (= (* x x) 2))").source to
                SourceExecutionKind.NONLINEAR_INTEGER,
            admitSmt("(declare-const x Real) (assert (= (sin x) 0))").source to SourceExecutionKind.FUNCTIONS,
        )
        for ((source, expectedKind) in cases) {
            for (enabled in listOf(false, true)) {
                val invocation = prepareSource(source, engine = FiniteEngine.MIXED)
                val options = ExecutionOptions.parse(listOf("node-limit=5000", "portfolio-progress=$enabled"))

                val request = SourceExecutionRequest(invocation, options)

                assertEquals(expectedKind, invocation.executionKind)
                assertEquals(5000L, request.nodeBudget?.limit)
            }
        }
        val invocation = prepareSource(freeIntegerSource(), engine = FiniteEngine.MIXED)
        val request = SourceExecutionRequest(
            invocation, ExecutionOptions.parse(listOf("node-limit=5000", "portfolio-progress=false")),
        )

        assertLinear(SourceSetup.execute(request))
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
    fun `source option binding should retain the containing ledger across native families`() {
        val sources = listOf(
            "(declare-const x Real) (assert (> x 0))",
            "(declare-const x Real) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Real) (assert (= (sin x) 0))",
        ).map { admitSmt(it).source } + freeIntegerSource()
        val budget = NodeBudget(3)
        budget.spend()
        for (source in sources) {
            val invocation = prepareSource(source)

            val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = budget)

            assertSame(budget, request.nodeBudget)
            assertSame(budget, request.theory.nodeBudget)
            assertSame(budget, request.polynomial.strategy.backtrack.nodeBudget)
            assertSame(budget, request.polynomial.strategy.localSearch.nodeBudget)
            request.nonlinearInteger?.let { assertSame(budget, it.nodeBudget) }
            request.transcendental?.let { assertSame(budget, it.nodeBudget) }
            assertEquals(1L, budget.spent)
        }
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
    fun `source native zero work should stop arithmetic without spending the node ledger`() {
        val source = admitSmt("(declare-const x Real) (assert (= (* x x) 2))").source
        val invocation = prepareSource(source)
        val request = SourceExecutionRequest(invocation, ExecutionOptions(
            ExecutionOption.nodeLimit(7L), ExecutionOption.nraWorkLimit(0L),
        ))

        val execution = assertPolynomial(SourceSetup.execute(request))

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(execution).reason)
        assertEquals(0L, request.nodeBudget?.spent)
    }

    @Test
    fun `source option seeds should bind the same default and override to every strategy`() {
        val source = admitSmt("(declare-const x Real) (assert (= (* x x) 2))").source
        for ((options, fallback, expected) in listOf(
            Triple(ExecutionOptions(), null, 0L),
            Triple(ExecutionOptions(), 19L, 19L),
            Triple(ExecutionOptions(ExecutionOption.seed(-7L)), 19L, -7L),
        )) {
            val invocation = prepareSource(source, engine = FiniteEngine.MIXED)

            val request = SourceExecutionRequest(invocation, options, randomSeed = fallback)

            assertEquals(expected, request.theory.randomSeed)
            assertEquals(expected, request.polynomial.strategy.backtrack.randomSeed)
            assertEquals(expected, request.polynomial.strategy.localSearch.randomSeed)
        }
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
    fun `a finite application factory should not replace the containing node ledger`() {
        val source = admitSmt("(declare-const b Bool) (assert b)").source
        val invocation = prepareSource(source)
        val foreign = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = NodeBudget(4))
        val budget = NodeBudget(4)
        val request = SourceExecutionRequest(
            invocation, ExecutionOptions(), nodeBudget = budget, finiteRequest = foreign.finiteRequest,
        )

        assertFailsWith<IllegalArgumentException> { SourceSetup.execute(request) }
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
            ExecutionOptions(ExecutionOption.lpPricing(LpZeroObjectivePricing.LARGEST_PIVOT)),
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
    fun `default finite source controls should retain the selected engine and containing allowance`() {
        val source = admitSmt("(declare-const b Bool) (assert b)").source
        for (engine in FiniteEngine.entries) {
            val invocation = prepareSource(source, engine = engine)
            val budget = NodeBudget(4)

            val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = budget)
            val finite = request.finite()

            assertEquals(engine, finite.engine)
            assertSame(invocation, finite.shape.sourceInvocation)
            assertSame(budget, finite.nodeBudget)
            assertEquals(0L, finite.randomSeed)
            assertEquals(0L, finite.executionOptions.reader()[ExecutionOption.seed])
        }
    }

    @Test
    fun `polynomial strategy controls should reach the finite workers`() {
        val options = ExecutionOptions.parse(listOf(
            "max-decisions=3", "max-flips=7", "max-instructions=11", "alns-iterations=2",
        ))

        val invocation = prepareSource(admitSmt("(declare-const x Real) (assert (= (* x x) 2))").source)
        val params = SourceExecutionRequest(invocation, options, randomSeed = 17).polynomial.strategy

        assertEquals(17L, params.backtrack.randomSeed)
        assertEquals(17L, params.localSearch.randomSeed)
        assertEquals(3L, params.backtrack.maxDecisions)
        assertEquals(7L, params.localSearch.maxFlips)
        assertEquals(11L, params.localSearch.maxInstructions)
        assertEquals(2, params.alnsIterations)
    }

    @Test
    fun `nonlinear source controls should retain explicit candidate and move allowances`() {
        val options = ExecutionOptions.parse(listOf("nia-candidates=7", "nia-moves=11", "nra-work-limit=128"))

        val invocation = prepareSource(admitSmt("(declare-const x Int) (assert (= (* x x) 2))").source)
        val params = assertNotNull(SourceExecutionRequest(invocation, options).nonlinearInteger)

        assertEquals(7L, params.maximumCandidates)
        assertEquals(11L, params.maximumMoves)
        assertEquals(128L, params.polynomial.maximumWork)
    }
}
