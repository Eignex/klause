package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.smtlib.SmtLib
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.solver.result.TerminationReason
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
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class SourceExecutionControlsTest {
    @Test
    fun `source binding should retain a shared live deadline when it is rearmed`() {
        val clock = TestTimeSource()
        var current = ExecutionControl.until(clock.markNow() + 1.seconds)
        val later = ExecutionControl.until(clock.markNow() + 3.seconds)
        val stop = object : ExecutionControl() {
            override fun isCancelled() = current()
            override fun deadline() = current.deadline()
        }
        val source = SmtLib.parse("(declare-const x Real) (declare-const y Real) (assert (<= (+ x y) 1))").source
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(source, ExecutionOperation.SATISFY, FiniteEngine.MIXED, cancellation = stop),
        )
        val params = TheoryParams(timeout = stop).boundTo(invocation)

        current = later
        clock += 2.seconds

        assertFalse(params.timeout())
    }

    @Test
    fun `source binding should retain an independent earlier timeout`() {
        val clock = TestTimeSource()
        val stop = ExecutionControl.until(clock.markNow() + 3.seconds)
        val source = SmtLib.parse("(declare-const x Real) (declare-const y Real) (assert (<= (+ x y) 1))").source
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(source, ExecutionOperation.SATISFY, FiniteEngine.MIXED, cancellation = stop),
        )
        val params = TheoryParams(timeout = ExecutionControl.until(clock.markNow() + 1.seconds)).boundTo(invocation)

        clock += 2.seconds

        assertTrue(params.timeout())
    }

    @Test
    fun `resolved native controls should retain the captured invocation stop`() {
        var stopped = false
        val cancellation = ExecutionControl { stopped }
        val source = SmtLib.parse("(declare-const x Real) (declare-const y Real) (assert (<= (+ x y) 1))").source
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                source, ExecutionOperation.SATISFY, FiniteEngine.MIXED, cancellation = cancellation,
            ),
        )
        val request = SourceExecutionRequest(invocation, ExecutionOptions())

        stopped = true

        assertTrue(request.theory.cancellation())
    }

    @Test
    fun `incremental linear control should bind to ordinary source execution`() {
        val parsed = SmtLib.parse("(declare-const x Real) (declare-const y Real) " +
            "(assert (<= (+ (* 2 x) (* 3 y)) 1))")
        val invocation = SourceSetup.prepare(SourceSetupRequest(parsed.source,
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK))
        for ((options, expected) in listOf(emptyList<String>() to true,
            listOf("open-linear-incremental=true") to true, listOf("open-linear-incremental=false") to false)) {
            val request = SourceExecutionRequest(invocation, ExecutionOptions.parse(options))

            assertEquals(expected, request.theory.openLinearIncremental)
        }
    }

    @Test
    fun `companion and numerical repair limits should stop at the finite source boundary`() {
        for (numerical in listOf(false, true)) {
            val tolerance = if (numerical) SemanticRational.of(BIG_ONE, bigIntOf(10_000_000)) else SemanticRational.ZERO
            val source = LinearSourceProblem(
                listOf(
                    LinearSourceVariable("i", true, SemanticRational.ZERO, SemanticRational.ONE),
                    LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE),
                ),
                emptyList(),
                LinearSourceObjective(listOf(LinearSourceTerm(1, SemanticRational.ONE))),
                SourceSemantics(SourceFormat.MPS,
                    feasibilityTolerance = SourceTolerance(absolute = tolerance)).resolve(),
            )
            val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED))
            assertEquals(numerical, invocation.requestsNumericalJointRepair)
            assertEquals(!numerical, invocation.requestsFiniteNumericalCompanions)
            val options = ExecutionOptions.parse(listOf(
                "max-flips=11", "max-instructions=17", "source-lp-operations=4", "seed=7",
            ))
            for (supplied in listOf(false, true)) {
                val request = SourceExecutionRequest(invocation, options, finiteRequest = if (supplied) {
                    { shape ->
                        SourceExecutionPolicy().finiteRequest(shape, FiniteEngine.MIXED, executionOptions = options)
                    }
                } else null)
                val finite = assertNotNull(request.finiteRequest).invoke(invocation.finiteShape())

                val scenario = buildPortfolioScenario(finite.executionOptions.reader(), finite.randomSeed,
                    finite.cores, Kind.COP, EngineMix.MIXED, finite.defaultArms)

                assertEquals(11L, request.theory.maxFlips)
                assertEquals(17L, request.theory.maxInstructions)
                assertEquals(4, request.theory.sourceLpOperations)
                assertEquals(7L, scenario.seed)
            }
        }
    }

    @Test
    fun `finite execution should reject limits without an applicable companion`() {
        val source = SmtLib.parse("(declare-const b Bool) (assert b)").source
        val invocation = SourceSetup.prepare(SourceSetupRequest(source, ExecutionOperation.SATISFY, FiniteEngine.MIXED))
        for (pair in listOf("max-flips=1", "max-instructions=1", "alns-iterations=1", "source-lp-operations=4",
            "source-cuts=false")) {
            val options = ExecutionOptions.parse(listOf(pair))
            for (supplied in listOf(false, true)) {
                val request = SourceExecutionRequest(invocation, options, finiteRequest = if (supplied) {
                    { shape ->
                        SourceExecutionPolicy().finiteRequest(shape, FiniteEngine.MIXED, executionOptions = options)
                    }
                } else null)
                val finite = assertNotNull(request.finiteRequest).invoke(invocation.finiteShape())

                assertFailsWith<PipelineConfigException> {
                    buildPortfolioScenario(finite.executionOptions.reader(), finite.randomSeed,
                        finite.cores, Kind.CSP, EngineMix.MIXED, finite.defaultArms)
                }
            }
        }
    }

    @Test
    fun `ordinary source cut controls should configure companions without changing the finite recipe`() {
        val source = LinearSourceProblem(listOf(
            LinearSourceVariable("i", true, SemanticRational.ZERO, SemanticRational.ONE),
            LinearSourceVariable("r", false, SemanticRational.ZERO, SemanticRational.ONE),
        ), emptyList(), LinearSourceObjective(listOf(LinearSourceTerm(1, SemanticRational.ONE))))
        for ((supplied, options, expected) in listOf(
            Triple(false, emptyList<String>(), true),
            Triple(true, emptyList<String>(), true),
            Triple(false, listOf("source-cuts=false"), false),
            Triple(true, listOf("source-cuts=false"), false),
        )) {
            val invocation = SourceSetup.prepare(SourceSetupRequest(SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE, FiniteEngine.MIXED))
            val executionOptions = ExecutionOptions.parse(options)
            val request = SourceExecutionRequest(invocation, executionOptions, finiteRequest = if (supplied) {
                { shape ->
                    SourceExecutionPolicy().finiteRequest(shape, FiniteEngine.MIXED,
                        executionOptions = executionOptions)
                }
            } else null)
            val finite = assertNotNull(request.finiteRequest).invoke(invocation.finiteShape())

            val scenario = buildPortfolioScenario(finite.executionOptions.reader(), finite.randomSeed,
                finite.cores, Kind.COP, EngineMix.MIXED, finite.defaultArms)

            assertTrue(invocation.requestsFiniteNumericalCompanions)
            assertEquals(expected, request.theory.sourceCuts)
            assertFalse(scenario.explicitArms)
            assertEquals(4_000L, scenario.companionActiveMillis)
        }
    }

    @Test
    fun `incremental linear control should leave finite source solving available`() {
        val source = SmtLib.parse("(declare-const b Bool) (assert b)").source
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK, FiniteEngine.MIXED)) {
            for (enabled in listOf(false, true)) {
                for (applicationFactory in listOf(false, true)) {
                    val invocation = SourceSetup.prepare(SourceSetupRequest(source, ExecutionOperation.SATISFY, engine))
                    val options = ExecutionOptions.parse(listOf("open-linear-incremental=$enabled"))
                    val request = SourceExecutionRequest(invocation, options,
                        finiteRequest = if (applicationFactory) { shape ->
                            SourceExecutionPolicy().finiteRequest(shape, engine, executionOptions = options)
                        } else null)

                    val result = assertIs<SourceExecutionResult.Finite>(SourceSetup.execute(request))

                    assertEquals(FiniteSolveVerdict.SAT,
                        assertIs<FiniteSolveOutcome.Completed>(result.result.outcome).verdict)
                }
            }
        }
    }

    @Test
    fun `finite source execution should reject malformed incremental linear controls`() {
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SmtLib.parse("(declare-const b Bool) (assert b)").source,
            ExecutionOperation.SATISFY, FiniteEngine.MIXED,
        ))

        val failure = assertFailsWith<PipelineConfigException> {
            SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf("open-linear-incremental=invalid")))
        }

        assertTrue("open-linear-incremental" in assertNotNull(failure.message))
    }

    @Test
    fun `retired numerical resolution settings should be rejected during source setup`() {
        val source = SourceAttachment(
            LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.FIXED,
        ))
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
            SourceAttachment(
                LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()),
                ProblemSettings(),
            ) to SourceExecutionKind.LINEAR,
            SmtLib.parse("(declare-const x Real) (assert (> x 0))").source to SourceExecutionKind.LINEAR,
            SmtLib.parse("(declare-const x Real) (assert (= (* x x) 2))").source to SourceExecutionKind.POLYNOMIAL,
            SmtLib.parse("(declare-const x Int) (assert (= (* x x) 2))").source to
                SourceExecutionKind.NONLINEAR_INTEGER,
            SmtLib.parse("(declare-const x Real) (assert (= (sin x) 0))").source to SourceExecutionKind.FUNCTIONS,
        )
        for ((source, expectedKind) in cases) {
            for (enabled in listOf(false, true)) {
                val invocation = SourceSetup.prepare(SourceSetupRequest(
                    source, ExecutionOperation.SATISFY, FiniteEngine.MIXED,
                ))
                val options = ExecutionOptions.parse(listOf("node-limit=5000", "portfolio-progress=$enabled"))

                val request = SourceExecutionRequest(invocation, options)

                assertEquals(expectedKind, SourceSetup.executionKind(invocation))
                assertEquals(5000L, request.nodeBudget?.limit)
            }
        }
        val linear = SourceAttachment(
            LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()),
            ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            linear, ExecutionOperation.SATISFY, FiniteEngine.MIXED,
        ))
        val request = SourceExecutionRequest(
            invocation, ExecutionOptions.parse(listOf("node-limit=5000", "portfolio-progress=false")),
        )

        assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
    }

    @Test
    fun `open linear execution should reject malformed portfolio progress controls`() {
        val source = SourceAttachment(
            LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.MIXED,
        ))
        assertEquals(SourceExecutionKind.LINEAR, SourceSetup.executionKind(invocation))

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
        ).map { SmtLib.parse(it).source } + SourceAttachment(
            LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
        )
        val budget = NodeBudget(3)
        budget.spend()
        for (source in sources) {
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
            ))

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
        val source = SmtLib.parse("(declare-const x Real) (assert (> x 0))").source
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))

        val request = SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf(
            "node-limit=0", "open-work-limit=unlimited",
        )))
        val result = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))

        assertEquals(0L, assertNotNull(request.nodeBudget).limit)
        assertEquals(Long.MAX_VALUE, request.theory.openWorkLimit)
        assertIs<OpenTheoryResult.Sat>(assertIs<OpenTheoryExecution.Satisfy>(result.result).result)
        assertEquals(0L, request.nodeBudget.spent)
    }

    @Test
    fun `native source unlimited limits should preserve their native sentinels`() {
        val source = SmtLib.parse("(declare-const x Int) (assert (= (* x x) 2))").source
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))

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
        val source = SmtLib.parse("(declare-const x Real) (assert (= (* x x) 2))").source
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        val request = SourceExecutionRequest(invocation, ExecutionOptions(
            ExecutionOption.nodeLimit(7L), ExecutionOption.nraWorkLimit(0L),
        ))

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request)).result

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(execution.result).reason)
        assertEquals(0L, request.nodeBudget?.spent)
    }

    @Test
    fun `source option seeds should bind the same default and override to every strategy`() {
        val source = SmtLib.parse("(declare-const x Real) (assert (= (* x x) 2))").source
        for ((options, fallback, expected) in listOf(
            Triple(ExecutionOptions(), null, 0L),
            Triple(ExecutionOptions(), 19L, 19L),
            Triple(ExecutionOptions(ExecutionOption.seed(-7L)), 19L, -7L),
        )) {
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                source, ExecutionOperation.SATISFY, FiniteEngine.MIXED,
            ))

            val request = SourceExecutionRequest(invocation, options, randomSeed = fallback)

            assertEquals(expected, request.theory.randomSeed)
            assertEquals(expected, request.polynomial.strategy.backtrack.randomSeed)
            assertEquals(expected, request.polynomial.strategy.localSearch.randomSeed)
        }
    }

    @Test
    fun `source options should reject conflicting containing allowances`() {
        val source = SmtLib.parse("(declare-const x Real) (assert (> x 0))").source
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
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
        val source = SmtLib.parse("(declare-const b Bool) (assert b)").source
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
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
            val invocation = SourceSetup.prepare(SourceSetupRequest(
                SmtLib.parse(text).source,
                ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
            ))

            val failure = assertFailsWith<PipelineConfigException> {
                SourceSetup.execute(SourceExecutionRequest(invocation, ExecutionOptions.parse(listOf("unknown=1"))))
            }

            assertTrue("unknown" in assertNotNull(failure.message))
        }
    }

    @Test
    fun `default finite source controls should retain the selected engine and containing allowance`() {
        val source = SmtLib.parse("(declare-const b Bool) (assert b)").source
        for (engine in FiniteEngine.entries) {
            val invocation = SourceSetup.prepare(SourceSetupRequest(source, ExecutionOperation.SATISFY, engine))
            val budget = NodeBudget(4)

            val request = SourceExecutionRequest(invocation, ExecutionOptions(), nodeBudget = budget)
            val finite = assertNotNull(request.finiteRequest).invoke(invocation.finiteShape())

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

        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SmtLib.parse("(declare-const x Real) (assert (= (* x x) 2))").source,
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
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

        val invocation = SourceSetup.prepare(SourceSetupRequest(
            SmtLib.parse("(declare-const x Int) (assert (= (* x x) 2))").source,
            ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
        ))
        val params = assertNotNull(SourceExecutionRequest(invocation, options).nonlinearInteger)

        assertEquals(7L, params.maximumCandidates)
        assertEquals(11L, params.maximumMoves)
        assertEquals(128L, params.polynomial.maximumWork)
    }
}
