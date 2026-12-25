package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertDeclined
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertQuadratic
import com.eignex.klause.solver.execution.assertTranscendental
import com.eignex.klause.solver.execution.assertTranscendentalOptimization
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.pipeline.integer.execute
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.transcendental.optimize
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.sourceQuadraticObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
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
import kotlin.time.Duration

internal val SUMMED_FACTORS = """
    var int: x;
    var int: y;
    var int: o;
    constraint int_times(x, y, 6);
    constraint int_lin_eq([1, 1, -1], [x, y, o], 0);
    solve satisfy;
""".trimIndent()

private val OPEN_PRODUCT = """
    var int: x;
    var int: y;
    var int: z;
    constraint int_times(x, y, z);
    solve satisfy;
""".trimIndent()

class NonlinearSourceExecutionTest : RuntimeInitializedTest() {
    private fun execute(request: SourceExecutionRequest) = SourceSetup.execute(request)

    // Decides a FlatZinc source at its default tolerance, with every undeclared integer bound open.
    private fun satisfy(text: String, nodeBudget: NodeBudget? = null): OpenTheoryResult =
        assertPolynomial(execute(openIntegerProductRequest(null, text.trimIndent(), nodeBudget)))

    // Optimizes the integer columns of a FlatZinc source under the same semantics.
    private fun optimize(
        text: String,
        objective: LongArray,
        nodeBudget: NodeBudget? = null,
        maximize: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): OpenTheoryOptimum {
        val request = openIntegerProductRequest(
            null, text.trimIndent(), nodeBudget, LinearObjective(intCoefficients = objective), maximize, cancellation,
        )
        return assertIs<OpenTheoryExecution.Optimize>(assertLinear(execute(request))).result
    }

    private fun trueFormula(
        objective: TranscendentalExpression? = null,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ) = TranscendentalProblem(
        TranscendentalFormula.Constant(true), emptyMap(), emptyMap(), emptyMap(), objective, sense,
    )

    @Test
    fun `numerical FlatZinc should refute a contradictory finite peer with floating LP authority`() {
        val request = openIntegerProductRequest(tolerance = null)

        val execution = execute(request)
        val result = assertIs<OpenTheoryResult.Unsat>(assertPolynomial(execution))

        assertEquals(0.0, result.stats.lp.exactFarkasRay.attempts.sum)
    }

    @Test
    fun `zero tolerance should retain the nonlinear integer peer refutation`() {
        val request = openIntegerProductRequest(SourceTolerance())

        val execution = execute(request)
        val result = assertIs<OpenTheoryResult.Unsat>(assertPolynomial(execution))

        assertTrue(result.stats.lp.exactFarkasRay.attempts.sum > 0.0)
    }

    @Test
    fun `numerical FlatZinc should find integral factors with open bounds`() {
        val result = satisfy(
            """
            var int: x;
            var int: y;
            constraint int_times(x, y, 6);
            solve satisfy;
            """,
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertEquals(6L, assignment.intValue(0).toLong() * assignment.intValue(1).toLong())
    }

    @Test
    fun `numerical open integers should accept a checked rounded real completion`() {
        val result = satisfy(
            """
            var int: x;
            var int: y;
            var 0.0..1.0: r;
            constraint int_times(x, y, 1);
            constraint float_lin_eq([3.0], [r], 1.0);
            solve satisfy;
            """,
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertTrue(kotlin.math.abs(3.0 * assignment.realValue(0).toDouble() - 1.0) <= 1e-7)
    }

    @Test
    fun `numerical open integers should respect the strict real source margin`() {
        val result = satisfy(
            """
            var int: x;
            var int: y;
            var 0.9999999..0.9999999: r;
            constraint int_times(x, y, 1);
            constraint float_lt(r, 1.0);
            solve satisfy;
            """,
            NodeBudget(12),
        )

        assertIs<OpenTheoryResult.Unknown>(result)
    }

    @Test
    fun `numerical open integer search should continue past a deferred finite peer`() {
        val result = satisfy(
            """
            var int: x;
            var 2..4: a;
            constraint int_pow(x, 2, a);
            constraint nvalue(2, [a,2,4]);
            solve satisfy;
            """,
        )

        val assignment = assertIs<OpenTheoryResult.Sat>(result).assignment
        assertEquals("4", assignment.intValue(1))
        assertTrue(assignment.intValue(0) in setOf("-2", "2"))
    }

    @Test
    fun `an exhausted open candidate allowance should leave the source undecided`() {
        val budget = NodeBudget(1)
        val result = satisfy(
            """
            var int: x;
            constraint int_pow(x, 2, 2);
            solve satisfy;
            """,
            budget,
        )

        assertIs<OpenTheoryResult.Unknown>(result)
        assertTrue(budget.exhausted())
    }

    @Test
    fun `numerical FlatZinc should satisfy an open product shared with a linear row`() {
        val result = satisfy(SUMMED_FACTORS)

        val assignment = assertIs<OpenTheoryResult.Sat>(result).assignment
        val (x, y, sum) = List(3) { assignment.intValue(it).toLong() }

        assertEquals(6L, x * y)
        assertEquals(sum, x + y)
    }

    @Test
    fun `numerical FlatZinc should optimize open factors beside a finite relation`() {
        val result = optimize(
            """
            var int: x;
            var int: y;
            var 1..3: a;
            var 1..3: b;
            constraint int_times(x, y, 6);
            constraint int_lin_eq([1, 1], [x, a], 5);
            constraint nvalue(1, [a, b]);
            solve satisfy;
            """,
            objective = longArrayOf(0L, 1L, 0L, 0L),
        )

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(result)
        assertEquals(listOf("3", "2", "2", "2"), List(4) { optimum.assignment.intValue(it) })
    }

    @Test
    fun `numerical FlatZinc should report an open product objective without a limit in both directions`() {
        for (maximize in listOf(false, true)) {
            val result = optimize(OPEN_PRODUCT, longArrayOf(0L, 0L, 1L), NodeBudget(64), maximize)

            val unbounded = assertIs<OpenTheoryOptimum.Unbounded>(result)
            val (x, y, z) = List(3) { unbounded.witness.intValue(it).toLong() }

            assertEquals(z, x * y)
        }
    }

    @Test
    fun `numerical FlatZinc should report a ray through a row coupled to an open product`() {
        val result = optimize(
            """
            var int: x;
            var int: y;
            var int: z;
            var int: w;
            constraint int_times(x, y, z);
            constraint int_lin_eq([1, 3], [z, w], 5);
            constraint int_lin_le([-1], [x], -2);
            solve satisfy;
            """,
            objective = longArrayOf(0L, 0L, 0L, 1L),
            nodeBudget = NodeBudget(64),
        )

        assertIs<OpenTheoryOptimum.Unbounded>(result)
    }

    @Test
    fun `numerical FlatZinc should keep a solution when only a curve improves an open objective`() {
        val result = optimize(
            """
            var int: x;
            var int: z;
            constraint int_times(x, x, z);
            solve satisfy;
            """,
            objective = longArrayOf(0L, 1L),
            nodeBudget = NodeBudget(12),
            maximize = true,
        )

        val best = assertIs<OpenTheoryOptimum.Bounded>(result)
        val (x, z) = List(2) { assertNotNull(best.incumbent).intValue(it).toLong() }

        assertEquals(z, x * x)
    }

    @Test
    fun `numerical FlatZinc should answer when its deadline passes inside a source check`() {
        var pollsLeft = 160
        val result = optimize(
            SUMMED_FACTORS, longArrayOf(0L, 0L, 1L), cancellation = ExecutionControl { pollsLeft-- <= 0 },
        )

        assertIs<OpenTheoryOptimum.Bounded>(result)
    }

    @Test
    fun `native polynomial execution should retain original source and captured preparation settings`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 1)) (assert (> x 0))",
        )
        val source = parsed.realSource()
        val settings = ProblemSettings(lpMaxTableauCells = 8192)
        val attachment = SourceAttachment(source, settings)
        val invocation = prepareSource(attachment)

        val result = execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { error("native formula constructed an unrelated finite consumer") },
            ),
        )

        val point = assertIs<OpenTheoryResult.Sat>(assertPolynomial(result)).assignment
        val arithmetic = AlgebraicArithmetic()
        assertEquals(
            0,
            arithmetic.compare(assertNotNull(point.algebraicRealValue(0)), arithmetic.rational(BigFraction.ONE)),
        )
        assertSame(source, result.invocation.source.originalSource)
        assertSame(source.semantics, result.semantics)
        assertSame(settings, attachment.settings)
        assertSame(settings, assertNotNull(assertNotNull(invocation.preparedPlan).model).settings)
        assertTrue(assertIs<RouteWork.Polynomial>(result.work).stats.workSpent > 0)
    }

    @Test
    fun `native mixed formulas should preserve interleaved integer and real output identities`() {
        val x = PolynomialExpression.Variable(SourceRealId(0))
        val n = PolynomialExpression.Variable(SourceRealId(1))
        val source = NonlinearIntegerProblem(
            PolynomialRealFormula.And(
                listOf(
                    PolynomialRealFormula.Atom(n, PolynomialRelation.EQ, PolynomialExpression.Constant.of(bigIntOf(2))),
                    PolynomialRealFormula.Atom(PolynomialExpression.Power(x, 2), PolynomialRelation.EQ, n),
                ),
            ),
            2,
            0,
            mapOf("n" to 1),
            mapOf("x" to 0),
            emptyMap(),
        )
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()))

        val result = execute(
            SourceExecutionRequest(invocation, NonlinearIntegerTheoryParams()),
        )

        val point = assertIs<OpenTheoryResult.Sat>(assertPolynomial(result)).assignment
        assertEquals("2", point.intValue(0))
        assertNotNull(point.algebraicRealValue(0))
        assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
        assertEquals(SourceExecutionKind.NONLINEAR_INTEGER, invocation.executionKind)
        assertFailsWith<IllegalArgumentException> { invocation.finiteShape() }
    }

    @Test
    fun `native polynomial maximization should retain exact coefficients and accepted publications`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Real) (assert (and (>= x 1) (<= x 2)))")
        val source = parsed.realSource()
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(SemanticRational.ofLong(3), x, x),
            ),
            SemanticRational.ofLong(7),
        )
        val invocation = prepareMaximum(SourceAttachment(source, ProblemSettings()), objective)
        val values = mutableListOf<BigFraction>()

        val result = assertQuadratic(
            SourceSetup.execute(
                SourceExecutionRequest(invocation),
                SourceExecutionCallbacks(onQuadraticIncumbent = {
                    values += assertNotNull(it.incumbent.value.rational)
                }),
            ),
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertEquals(BigFraction.ofLong(19), optimum.incumbent.value.rational)
        assertEquals(BigFraction.ofLong(19), values.last())
        assertSame(objective, invocation.sourceQuadraticObjective)
        assertSame(source, invocation.source.originalSource)
        assertNotNull(result.acceptedIncumbent)
    }

    private fun prepareMaximum(source: SourceAttachment, objective: QuadraticObjectiveSpec) = SourceSetup.prepare(
        SourceSetupRequest(source, FiniteEngine.BACKTRACK, objective, ObjectiveSense.MAXIMIZE),
    )

    @Test
    fun `native integer quadratic optimization should retain original integer objective coordinates`() {
        val source = NonlinearIntegerProblem(
            PolynomialRealFormula.Atom(
                PolynomialExpression.Variable(SourceRealId(0)),
                PolynomialRelation.EQ,
                PolynomialExpression.Constant.of(bigIntOf(2)),
            ),
            1,
            0,
            mapOf("n" to 0),
            emptyMap(),
            emptyMap(),
        )
        val n = QuadraticVariable.Int(SourceIntId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(QuadraticObjectiveTerm(SemanticRational.ONE, n, n)),
            SemanticRational.ofLong(7),
        )
        val invocation = prepareMaximum(SourceAttachment(source, ProblemSettings()), objective)

        val result = execute(
            SourceExecutionRequest(invocation, NonlinearIntegerTheoryParams()),
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(assertQuadratic(result).result)
        assertEquals(BigFraction.ofLong(11), optimum.incumbent.value.rational)
        assertEquals("2", optimum.incumbent.sample.exactIntValue(0).toString())
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertSame(source, invocation.source.originalSource)
    }

    @Test
    fun `a stopped native source should not resume with fresh function controls`() {
        val source = trueFormula()
        var stopped = false
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), cancellation = ExecutionControl { stopped },
        )
        stopped = true

        val first = execute(
            SourceExecutionRequest(invocation, TranscendentalTheoryParams()),
        )
        stopped = false
        val second = execute(
            SourceExecutionRequest(invocation, TranscendentalTheoryParams()),
        )

        for (result in listOf(first, second)) {
            val unknown = assertIs<OpenTheoryResult.Unknown>(assertTranscendental(result))
            assertEquals(TerminationReason.Cancelled, unknown.reason)
        }
        assertEquals(0L, assertIs<RouteWork.Transcendental>(second.work).workSpent)
    }

    @Test
    fun `a stopped native preparation should retain its source deadline without exporting a plan`() {
        val source = trueFormula()
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), cancellation = ExecutionControl.after(Duration.ZERO),
        )

        val result = execute(SourceExecutionRequest(invocation))

        assertNull(invocation.preparedPlan)
        assertEquals(TerminationReason.Timeout, assertDeclined(result))
        assertSame(source, result.invocation.source.originalSource)
    }

    @Test
    fun `zero native integer allowances should prevent arithmetic execution`() {
        val source = NonlinearIntegerProblem(
            PolynomialRealFormula.Constant(true),
            1,
            0,
            mapOf("n" to 0),
            emptyMap(),
            emptyMap(),
        )
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), engine = FiniteEngine.MIXED)
        val controls = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(maximumWork = 0),
            maximumCandidates = 0,
            maximumMoves = 0,
            nodeBudget = NodeBudget(0),
        )

        val result = execute(SourceExecutionRequest(invocation, controls, cores = 2))
        val native = OpenTheoryPipeline.execute(source.pipelineRequest(), controls, FiniteEngine.MIXED, cores = 2)

        assertEquals(
            assertIs<OpenTheoryResult.Unknown>(native.result).reason,
            assertIs<OpenTheoryResult.Unknown>(assertPolynomial(result)).reason,
        )
        val work = assertIs<RouteWork.Polynomial>(result.work)
        assertEquals(native.resource, work.resource)
        assertEquals(0L, native.stats.workSpent)
        assertEquals(0L, work.stats.workSpent)
    }

    @Test
    fun `zero native function work should retain the function resource result`() {
        val source = trueFormula()
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()))

        val result = execute(
            SourceExecutionRequest(
                invocation,
                TranscendentalTheoryParams(maximumWork = 0, maximumBits = 32, maximumDepth = 0),
            ),
        )

        val unknown = assertIs<OpenTheoryResult.Unknown>(assertTranscendental(result))
        assertEquals(TerminationReason.BudgetExhausted, unknown.reason)
        assertEquals(0L, assertIs<RouteWork.Transcendental>(result.work).workSpent)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `an unsupported embedded function objective should retain its original operation and sense`() {
        val source = trueFormula(
            objective = TranscendentalExpression.Function(
                TranscendentalFunction.EXP,
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(bigIntOf(7))),
            ),
            sense = ObjectiveSense.MAXIMIZE,
        )
        val invocation = prepareSource(
            SourceAttachment(source, ProblemSettings()), ExecutionOperation.OPTIMIZE, maximize = true,
        )

        val result = execute(SourceExecutionRequest(invocation))

        val outcome = assertIs<OpenTheoryOptimum.Bounded>(assertTranscendentalOptimization(result).result)
        assertEquals(TerminationReason.Unsupported, outcome.reason)
        assertNull(outcome.incumbent)
        assertEquals(ExecutionOperation.OPTIMIZE, result.invocation.operation)
        assertEquals(true, result.invocation.maximizeSourceObjective)
        assertEquals(0L, assertIs<RouteWork.Transcendental>(result.work).workSpent)
    }

    @Test
    fun `composed function optimization should decline shared clauses across cutoffs`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true), emptyMap(), emptyMap(), mapOf("b" to 0),
            objective = TranscendentalExpression.Constant(PolynomialExpression.Constant.of(bigIntOf(0))),
        ).withFactors(Problem.of(1, 0, emptyArray(), emptyArray()))
        var started = false
        val exchange = object : ClauseExchange {
            override fun onRestart(session: PropagationSession) = Unit
            override fun onSearchStart(session: PropagationSession) {
                started = true
            }
        }
        val strategy = PolynomialStrategyParams(backtrack = BacktrackParams(randomSeed = 0L, clauseExchange = exchange))

        val result = OpenTheoryPipeline.optimize(
            source.pipelineRequest(), TranscendentalTheoryParams(strategy = strategy), FiniteEngine.BACKTRACK,
        )

        assertEquals(TerminationReason.Unsupported, assertIs<OpenTheoryOptimum.Bounded>(result.result.result).reason)
        assertFalse(started)
    }

    @Test
    fun `native controls for a foreign source family should reject before worker execution`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Real) (assert (= (* x x) 1))")
        val source = parsed.realSource()
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()))

        assertFailsWith<IllegalArgumentException> {
            SourceSetup.execute(SourceExecutionRequest(invocation, TranscendentalTheoryParams()))
        }
    }

    @Test
    fun `native enumeration should decline without constructing a finite consumer`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Real) (assert (= (* x x) 1))")
        val source = parsed.realSource()
        val invocation = prepareSource(SourceAttachment(source, ProblemSettings()), ExecutionOperation.ENUMERATE)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { error("native enumeration constructed a finite consumer") }))

        assertEquals(TerminationReason.Unsupported, assertDeclined(result))
    }
}

internal fun openIntegerProductRequest(
    tolerance: SourceTolerance?,
    text: String = """
        var int: x;
        var int: y;
        var -10..10: a;
        var -10..10: b;
        var -10..10: c;
        constraint int_times(x, y, 6);
        constraint nvalue(2, [a,b,c]);
        constraint int_lin_le([1,1,1], [a,b,c], 0);
        constraint int_lin_le([-1,-1,-1], [a,b,c], -1);
        solve satisfy;
    """.trimIndent(),
    nodeBudget: NodeBudget? = null,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): SourceExecutionRequest {
    val source = parseFlatZinc(
        text,
        semanticOverrides = SemanticOverrides(
            undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open),
            feasibilityTolerance = tolerance,
        ),
    )
    val invocation = prepareSource(
        source.sourceAttachment(),
        if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
        objective = objective,
        maximize = maximize,
        boundCancellation = ExecutionControl { true },
    )
    val backtrack = BacktrackParams(
        randomSeed = 17,
        maxDecisions = 25,
        lpConfig = LpConfig.AGGRESSIVE,
        lpPlan = LpPlan(bounding = true),
    )
    return SourceExecutionRequest(
        invocation,
        NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(cancellation = cancellation,
                strategy = PolynomialStrategyParams(backtrack = backtrack)),
            nodeBudget = nodeBudget,
        ),
    )
}
