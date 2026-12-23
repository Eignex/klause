package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.smtLibSemantics
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticCoefficient
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticOverrides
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
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.TerminationReason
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

private val SUMMED_FACTORS = """
    var int: x;
    var int: y;
    var int: o;
    constraint int_times(x, y, 6);
    constraint int_lin_eq([1, 1, -1], [x, y, o], 0);
    solve satisfy;
""".trimIndent()

class NativeSourceExecutionTest : RuntimeInitializedTest() {
    @Test
    fun `numerical FlatZinc should refute a contradictory finite peer with floating LP authority`() {
        val request = openIntegerProductRequest(tolerance = null)

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
        val result = assertIs<OpenTheoryResult.Unsat>(execution.result.result)

        assertEquals(0.0, result.stats.lp.exactFarkasRay.attempts.sum)
    }

    @Test
    fun `zero tolerance should retain the nonlinear integer peer refutation`() {
        val request = openIntegerProductRequest(SourceTolerance())

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))

        val result = assertIs<OpenTheoryResult.Unsat>(execution.result.result)

        assertTrue(result.stats.lp.exactFarkasRay.attempts.sum > 0.0)
    }

    @Test
    fun `numerical FlatZinc should find integral factors with open bounds`() {
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            var int: y;
            constraint int_times(x, y, 6);
            solve satisfy;
            """.trimIndent(),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment

        assertEquals(6L, assignment.intValue(0).toLong() * assignment.intValue(1).toLong())
    }

    @Test
    fun `numerical open integers should accept a checked rounded real completion`() {
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            var int: y;
            var 0.0..1.0: r;
            constraint int_times(x, y, 1);
            constraint float_lin_eq([3.0], [r], 1.0);
            solve satisfy;
            """.trimIndent(),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment

        assertTrue(kotlin.math.abs(3.0 * assignment.realValue(0).toDouble() - 1.0) <= 1e-7)
    }

    @Test
    fun `numerical open integers should respect the strict real source margin`() {
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            var int: y;
            var 0.9999999..0.9999999: r;
            constraint int_times(x, y, 1);
            constraint float_lt(r, 1.0);
            solve satisfy;
            """.trimIndent(),
            NodeBudget(12),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))

        assertIs<OpenTheoryResult.Unknown>(execution.result.result)
    }

    @Test
    fun `numerical open integer search should continue past a deferred finite peer`() {
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            var 2..4: a;
            constraint int_pow(x, 2, a);
            constraint nvalue(2, [a,2,4]);
            solve satisfy;
            """.trimIndent(),
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment

        assertEquals("4", assignment.intValue(1))
        assertTrue(assignment.intValue(0) in setOf("-2", "2"))
    }

    @Test
    fun `an exhausted open candidate allowance should leave the source undecided`() {
        val budget = NodeBudget(1)
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            constraint int_pow(x, 2, 2);
            solve satisfy;
            """.trimIndent(),
            budget,
        )

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))

        assertIs<OpenTheoryResult.Unknown>(execution.result.result)
        assertTrue(budget.exhausted())
    }

    @Test
    fun `numerical FlatZinc should satisfy an open product shared with a linear row`() {
        val request = openIntegerProductRequest(null, SUMMED_FACTORS)

        val execution = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
        val assignment = assertIs<OpenTheoryResult.Sat>(execution.result.result).assignment
        val (x, y, sum) = List(3) { assignment.intValue(it).toLong() }

        assertEquals(6L, x * y)
        assertEquals(sum, x + y)
    }

    @Test
    fun `numerical FlatZinc should optimize over open integer factors in both directions`() {
        for ((maximize, expected) in listOf(false to -7L, true to 7L)) {
            val request = openIntegerProductRequest(
                null, SUMMED_FACTORS, objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L)),
                maximize = maximize,
            )

            val execution = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
            val optimum = assertIs<OpenTheoryOptimum.Optimal>(
                assertIs<OpenTheoryExecution.Optimize>(execution.result).result)

            assertEquals(expected.toString(), optimum.assignment.intValue(2))
        }
    }

    @Test
    fun `numerical FlatZinc should optimize open factors beside a finite relation`() {
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            var int: y;
            var 1..3: a;
            var 1..3: b;
            constraint int_times(x, y, 6);
            constraint int_lin_eq([1, 1], [x, a], 5);
            constraint nvalue(1, [a, b]);
            solve satisfy;
            """.trimIndent(),
            objective = LinearObjective(intCoefficients = longArrayOf(0L, 1L, 0L, 0L)),
        )

        val execution = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<OpenTheoryExecution.Optimize>(execution.result).result)

        assertEquals(listOf("3", "2", "2", "2"), List(4) { optimum.assignment.intValue(it) })
    }

    @Test
    fun `numerical FlatZinc should keep a solution when an open product objective has no limit`() {
        val request = openIntegerProductRequest(
            null,
            """
            var int: x;
            var int: y;
            var int: z;
            constraint int_times(x, y, z);
            solve satisfy;
            """.trimIndent(),
            NodeBudget(12),
            objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L)),
        )

        val execution = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
        val best = assertIs<OpenTheoryOptimum.Bounded>(
            assertIs<OpenTheoryExecution.Optimize>(execution.result).result)
        val (x, y, z) = List(3) { assertNotNull(best.incumbent).intValue(it).toLong() }

        assertEquals(z, x * y)
    }

    @Test
    fun `numerical FlatZinc should prove optima that relaxation rounding or a domain hole obscures`() {
        val rounded = """
            var int: x;
            var int: y;
            var int: o;
            constraint int_times(x, y, 6);
            constraint int_lin_eq([1000000000001, 1000000000000, -1], [x, y, o], 0);
            constraint int_lin_le([-1], [x], -1);
            solve satisfy;
        """.trimIndent()
        val hole = """
            var int: x;
            var int: y;
            var {1, 2, 5, 9}: a;
            constraint int_times(x, y, 12);
            constraint int_lin_eq([1, -1], [x, a], 0);
            solve satisfy;
        """.trimIndent()
        for ((text, objective, expected) in listOf(Triple(rounded, 2, 5000000000002L), Triple(hole, 1, 6L))) {
            val request = openIntegerProductRequest(
                null, text, objective = LinearObjective(intCoefficients = LongArray(3) {
                    if (it ==
                        objective) 1 else 0
                }),
            )

            val execution = assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
            val optimum = assertIs<OpenTheoryOptimum.Optimal>(
                assertIs<OpenTheoryExecution.Optimize>(execution.result).result)

            assertEquals(expected.toString(), optimum.assignment.intValue(objective))
        }
    }

    @Test
    fun `numerical FlatZinc should answer when stopped at any point of an open product search`() {
        for (polls in 1..400 step 13) {
            var left = polls
            val request = openIntegerProductRequest(
                null, SUMMED_FACTORS, objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 1L)),
                cancellation = ExecutionControl { left-- <= 0 },
            )

            assertIs<SourceExecutionResult.Linear>(SourceSetup.execute(request))
        }
    }

    private fun openIntegerProductRequest(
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
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                source.sourceAttachment(),
                if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK, objective, maximize, boundCancellation = ExecutionControl { true },
            ),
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

    @Test
    fun `native polynomial execution should retain original source and captured preparation settings`() {
        val parsed = SmtLibPolynomial.parse(
            "(declare-const x Real) (assert (= (* x x) 1)) (assert (> x 0))",
        )
        val source = PolynomialRealProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.sourceRealCount,
            parsed.sourceBoolCount,
            parsed.realVarNames,
            parsed.boolVarNames,
            smtLibSemantics.resolve(),
        )
        val settings = ProblemSettings(lpMaxTableauCells = 8192)
        val attachment = SourceAttachment(source, settings)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                attachment,
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )

        val result = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    finiteRequest = { error("native formula constructed an unrelated finite consumer") },
                ),
            ),
        )

        val point = assertIs<OpenTheoryResult.Sat>(result.result.result).assignment
        val arithmetic = AlgebraicArithmetic()
        assertEquals(
            0,
            arithmetic.compare(assertNotNull(point.algebraicRealValue(0)), arithmetic.rational(BigFraction.ONE)),
        )
        assertSame(source, result.invocation.source.originalSource)
        assertSame(source.semantics, result.semantics)
        assertSame(settings, attachment.settings)
        assertSame(settings, assertNotNull(assertNotNull(invocation.preparedPlan).model).settings)
        assertTrue(result.result.stats.workSpent > 0)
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
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )

        val result = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    NonlinearIntegerTheoryParams(),
                ),
            ),
        )

        val point = assertIs<OpenTheoryResult.Sat>(result.result.result).assignment
        assertEquals("2", point.intValue(0))
        assertNotNull(point.algebraicRealValue(0))
        assertSame(source, assertNotNull(invocation.preparedPlan).originalSource)
        assertEquals(SourceExecutionKind.NONLINEAR_INTEGER, SourceSetup.executionKind(invocation))
        assertFailsWith<IllegalArgumentException> { invocation.finiteShape() }
    }

    @Test
    fun `native polynomial maximization should retain exact coefficients and accepted publications`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Real) (assert (and (>= x 1) (<= x 2)))")
        val source = PolynomialRealProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.sourceRealCount,
            parsed.sourceBoolCount,
            parsed.realVarNames,
            parsed.boolVarNames,
            smtLibSemantics.resolve(),
        )
        val x = QuadraticVariable.Real(SourceRealId(0))
        val objective = QuadraticObjectiveSpec(
            listOf(
                QuadraticObjectiveTerm(QuadraticCoefficient.ofLong(3), x, x),
            ),
            QuadraticCoefficient.ofLong(7),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                FiniteEngine.BACKTRACK,
                objective,
                ObjectiveSense.MAXIMIZE,
            ),
        )
        val values = mutableListOf<BigFraction>()

        val result = assertIs<SourceExecutionResult.Quadratic>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation),
                SourceExecutionCallbacks(onQuadraticIncumbent = {
                    values += assertNotNull(it.incumbent.value.rational)
                }),
            ),
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertEquals(BigFraction.ofLong(19), optimum.incumbent.value.rational)
        assertEquals(BigFraction.ofLong(19), values.last())
        assertSame(objective, invocation.sourceQuadraticObjective)
        assertSame(source, invocation.source.originalSource)
        assertNotNull(result.result.acceptedIncumbent)
    }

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
            listOf(QuadraticObjectiveTerm(QuadraticCoefficient.ONE, n, n)),
            QuadraticCoefficient.ofLong(7),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                FiniteEngine.BACKTRACK,
                objective,
                ObjectiveSense.MAXIMIZE,
            ),
        )

        val result = assertIs<SourceExecutionResult.Quadratic>(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    NonlinearIntegerTheoryParams(),
                ),
            ),
        )

        val optimum = assertIs<QuadraticOptimizationResult.Optimal>(result.result.result)
        assertEquals(BigFraction.ofLong(11), optimum.incumbent.value.rational)
        assertEquals("2", optimum.incumbent.sample.exactIntValue(0).toString())
        assertEquals(ObjectiveSense.MAXIMIZE, optimum.sense)
        assertSame(source, invocation.source.originalSource)
    }

    @Test
    fun `a stopped native source should not resume with fresh function controls`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true),
            emptyMap(),
            emptyMap(),
            emptyMap(),
        )
        var stopped = false
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl { stopped },
            ),
        )
        stopped = true

        val first = assertIs<SourceExecutionResult.Transcendental>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, TranscendentalTheoryParams()),
            ),
        )
        stopped = false
        val second = assertIs<SourceExecutionResult.Transcendental>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, TranscendentalTheoryParams()),
            ),
        )

        assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(first.result.result).reason)
        assertEquals(TerminationReason.Cancelled, assertIs<OpenTheoryResult.Unknown>(second.result.result).reason)
        assertEquals(0L, second.result.workSpent)
    }

    @Test
    fun `a stopped native preparation should retain its source deadline without exporting a plan`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true),
            emptyMap(),
            emptyMap(),
            emptyMap(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl.after(Duration.ZERO),
            ),
        )

        val result = assertIs<SourceExecutionResult.Declined>(SourceSetup.execute(SourceExecutionRequest(invocation)))

        assertNull(invocation.preparedPlan)
        assertEquals(TerminationReason.Timeout, result.reason)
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
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.MIXED,
            ),
        )
        val controls = NonlinearIntegerTheoryParams(
            polynomial = PolynomialTheoryParams(maximumWork = 0),
            maximumCandidates = 0,
            maximumMoves = 0,
            nodeBudget = NodeBudget(0),
        )

        val result = assertIs<SourceExecutionResult.Polynomial>(
            SourceSetup.execute(
                SourceExecutionRequest(invocation, controls, cores = 2),
            ),
        )
        val native = OpenTheoryPipeline.execute(source.pipelineRequest(), controls, FiniteEngine.MIXED, cores = 2)

        assertEquals(
            assertIs<OpenTheoryResult.Unknown>(native.result).reason,
            assertIs<OpenTheoryResult.Unknown>(result.result.result).reason,
        )
        assertEquals(native.resource, result.result.resource)
        assertEquals(0L, native.stats.workSpent)
        assertEquals(0L, result.result.stats.workSpent)
    }

    @Test
    fun `zero native function work should retain the function resource result`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true),
            emptyMap(),
            emptyMap(),
            emptyMap(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )

        val result = assertIs<SourceExecutionResult.Transcendental>(
            SourceSetup.execute(
                SourceExecutionRequest(
                    invocation,
                    TranscendentalTheoryParams(maximumWork = 0, maximumBits = 32, maximumDepth = 0),
                ),
            ),
        )

        assertEquals(TerminationReason.BudgetExhausted, assertIs<OpenTheoryResult.Unknown>(result.result.result).reason)
        assertEquals(0L, result.result.workSpent)
        assertSame(source.semantics, result.semantics)
    }

    @Test
    fun `an unsupported embedded function objective should retain its original operation and sense`() {
        val source = TranscendentalProblem(
            TranscendentalFormula.Constant(true),
            emptyMap(),
            emptyMap(),
            emptyMap(),
            objective = TranscendentalExpression.Function(
                TranscendentalFunction.EXP,
                TranscendentalExpression.Constant(PolynomialExpression.Constant.of(bigIntOf(7))),
            ),
            objectiveSense = ObjectiveSense.MAXIMIZE,
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                maximize = true,
            ),
        )

        val result = assertIs<SourceExecutionResult.TranscendentalOptimization>(
            SourceSetup.execute(SourceExecutionRequest(invocation)),
        )

        val outcome = assertIs<OpenTheoryOptimum.Bounded>(result.result.result.result)
        assertEquals(TerminationReason.Unsupported, outcome.reason)
        assertNull(outcome.incumbent)
        assertEquals(ExecutionOperation.OPTIMIZE, result.invocation.operation)
        assertEquals(true, result.invocation.maximizeSourceObjective)
        assertEquals(0L, result.result.workSpent)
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
        val source = PolynomialRealProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.sourceRealCount,
            parsed.sourceBoolCount,
            parsed.realVarNames,
            parsed.boolVarNames,
            smtLibSemantics.resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.SATISFY,
                FiniteEngine.BACKTRACK,
            ),
        )

        assertFailsWith<IllegalArgumentException> {
            SourceSetup.execute(SourceExecutionRequest(invocation, TranscendentalTheoryParams()))
        }
    }

    @Test
    fun `native enumeration should decline without constructing a finite consumer`() {
        val parsed = SmtLibPolynomial.parse("(declare-const x Real) (assert (= (* x x) 1))")
        val source = PolynomialRealProblem(
            parsed.formula,
            parsed.realCount,
            parsed.boolCount,
            parsed.sourceRealCount,
            parsed.sourceBoolCount,
            parsed.realVarNames,
            parsed.boolVarNames,
            smtLibSemantics.resolve(),
        )
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source, ProblemSettings()),
                ExecutionOperation.ENUMERATE,
                FiniteEngine.BACKTRACK,
            ),
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            finiteRequest = { error("native enumeration constructed a finite consumer") }))

        assertEquals(TerminationReason.Unsupported, assertIs<SourceExecutionResult.Declined>(result).reason)
    }
}
