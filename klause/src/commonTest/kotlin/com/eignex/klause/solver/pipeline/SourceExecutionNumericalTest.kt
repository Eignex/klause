package com.eignex.klause.solver.pipeline

import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.prepareSourceExecution
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertRefuted
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertIsNot
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SourceExecutionNumericalTest {
    private val fractionalOpenMps = """
        NAME openint
        ROWS
         N obj
         G r1
         L r2
        COLUMNS
         M1 MARKER INTORG
         x obj 1 r1 3
         x r2 1
         M2 MARKER INTEND
         y obj 1 r1 1
         y r2 -1
        RHS
         rhs r1 1.5
         rhs r2 7
        BOUNDS
         FR bnd x
         FR bnd y
        ENDATA
    """.trimIndent()

    private val theorySources: Map<String, (SemanticOverrides) -> SourceExecutionResult> = mapOf(
        "polynomial" to { overrides ->
            executeFlatZinc("""
                var -10.0..10.0: x;
                var -10.0..10.0: y;
                var -100.0..100.0: p;
                constraint float_times(x, y, p);
                constraint float_lin_eq([1.0], [p], 2.0);
                constraint float_lin_eq([1.0, -1.0], [x, y], 1.0);
                solve satisfy;
            """.trimIndent(), overrides)
        },
        "open reals" to { overrides ->
            executeFlatZinc("""
                var float: x;
                var float: y;
                constraint float_lin_le([1.0, 1.0], [x, y], 10.0);
                constraint float_lin_ne([1.0, -1.0], [x, y], 0.0);
                solve satisfy;
            """.trimIndent(), overrides)
        },
        "open integers" to { overrides -> executeMps(fractionalOpenMps, overrides) },
        "infeasible open integers" to { overrides ->
            executeMps("""
                NAME crossed
                ROWS
                 N obj
                 G r1
                 L r2
                COLUMNS
                 M1 MARKER INTORG
                 x obj 1 r1 1
                 x r2 1
                 y obj 1 r1 1
                 y r2 1
                 M2 MARKER INTEND
                RHS
                 rhs r1 5
                 rhs r2 3
                BOUNDS
                 FR bnd x
                 FR bnd y
                ENDATA
            """.trimIndent(), overrides)
        },
    )

    private fun executeMps(
        source: String,
        overrides: SemanticOverrides,
        theory: TheoryParams = TheoryParams(),
    ): SourceExecutionResult {
        val captured = assertNotNull(Mps.parse(source, overrides).toLinearSourceProblem())
        val invocation = prepareSource(captured, ExecutionOperation.OPTIMIZE)
        return SourceSetup.execute(SourceExecutionRequest(invocation, theory = theory))
    }

    private fun executeFlatZinc(
        source: String, overrides: SemanticOverrides, nodeBudget: NodeBudget? = null,
        objective: LinearObjective? = null,
    ): SourceExecutionResult {
        val program = parseFlatZinc(source, semanticOverrides = overrides)
        val invocation = program.prepareSourceExecution(SourceSetupRequest(program.sourceAttachment(),
            if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
            FiniteEngine.BACKTRACK, objective))
        return SourceSetup.execute(SourceExecutionRequest(invocation, theory = TheoryParams(nodeBudget = nodeBudget)))
    }

    private fun mpsOptimum(source: String, theory: TheoryParams = TheoryParams()): OpenTheoryOptimum {
        val execution = assertLinear(executeMps(source, SemanticOverrides(), theory))
        return assertIs<OpenTheoryExecution.Optimize>(execution).result
    }

    private fun productVerdict(source: String, nodeBudget: NodeBudget? = null): OpenTheoryResult {
        val execution = executeFlatZinc(source.trimIndent(), SemanticOverrides(), nodeBudget)
        return assertPolynomial(execution)
    }

    private fun sampled(verdict: OpenTheoryResult): Sample =
        assertIs<OpenTheoryAssignment.Sampled>(assertIs<OpenTheoryResult.Sat>(verdict).assignment).sample

    @Test
    fun `an open reified equality should take the numerical complement`() {
        val source = """
            var float: x;
            var float: y;
            var bool: equal;
            constraint float_lin_eq_reif([1.0, -1.0], [x, y], 0.0, equal);
            constraint bool_eq(equal, false);
            solve satisfy;
        """.trimIndent()
        val result = executeFlatZinc(source, SemanticOverrides())
        val point = sampled(result.verdict())

        val reals = assertNotNull(point.exactReals)
        assertNotEquals(reals[0], reals[1])
    }

    @Test
    fun `numerical integer search should retain restrictions from two successive splits`() {
        val source = """
            NAME twice
            ROWS
             N obj
             G a1
             G a2
             G b1
             G b2
            COLUMNS
             M1 MARKER INTORG
             x a1 1 a2 -1
             z b1 1 b2 -1
             M2 MARKER INTEND
             a obj 1 a1 1
             a a2 1
             b obj 1 b1 1
             b b2 1
            RHS
             rhs a1 0.25 a2 -0.25
             rhs b1 0.25 b2 -0.25
            BOUNDS
             FR bnd x
             FR bnd z
             FR bnd a
             FR bnd b
            ENDATA
        """.trimIndent()
        val optimum = assertIs<OpenTheoryOptimum.Optimal>(mpsOptimum(source))

        assertEquals(BigFraction.ofDouble(0.5), optimum.value)
    }

    @Test
    fun `numerical MPS should preserve the step of an improving open integer ray`() {
        val source = """
            NAME ray
            ROWS
             N obj
             E balance
            COLUMNS
             M1 MARKER INTORG
             x obj -1 balance 1
             M2 MARKER INTEND
             y balance -2
            BOUNDS
             FR bnd x
             FR bnd y
            ENDATA
        """.trimIndent()
        val result = executeMps(source, SemanticOverrides())

        assertLinear(result)
        assertEquals(LinearSourceConclusion.UNBOUNDED, result.linearSource?.conclusion)
    }

    @Test
    fun `numerical FlatZinc should report an open integer objective only when it has no limit`() {
        val open = SemanticOverrides(
            undeclaredIntegers = BoundsOverride(lower = BoundOverride.Open, upper = BoundOverride.Open),
        )
        val variables = "var int: x; var int: y; var -3..5: z;"
        val constraints = mapOf(
            "free" to "",
            "integral steps" to "constraint int_lin_eq([3, -7], [x, y], 0);",
            "fractional vertex" to "constraint int_lin_eq([5, -3], [x, y], 1);",
            "infeasible sibling" to "constraint int_lin_eq([5, 2], [z, y], 1);",
            "excluded value" to "constraint int_ne(x, 5);",
            "limited" to "constraint int_lin_eq([3, -7], [x, y], 0); constraint int_lin_le([-1], [y], 4);",
        )

        val verdicts = constraints.mapValues { (_, constraint) ->
            val execution = executeFlatZinc("$variables $constraint solve satisfy;", open, NodeBudget(64),
                LinearObjective(intCoefficients = longArrayOf(1L, 0L, 0L)))
            val linear = assertLinear(execution)
            assertIs<OpenTheoryExecution.Optimize>(linear).result is OpenTheoryOptimum.Unbounded
        }

        assertEquals(mapOf("free" to true, "integral steps" to true, "fractional vertex" to true,
            "infeasible sibling" to true, "excluded value" to true, "limited" to false), verdicts)
    }

    @Test
    fun `an open integer relaxation needing a split should stay unknown at zero decisions`() {
        val limit = assertIs<OpenTheoryOptimum.Bounded>(mpsOptimum(fractionalOpenMps, TheoryParams(maxDecisions = 0)))

        assertEquals(TerminationReason.BudgetExhausted, limit.reason)
    }

    @Test
    fun `numerical open search should retain a one shot cancellation`() {
        var polls = 0
        val theory = TheoryParams(cancellation = ExecutionControl { ++polls == 1 })
        val cancelled = assertIs<OpenTheoryOptimum.Bounded>(mpsOptimum(fractionalOpenMps, theory))

        assertEquals(TerminationReason.Cancelled, cancelled.reason)
    }

    @Test
    fun `a numerical product should publish a source checked float witness`() {
        val defaultMode = theorySources.getValue("polynomial")(SemanticOverrides())
        val execution = assertPolynomial(defaultMode)

        val point = sampled(execution)
        assertNull(point.exactReals)
        assertNull(point.algebraicReals)
    }

    @Test
    fun `a numerical product envelope should refute an incompatible result`() {
        val verdict = productVerdict("""
            var 1.0..2.0: x; var 1.0..2.0: y; var 0.0..0.0: p;
            constraint float_times(x, y, p);
            solve satisfy;
        """)

        assertIs<OpenTheoryResult.Unsat>(verdict)
    }

    @Test
    fun `a numerical product region should try a point off a disequality boundary`() {
        val verdict = productVerdict("""
            var 0.0..1.0: x; var 0.0..1.0: u; var 0.0..1.0: v; var float: p;
            constraint float_ne(x, 0.0);
            constraint float_times(u, v, p);
            solve satisfy;
        """, NodeBudget(16))

        assertTrue(sampled(verdict).approximateRealValue(0) > 0.0)
    }

    @Test
    fun `a numerical product region should prune an infeasible strict disequality`() {
        val verdict = productVerdict("""
            var 0.0..0.0: x; var 0.0..1.0: u; var 0.0..1.0: v; var float: p;
            constraint float_ne(x, 0.0);
            constraint float_times(u, v, p);
            solve satisfy;
        """, NodeBudget(16))

        assertIs<OpenTheoryResult.Unsat>(verdict)
    }

    @Test
    fun `a numerical square should tighten an undeclared range before bisection`() {
        val verdict = productVerdict("""
            var float: x; var 2.0..2.0: p;
            constraint float_times(x, x, p);
            solve satisfy;
        """, NodeBudget(128))

        val x = sampled(verdict).approximateRealValue(0)
        assertEquals(2.0, x * x, 1e-7)
    }

    @Test
    fun `a numerical product whose operands remain open should branch to a witness`() {
        val verdict = productVerdict("""
            var float: x; var float: y; var 1.0..1.0: p;
            constraint float_times(x, y, p);
            solve satisfy;
        """, NodeBudget(32))

        val sample = sampled(verdict)
        assertEquals(1.0, sample.approximateRealValue(0) * sample.approximateRealValue(1), 1e-6)
    }

    @Test
    fun `a numerical square should compose with a representable large integer`() {
        val verdict = productVerdict("""
            var 9007199254740994..9007199254740994: n;
            var float: t;
            var 1.0..2.0: x; var 2.0..2.0: p;
            constraint int2float(n,t);
            constraint float_times(x,x,p);
            solve satisfy;
        """, NodeBudget(128))

        val point = sampled(verdict)
        assertEquals(9007199254740994.0, point.approximateRealValue(0))
    }

    @Test
    fun `a zero tolerance should keep the exact theory routes deciding`() {
        val exact = SemanticOverrides(feasibilityTolerance = SourceTolerance())

        val verdicts = theorySources.mapValues { (_, execute) ->
            val result = execute(exact)
            assertIsNot<RouteWork.Transcendental>(result.work)
            when (val evidence = result.evidence) {
                is NativeEvidence.Open -> when (val native = evidence.execution) {
                    is OpenTheoryExecution.Satisfy -> native.result::class.simpleName
                    is OpenTheoryExecution.Optimize -> native.result::class.simpleName
                }
                null -> {
                    assertRefuted(result)
                    "Refuted"
                }
                else -> evidence::class.simpleName
            }
        }

        assertEquals(mapOf("polynomial" to "Sat", "open reals" to "Sat", "open integers" to "Optimal",
            "infeasible open integers" to "Refuted"), verdicts)
    }

    @Test
    fun `numerical FlatZinc with bool_eq_reif and continuous objective should prove unbounded`() {
        val fzn = """
            var float: S;
            var float: P;
            var bool: b0;
            var bool: b1;
            var bool: b2;
            constraint float_le_reif(0.0, S, b0);
            constraint float_le_reif(P, S, b1);
            constraint bool_eq_reif(b0, b1, b2);
            constraint bool_clause([b2], []);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(
            fzn,
            SemanticOverrides(),
            NodeBudget(64),
            LinearObjective(realCoefficients = doubleArrayOf(0.0, -1.0)),
        )

        val linear = assertIs<OpenTheoryExecution.Optimize>(assertLinear(execution))
        assertIs<OpenTheoryOptimum.Unbounded>(linear.result)
    }

    @Test
    fun `numerical FlatZinc with bool_eq_reif and bounded continuous objective should prove optimal`() {
        val fzn = """
            var float: x;
            var bool: b0;
            var bool: b1;
            var bool: b2;
            constraint float_le_reif(2.0, x, b0);
            constraint float_le_reif(5.0, x, b1);
            constraint bool_eq_reif(b0, b1, b2);
            constraint bool_clause([], [b2]);
            constraint float_le(0.0, x);
            solve satisfy;
        """.trimIndent()

        val execution = executeFlatZinc(
            fzn,
            SemanticOverrides(),
            NodeBudget(64),
            LinearObjective(realCoefficients = doubleArrayOf(1.0)),
        )

        val linear = assertIs<OpenTheoryExecution.Optimize>(assertLinear(execution))
        val optimal = assertIs<OpenTheoryOptimum.Optimal>(linear.result)
        assertEquals(BigFraction.ofLong(2), optimal.value)
    }
}
