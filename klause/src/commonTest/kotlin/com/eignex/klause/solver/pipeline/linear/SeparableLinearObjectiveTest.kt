package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.stats.IndependentComponentStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SeparableLinearObjectiveTest {
    private val exactOverrides = SemanticOverrides(feasibilityTolerance = SourceTolerance())

    private val twoBlockLp = """
        Minimize
         obj: x + u
        Subject To
         c1: x + y >= 4
         c2: 2 x + y >= 5
         c3: y <= 3
         d1: u + v >= 4
         d2: 2 u + v >= 5
         d3: v <= 3
        End
    """.trimIndent()

    private val twoBlockMps = """
        NAME TWOBLOCK
        ROWS
         N OBJ
         G C1
         G C2
         L C3
         G D1
         G D2
         L D3
        COLUMNS
         X OBJ 1 C1 1 C2 2
         Y C1 1 C2 1 C3 1
         U OBJ 1 D1 1 D2 2
         V D1 1 D2 1 D3 1
        RHS
         R C1 4 C2 5 C3 3
         R D1 4 D2 5 D3 3
        ENDATA
    """.trimIndent()

    @Test
    fun `separable LP and MPS objectives keep disjoint continuous blocks out of the constraint graph`() {
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            val attachments = listOf(
                SourceAttachment(Lp.parse(twoBlockLp, overrides), ProblemSettings()),
                SourceAttachment(Mps.parse(twoBlockMps, overrides), ProblemSettings()),
            )
            for (attachment in attachments) {
                val invocation = prepareSource(
                    attachment,
                    operation = ExecutionOperation.OPTIMIZE,
                    engine = FiniteEngine.FIXED,
                    maximize = false,
                )
                val view = assertNotNull(invocation.linearSource).view
                assertEquals(if (exact) 10 else 6, view.model.numFactors)
                assertEquals(4, view.model.numRealVars)
                val layout = FactorProjectionProviders.default().prepare(view.model)
                    .independentLayout(ExecutionControl.Never)
                assertEquals(2, layout.groups.size)

                val result = SourceSetup.execute(
                    SourceExecutionRequest(invocation, finiteRequest = { finiteRequest(it) }),
                )
                val outcome = assertNotNull(result.linearSource)
                assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
                val incumbent = assertNotNull(outcome.incumbent)
                assertApproxOrExact(BigFraction.ofLong(2), assertNotNull(incumbent.objective), exact)
                assertDecomposed(result)
            }
        }
    }

    @Test
    fun `disjoint LP blocks optimize min and max with integer and fractional constant offsets`() {
        val minWithFractionalOffset = """
            Minimize
             obj: x + u + 1.5
            Subject To
             c1: x + y >= 4
             c2: 2 x + y >= 5
             c3: y <= 3
             d1: u + v >= 4
             d2: 2 u + v >= 5
             d3: v <= 3
            End
        """.trimIndent()
        val maxWithDecimalOffset = """
            Maximize
             obj: 0.1 x + 0.2 u + 0.3
            Subject To
             c1: x + y <= 4
             c2: 2 x + y <= 5
             c3: y >= 1
             d1: u + v <= 4
             d2: 2 u + v <= 5
             d3: v >= 1
            End
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            val minResult = solveAttachment(
                SourceAttachment(Lp.parse(minWithFractionalOffset, overrides), ProblemSettings()),
                maximize = false,
            )
            val minOutcome = assertNotNull(minResult.linearSource)
            assertEquals(LinearSourceConclusion.OPTIMAL, minOutcome.conclusion)
            assertApproxOrExact(
                BigFraction.of(bigIntOf(7), bigIntOf(2)),
                assertNotNull(minOutcome.incumbent?.objective),
                exact,
            )
            assertDecomposed(minResult)

            val maxResult = solveAttachment(
                SourceAttachment(Lp.parse(maxWithDecimalOffset, overrides), ProblemSettings()),
                maximize = true,
            )
            val maxOutcome = assertNotNull(maxResult.linearSource)
            assertEquals(LinearSourceConclusion.OPTIMAL, maxOutcome.conclusion)
            assertApproxOrExact(
                BigFraction.of(bigIntOf(9), bigIntOf(10)),
                assertNotNull(maxOutcome.incumbent?.objective),
                exact,
            )
            assertDecomposed(maxResult)
        }
    }

    @Test
    fun `presolve modifications on disjoint numerical LP blocks still decompose and reconstruct witnesses`() {
        val lp = """
            Minimize
             obj: w + u
            Subject To
             c0: w - 2 x = 1
             c1: x + y >= 4
             c2: 2 x + y >= 5
             c3: y <= 3
             d1: u + v >= 4
             d2: 2 u + v >= 5
             d3: v <= 3
            Bounds
             w free
            End
        """.trimIndent()

        val result = solveAttachment(SourceAttachment(Lp.parse(lp), ProblemSettings()), maximize = false)

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        val incumbent = assertNotNull(outcome.incumbent)
        assertApproxOrExact(BigFraction.ofLong(4), assertNotNull(incumbent.objective), exact = false)
        assertDecomposed(result)
        val wIndex = outcome.source.variableValues.indexOfFirst { it.name == "w" }
        val xIndex = outcome.source.variableValues.indexOfFirst { it.name == "x" }
        assertApproxOrExact(BigFraction.ofLong(3), incumbent.values[wIndex], exact = false)
        assertApproxOrExact(BigFraction.ONE, incumbent.values[xIndex], exact = false)
    }

    @Test
    fun `infeasible block refutes disjoint LP with feasible or unbounded sibling block`() {
        val infeasibleWithFeasible = """
            Minimize
             obj: x + u
            Subject To
             c1: x + y >= 4
             c2: y <= 3
             d1: u + v >= 10
             d2: u + v <= 2
            End
        """.trimIndent()
        val infeasibleWithUnbounded = """
            Minimize
             obj: -x + u
            Subject To
             c1: x + y >= 4
             c2: y <= 3
             d1: u + v >= 10
             d2: u + v <= 2
            End
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            for (text in listOf(infeasibleWithFeasible, infeasibleWithUnbounded)) {
                var published = 0
                val result = solveAttachment(
                    SourceAttachment(Lp.parse(text, overrides), ProblemSettings()),
                    maximize = false,
                    callbacks = SourceExecutionCallbacks(onLinearSourceIncumbent = { published++ }),
                )
                val outcome = assertNotNull(result.linearSource)
                assertEquals(LinearSourceConclusion.UNSATISFIABLE, outcome.conclusion)
                assertEquals(0, published)
            }
        }
    }

    @Test
    fun `unbounded block composes improving ray with feasible sibling block in min and max modes`() {
        val minUnbounded = """
            Minimize
             obj: -x + u
            Subject To
             c1: x + y >= 4
             c2: y <= 3
             d1: u + v >= 4
             d2: 2 u + v >= 5
             d3: v <= 3
            End
        """.trimIndent()
        val maxUnbounded = """
            Maximize
             obj: x - u
            Subject To
             c1: x + y >= 4
             c2: y <= 3
             d1: u + v >= 4
             d2: 2 u + v >= 5
             d3: v <= 3
            End
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            for ((text, maximize) in listOf(minUnbounded to false, maxUnbounded to true)) {
                val result = solveAttachment(
                    SourceAttachment(Lp.parse(text, overrides), ProblemSettings()),
                    maximize = maximize,
                )
                val outcome = assertNotNull(result.linearSource)
                assertEquals(LinearSourceConclusion.UNBOUNDED, outcome.conclusion)
                val base = assertNotNull(outcome.incumbent)
                val ray = assertNotNull(extractSourceRay(result))
                assertTrue(checkLinearSourceRecession(base, ray, ExecutionControl.Never, withinRounding = !exact))
                assertDecomposed(result)
            }
        }
    }

    @Test
    fun `disjoint blocks with fixed variables zero cost variables and unused variables decompose cleanly`() {
        val lp = """
            Minimize
             obj: x + u + 3 f + 0 z
            Subject To
             c1: x + y >= 4
             c2: 2 x + y >= 5
             c3: y <= 3
             d1: u + v >= 4
             d2: 2 u + v >= 5
             d3: v <= 3
            Bounds
             f = 2
             0 <= z <= 10
             1 <= unused_cost <= 5
            End
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            val result = solveAttachment(
                SourceAttachment(Lp.parse(lp, overrides), ProblemSettings()),
                maximize = false,
            )
            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
            assertApproxOrExact(BigFraction.ofLong(8), assertNotNull(outcome.incumbent?.objective), exact)
            assertDecomposed(result)
        }
    }

    @Test
    fun `disjoint numerical blocks with widely differing row scales preserve source scaling and tolerances`() {
        val lp = """
            Minimize
             obj: x + u
            Subject To
             c1: x + y >= 4
             c2: 2 x + y >= 5
             c3: y <= 3
             d1: 100000000 u + 100000000 v >= 400000000
             d2: 200000000 u + 100000000 v >= 500000000
             d3: v <= 3
            End
        """.trimIndent()

        val result = solveAttachment(SourceAttachment(Lp.parse(lp), ProblemSettings()), maximize = false)

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertApproxOrExact(BigFraction.ofLong(2), assertNotNull(outcome.incumbent?.objective), exact = false)
        assertDecomposed(result)
    }

    @Test
    fun `exact rational coefficients whose lcm overflows Long stay decoupled per block`() {
        val p1 = bigIntOf(3_037_000_507L)
        val p2 = bigIntOf(3_037_000_513L)
        val c1 = BigFraction.of(bigIntOf(3_037_000_508L), p1)
        val c2 = BigFraction.of(bigIntOf(3_037_000_514L), p2)
        val source = LinearSourceProblem(
            variables = listOf(
                sourceVariable("x", false, 0L),
                sourceVariable("y", false, 0L),
                sourceVariable("u", false, 0L),
                sourceVariable("v", false, 0L),
            ),
            rows = listOf(
                sourceRow(0 to 1L, 1 to 1L, lower = 4L),
                sourceRow(0 to 2L, 1 to 1L, lower = 5L),
                sourceRow(1 to 1L, upper = 3L),
                sourceRow(2 to 1L, 3 to 1L, lower = 4L),
                sourceRow(2 to 2L, 3 to 1L, lower = 5L),
                sourceRow(3 to 1L, upper = 3L),
            ),
            objective = LinearSourceObjective(
                listOf(
                    LinearSourceTerm(0, SemanticRational.of(c1.num, c1.den)),
                    LinearSourceTerm(2, SemanticRational.of(c2.num, c2.den)),
                ),
            ),
            semantics = SourceSemantics(SourceFormat.LP, feasibilityTolerance = SourceTolerance()).resolve(),
        )
        val view = assertNotNull(
            lowerLinearSource(source, ProblemSettings(), numerical = false, ExecutionControl.Never),
        )
        val layout = FactorProjectionProviders.default().prepare(view.model)
            .independentLayout(ExecutionControl.Never)
        assertEquals(2, layout.groups.size)

        val result = solveAttachment(SourceAttachment(source, ProblemSettings()), maximize = false)

        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertEquals(c1 + c2, outcome.incumbent?.objective)
        assertDecomposed(result)
    }

    @Test
    fun `mixed integer and continuous disjoint blocks with separable objective decompose without coupling`() {
        val lp = """
            Minimize
             obj: 2 i + 0.5 x + 3 j + 0.25 u + 0.5
            Subject To
             c1: i + x >= 3.5
             c2: x <= 2
             d1: j + u >= 2.5
             d2: u <= 1
            General
             i j
            End
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            val attachment = SourceAttachment(Lp.parse(lp, overrides), ProblemSettings())
            val invocation = prepareSource(
                attachment,
                operation = ExecutionOperation.OPTIMIZE,
                engine = FiniteEngine.FIXED,
                maximize = false,
            )
            val view = assertNotNull(invocation.linearSource).view
            val layout = FactorProjectionProviders.default().prepare(view.model)
                .independentLayout(ExecutionControl.Never)
            assertEquals(2, layout.groups.size)

            val result = SourceSetup.execute(
                SourceExecutionRequest(invocation, finiteRequest = { finiteRequest(it) }),
            )
            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
            // Block 1: i=2, x=1.5 -> 4.75; Block 2: j=2, u=0.5 -> 6.125; +0.5 = 11.375 = 91/8.
            val expected = BigFraction.of(bigIntOf(91), bigIntOf(8))
            assertApproxOrExact(expected, assertNotNull(outcome.incumbent?.objective), exact)
            assertDecomposed(result)
        }
    }

    @Test
    fun `open mixed integer unbounded block composes improving ray with feasible sibling block`() {
        val lp = """
            Minimize
             obj: -x + j + 0.5 u
            Subject To
             c1: i + x >= 3
             c2: i <= 2
             d1: j + u >= 2.5
             d2: u <= 1
            General
             i j
            End
        """.trimIndent()
        for (exact in listOf(false, true)) {
            val overrides = if (exact) exactOverrides else SemanticOverrides()
            val result = solveAttachment(
                SourceAttachment(Lp.parse(lp, overrides), ProblemSettings()),
                maximize = false,
            )
            val outcome = assertNotNull(result.linearSource)
            assertEquals(LinearSourceConclusion.UNBOUNDED, outcome.conclusion)
            val base = assertNotNull(outcome.incumbent)
            assertIs<NativeEvidence.Open>(result.evidence)
            val ray = assertNotNull(extractSourceRay(result))
            assertTrue(checkLinearSourceRecession(base, ray, ExecutionControl.Never, withinRounding = !exact))
            assertDecomposed(result)
        }
    }

    @Test
    fun `numerical mixed-integer MPS with binary64 decimal discrete costs keeps unit objective scale`() {
        val mps = """
            NAME DECIMALDISCRETE
            ROWS
             N OBJ
             G R1
             G R2
             L R3
            COLUMNS
             M0 'MARKER' 'INTORG'
             I1 OBJ 1.2 R1 1 R2 2
             I2 OBJ 2.3 R1 1
             I3 OBJ 0.35 R1 1
             M1 'MARKER' 'INTEND'
             X OBJ 0.5 R2 1 R3 1
            RHS
             RHS R1 2 R2 3 R3 2
            BOUNDS
             UP B I1 1
             UP B I2 1
             UP B I3 1
             UP B X 10
            ENDATA
        """.trimIndent()
        val attachment = SourceAttachment(Mps.parse(mps), ProblemSettings())
        val invocation = prepareSource(
            attachment,
            operation = ExecutionOperation.OPTIMIZE,
            engine = FiniteEngine.FIXED,
            maximize = false,
        )
        val view = assertNotNull(invocation.linearSource).view
        assertEquals(BigFraction.ONE, view.objectiveScale)
        assertEquals(2, view.model.numRealVars)
        assertEquals(view.constraintFactorCount + 1, view.model.numFactors)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { finiteRequest(it) }),
        )
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertApproxOrExact(
            BigFraction.of(bigIntOf(41), bigIntOf(20)),
            assertNotNull(outcome.incumbent?.objective),
            exact = false,
        )
    }

    @Test
    fun `fractional discrete costs across disjoint mixed-integer blocks share one auxiliary row per component`() {
        val mps = """
            NAME TWOBLOCKFRAC
            ROWS
             N OBJ
             G C1
             G C2
             L C3
             G D1
             G D2
             L D3
            COLUMNS
             M0 'MARKER' 'INTORG'
             A1 OBJ 15000.3 C1 1 C2 2
             A2 OBJ 24000.7 C1 1
             A3 OBJ 12000.1 C1 1
             B1 OBJ 18000.2 D1 1 D2 2
             B2 OBJ 9000.4 D1 1
             B3 OBJ 11000.6 D1 1
             M1 'MARKER' 'INTEND'
             X OBJ 1.5 C2 1 C3 1
             U OBJ 2.5 D2 1 D3 1
            RHS
             RHS C1 2 C2 3 C3 2
             RHS D1 2 D2 3 D3 2
            BOUNDS
             UP B A1 1
             UP B A2 1
             UP B A3 1
             UP B B1 1
             UP B B2 1
             UP B B3 1
             UP B X 5
             UP B U 5
            ENDATA
        """.trimIndent()
        val attachment = SourceAttachment(Mps.parse(mps), ProblemSettings())
        val invocation = prepareSource(
            attachment,
            operation = ExecutionOperation.OPTIMIZE,
            engine = FiniteEngine.FIXED,
            maximize = false,
        )
        val view = assertNotNull(invocation.linearSource).view
        assertEquals(BigFraction.ONE, view.objectiveScale)
        assertEquals(4, view.model.numRealVars)
        assertEquals(view.constraintFactorCount + 2, view.model.numFactors)
        val layout = FactorProjectionProviders.default().prepare(view.model)
            .independentLayout(ExecutionControl.Never)
        assertEquals(2, layout.groups.size)

        val result = SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { finiteRequest(it) }),
        )
        val outcome = assertNotNull(result.linearSource)
        assertEquals(LinearSourceConclusion.OPTIMAL, outcome.conclusion)
        assertApproxOrExact(
            BigFraction.ofLong(54005),
            assertNotNull(outcome.incumbent?.objective),
            exact = false,
        )
        assertDecomposed(result)
    }

    private fun solveAttachment(
        attachment: SourceAttachment,
        maximize: Boolean,
        callbacks: SourceExecutionCallbacks = SourceExecutionCallbacks(),
    ): SourceExecutionResult {
        val invocation = prepareSource(
            attachment,
            operation = ExecutionOperation.OPTIMIZE,
            engine = FiniteEngine.FIXED,
            maximize = maximize,
        )
        return SourceSetup.execute(
            SourceExecutionRequest(invocation, finiteRequest = { finiteRequest(it) }),
            callbacks,
        )
    }

    private fun extractSourceRay(result: SourceExecutionResult): List<BigFraction>? =
        when (val evidence = result.evidence) {
            is NativeEvidence.Open ->
                (evidence.execution as? OpenTheoryExecution.Optimize)?.evidence?.recessionDirection
            is NativeEvidence.Finite -> {
                val completed = evidence.result.outcome as? FiniteSolveOutcome.Completed
                val view = result.invocation.linearSource?.view
                val direction = completed?.unboundedDirection
                if (view != null && direction != null) {
                    view.sourceDirection(direction, view.model.numRealVars)
                } else null
            }
            else -> null
        }

    private fun assertDecomposed(result: SourceExecutionResult) {
        val blocks = assertNotNull(componentStats(result)?.blocks)
        assertTrue(blocks > 1, "expected independent component decomposition to run")
    }

    private fun componentStats(result: SourceExecutionResult): IndependentComponentStats? =
        when (val evidence = result.evidence) {
            is NativeEvidence.Open -> when (val r = (evidence.execution as? OpenTheoryExecution.Optimize)?.result) {
                is OpenTheoryOptimum.Optimal -> r.stats.presolve?.components
                is OpenTheoryOptimum.Unbounded -> r.stats.presolve?.components
                is OpenTheoryOptimum.Infeasible -> r.stats.presolve?.components
                is OpenTheoryOptimum.Bounded -> r.stats.presolve?.components
                is OpenTheoryOptimum.ExactOptimal -> r.stats.presolve?.components
                null -> null
            }
            is NativeEvidence.Finite ->
                (evidence.result.outcome as? FiniteSolveOutcome.Completed)?.stats?.presolve?.components
            else -> null
        }

    private fun assertApproxOrExact(expected: BigFraction, actual: BigFraction, exact: Boolean) {
        if (exact) {
            assertEquals(expected, actual)
        } else {
            assertTrue(
                abs(expected.toDouble() - actual.toDouble()) <= 1e-6,
                "expected $expected (${expected.toDouble()}), got $actual (${actual.toDouble()})",
            )
        }
    }
}
