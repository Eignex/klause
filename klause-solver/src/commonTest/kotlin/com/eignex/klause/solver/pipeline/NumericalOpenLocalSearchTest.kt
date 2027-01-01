package com.eignex.klause.solver.pipeline

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.flatzinc.sourceAttachment
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.BoundOverride
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertPolynomial
import com.eignex.klause.solver.execution.assertSatisfaction
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class NumericalOpenLocalSearchTest : RuntimeInitializedTest() {
    private val openBounds = SemanticOverrides(
        undeclaredIntegers = BoundsOverride(BoundOverride.Open, BoundOverride.Open),
    )

    @Test
    fun `local search should repair a numerical open integer equation`() {
        val source = parseFlatZinc(
            "var int: x; var int: y; constraint int_lin_eq([1, 1], [x, y], 13); solve satisfy;",
            semanticOverrides = openBounds,
        )
        val invocation = prepareSource(source.sourceAttachment(), engine = FiniteEngine.LOCAL_SEARCH,
            boundCancellation = ExecutionControl { true })

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            theory = TheoryParams(nodeBudget = NodeBudget(16), randomSeed = 17)))

        val point = assertIs<OpenTheoryResult.Sat>(assertSatisfaction(result)).assignment
        assertEquals(13L, point.intValue(0).toLong() + point.intValue(1).toLong())
    }

    private val mixed
        get() = Mps.parse("""
            NAME mixed
            ROWS
             N obj
             E balance
            COLUMNS
             M1 MARKER INTORG
             x obj 1 balance 1
             M2 MARKER INTEND
             y obj 1 balance 1
            RHS
             rhs balance 3.5
            BOUNDS
             FR bnd x
             FR bnd y
            ENDATA
        """.trimIndent()).toLinearSourceProblem()

    @Test
    fun `a zero source LP allowance should prevent completing the first mixed proposal`() {
        val invocation = prepareSource(assertNotNull(mixed), ExecutionOperation.OPTIMIZE, FiniteEngine.LOCAL_SEARCH)
        val params = TheoryParams(maxFlips = 1, randomSeed = 17)
        for (limit in listOf(
            params.copy(sourceLpWorkLimit = 0),
            params.copy(sourceLpAllocationLimit = 0),
            params.copy(sourceLpOperations = 0),
        )) {
            val result = SourceSetup.execute(SourceExecutionRequest(invocation, theory = limit))

            val execution = assertIs<OpenTheoryExecution.Optimize>(assertLinear(result))
            assertNull(assertIs<OpenTheoryOptimum.Bounded>(execution.result).incumbent)
        }
    }

    @Test
    fun `open MPS search should report the cost of the completed mixed point without a proof`() {
        val source = mixed
        val invocation = prepareSource(assertNotNull(source), ExecutionOperation.OPTIMIZE, FiniteEngine.LOCAL_SEARCH)

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            theory = TheoryParams(nodeBudget = NodeBudget(16), randomSeed = 17, maxFlips = 64)))

        val execution = assertIs<OpenTheoryExecution.Optimize>(assertLinear(result))
        val bounded = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
        val point = assertNotNull(bounded.incumbent)
        assertEquals(3.5, point.intValue(0).toDouble() + point.realValue(0).toDouble())
        assertEquals(BigFraction.ofDouble(3.5), bounded.value)
    }

    @Test
    fun `numerical integer search should complete a product under a pinned operand`() {
        val source = parseFlatZinc(SUMMED_FACTORS, semanticOverrides = openBounds)
        val invocation = prepareSource(source.sourceAttachment(), engine = FiniteEngine.LOCAL_SEARCH,
            boundCancellation = ExecutionControl { true })
        val controls = PolynomialStrategyParams(
            localSearch = LocalSearchParams(randomSeed = 17, nodeBudget = NodeBudget(16)),
            assumptions = Assumptions.None.withInt(0, 2L),
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            polynomial = PolynomialTheoryParams(strategy = controls)))

        val point = assertIs<OpenTheoryResult.Sat>(assertPolynomial(result)).assignment
        assertEquals(listOf("2", "3", "5"), List(3) { point.intValue(it) })
    }

    @Test
    fun `numerical integer maximization should return a product witness in source direction`() {
        val source = parseFlatZinc(SUMMED_FACTORS, semanticOverrides = openBounds)
        val invocation = prepareSource(
            source.sourceAttachment(), ExecutionOperation.OPTIMIZE, FiniteEngine.LOCAL_SEARCH,
            LinearObjective(intCoefficients = longArrayOf(0, 0, 1)), maximize = true,
            boundCancellation = ExecutionControl { true },
        )
        val controls = PolynomialStrategyParams(
            localSearch = LocalSearchParams(randomSeed = 17, nodeBudget = NodeBudget(16), maxFlips = 128),
            assumptions = Assumptions.None.withInt(0, 2L),
        )

        val result = SourceSetup.execute(SourceExecutionRequest(invocation,
            polynomial = PolynomialTheoryParams(strategy = controls)))

        val execution = assertIs<OpenTheoryExecution.Optimize>(assertLinear(result))
        val bounded = assertIs<OpenTheoryOptimum.Bounded>(execution.result)
        assertEquals("5", assertNotNull(bounded.incumbent).intValue(2))
        assertEquals(BigFraction.ofLong(-5), bounded.value)
        assertEquals("5", assertNotNull(execution.acceptedIncumbent).sample.intValue(2).toString())
    }
}
