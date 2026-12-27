package com.eignex.klause.bnb

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SpatialBnbGraphBuilderTest {

    private fun buildQuadraticGraph(mps: String, absTolDenom: Long): SpatialExpressionGraph {
        val invocation = prepareSource(
            SourceAttachment(
                Mps.parse(
                    mps,
                    SemanticOverrides(
                        feasibilityTolerance = SourceTolerance(
                            absolute = SemanticRational.of(BIG_ONE, bigIntOf(absTolDenom)),
                        ),
                    ),
                ),
                ProblemSettings(),
            ),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.FIXED,
        )
        val route = assertIs<SourceProblemRoute.Polynomial>(invocation.route)
        val quad = requireNotNull(invocation.linearSource)
        val model = route.request.resolvedModel().source
        return assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(
                problem = model,
                objective = invocation.workingLinearObjective,
                maximize = invocation.maximizeSourceObjective,
                assumptions = Assumptions.None,
                view = quad.view,
                quadratic = quad.quadratic,
                functionReals = quad.functionReals,
            ),
        ).build.graph
    }

    @Test
    fun `non-floating quadratic rows scale exactRowAbsTol by denominator clearing factor`() {
        val mps = """
            NAME FRAC_ROWS_QP
            ROWS
             N OBJ
             E EQ_ROW
             G GE_ROW
             L RNG_ROW
            COLUMNS
             X EQ_ROW 0.3
             Y EQ_ROW -0.7
             X GE_ROW 0.3
             Y GE_ROW 1.0
             X RNG_ROW 0.3
             Y RNG_ROW 1.0
            RHS
             B EQ_ROW 0.1
             B GE_ROW 0.1
             B RNG_ROW 0.3
            RANGES
             R RNG_ROW 0.2
            BOUNDS
             LO B X 0.0
             UP B X 10.0
             LO B Y 0.0
             UP B Y 10.0
            QUADOBJ
             X X 2.0
            ENDATA
        """.trimIndent()

        val graph = buildQuadraticGraph(mps, absTolDenom = 1_000_000L)

        val expectedScales = listOf(BIG_ONE shl 55, BIG_ONE shl 55, BIG_ONE shl 54)
        val slackRows = graph.linearRows.filter { it.readsSlack }
        assertEquals(expectedScales.size, slackRows.size)
        for ((row, expectedScale) in slackRows.zip(expectedScales)) {
            val expectedAbsTol = BigFraction.of(expectedScale, bigIntOf(1_000_000L))
            assertEquals(expectedAbsTol, row.exactRowAbsTol)
            assertTrue(row.rowAbsTol >= expectedAbsTol.toDouble())
        }
    }

    @Test
    fun `non-floating quadratic equality admitted by source tolerance is not refuted`() {
        val mps = """
            NAME TOL_FEAS_QP
            ROWS
             N OBJ
             E EQ_ROW
            COLUMNS
             X EQ_ROW 0.3
             Y EQ_ROW 0.3
            RHS
             B EQ_ROW 0.3
            BOUNDS
             LO B X 1.02
             UP B X 2.0
             LO B Y 0.0
             UP B Y 1.0
            QUADOBJ
             X X -2.0
             Y Y -2.0
            ENDATA
        """.trimIndent()
        val graph = buildQuadraticGraph(mps, absTolDenom = 100L)

        val presolved = SpatialNumericalPresolve.presolve(graph)

        assertIs<SpatialNumericalPresolveResult.Reduced>(presolved)
    }

    @Test
    fun `non-floating quadratic convex dual bound stays below source-feasible point`() {
        val mps = """
            NAME TOL_DUAL_QP
            ROWS
             N OBJ
             L CAP
            COLUMNS
             X OBJ -10.0
             X CAP 0.3
            RHS
             B CAP 0.3
            BOUNDS
             LO B X 0.0
             UP B X 2.0
            QUADOBJ
             X X 2.0
            ENDATA
        """.trimIndent()
        val graph = buildQuadraticGraph(mps, absTolDenom = 100L)

        val direct = trySolveDirectNumericalConvexQp(graph, 1e-2, ExecutionControl.Never)

        val dual = assertNotNull(direct?.certifiedDualBound)
        // x = 1.03 satisfies 0.3 * 1.03 = 0.309 <= 0.3 + 0.01 with objective 1.03^2 - 10 * 1.03 = -9.2391.
        assertTrue(dual <= -9.2391, "expected dual bound <= -9.2391, got $dual")
    }
}
