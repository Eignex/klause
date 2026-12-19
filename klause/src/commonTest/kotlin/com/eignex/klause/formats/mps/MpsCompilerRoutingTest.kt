package com.eignex.klause.formats.mps

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.pipeline.IntVariableOwner
import com.eignex.klause.solver.pipeline.ProblemPipeline
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.pipelineRoute
import com.eignex.klause.solver.pipeline.sourceRoute
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class MpsCompilerRoutingTest {
    @Test
    fun `wide source rows objectives and indicators should admit finite numerical completion`() {
        for ((coefficient, objective, indicator) in listOf(
            Triple("0.1", "1", ""),
            Triple("1e-20", "1", ""),
            Triple("1", "1.0000000000000000001", ""),
            Triple("0.123456789012345678901", "1", "INDICATORS\n IF R I 1\n"),
        )) {
            val compiled = Mps.parse(
                "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST $objective R 1\n J COST 0\n" +
                    " M1 'MARKER' 'INTEND'\n X R $coefficient\nRHS\n RHS R 0.1\n" +
                    "BOUNDS\n LI B I 0\n UI B I 1\n LI B J 0\n UI B J 1\n LO B X 0\n UP B X 1\n" +
                    indicator + "ENDATA",
                SemanticOverrides(feasibilityTolerance = SourceTolerance()),
            ).toProblem()

            val route = compiled.model.pipelineRoute()

            assertIs<SourceProblemRoute.Finite>(route)
        }
    }

    @Test
    fun `source fixed indicators should prove finite ownership without changing the source declaration`() {
        for (trigger in listOf(0, 1)) {
            val compiled = Mps.parse(
                "ROWS\n N COST\n L R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n I COST 0\n X COST 1 R 1\n" +
                    " M1 'MARKER' 'INTEND'\nRHS\n RHS R 2\nBOUNDS\n FX B I $trigger\n LI B X 0\n" +
                    "INDICATORS\n IF R I $trigger\nENDATA",
            ).toProblem()
            val indicator = compiled.model.factors.filterIsInstance<Linear>().single { it.isImplied }

            val route = assertIs<SourceProblemRoute.Finite>(compiled.model.pipelineRoute())

            assertTrue(compiled.model.intBounds.isOpenUpper(1))
            assertEquals(2L, route.problem.intBounds.upper(1))
            assertEquals(IntVariableOwner.CP, route.componentPlan.intOwner(1))
            assertSame(indicator, route.problem.factors.filterIsInstance<Linear>().single { it.isImplied })
        }
    }

    @Test
    fun `an open integer row should stay on the exact LIA route`() {
        val compiled = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            listOf(MpsVar("x", integer = true, lower = null, upper = null)),
            listOf(MpsConstraint("c", intArrayOf(0), doubleArrayOf(2.0), lower = 3.0, upper = 3.0)),
        ).toProblem()

        assertTrue(compiled.model.intBounds.isOpenLower(0))
        assertTrue(compiled.model.intBounds.isOpenUpper(0))
        assertEquals(ProblemPipeline.EXACT_LIRA, compiled.model.sourceRoute())
    }

    @Test
    fun `an open mixed MPS model should route to the exact LIRA core`() {
        val compiled = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            listOf(
                MpsVar("x", integer = true, lower = null, upper = null),
                MpsVar("y", integer = false, lower = null, upper = null),
            ),
            listOf(MpsConstraint("c", intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = null)),
        ).toProblem()

        assertEquals(ProblemPipeline.EXACT_LIRA, compiled.model.sourceRoute())
    }

    @Test
    fun `a finite mixed MPS model should stay on the CP pipeline`() {
        val compiled = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            listOf(
                MpsVar("x", integer = true, lower = 0.0, upper = 5.0),
                MpsVar("y", integer = false, lower = null, upper = null),
            ),
            listOf(MpsConstraint("c", intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = null)),
        ).toProblem()

        assertEquals(ProblemPipeline.FINITE_CP, compiled.model.sourceRoute())
    }

    @Test
    fun `a finite continuous indicated source row should be retained`() {
        val compiled = MpsModel(
            "m",
            ObjectiveSense.MINIMIZE,
            MpsObjective("", IntArray(0), DoubleArray(0), 0.0),
            listOf(
                MpsVar("b", integer = true, lower = 0.0, upper = 1.0),
                MpsVar("x", integer = false, lower = 0.0, upper = 10.0),
            ),
            listOf(
                MpsConstraint(
                    "gated",
                    intArrayOf(1),
                    doubleArrayOf(1.0),
                    lower = null,
                    upper = 4.0,
                    indicator = MpsIndicator(column = 0, whenOne = true),
                ),
            ),
        ).toProblem()

        assertEquals(1, compiled.model.factors.count { it is Linear && it.isImplied })
        assertEquals(1, compiled.model.numBoolVars)
        assertEquals(0, compiled.model.numIntVars)
    }
}
