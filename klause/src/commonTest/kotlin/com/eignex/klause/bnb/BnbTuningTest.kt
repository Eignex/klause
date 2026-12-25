package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbTuningTest {
    @Test
    fun `pseudocost store should apply overridden default pseudocost and score floor`() {
        val tuning = BnbTuning.DEFAULT.copy(defaultPseudocost = 2.5, pseudocostScoreFloor = 0.1)
        val store = PseudocostStore(tuning = tuning)

        assertEquals(2.5, store.globalAvgDown())
        assertEquals(2.5, store.globalAvgUp())
        assertEquals(0.01, store.score(0.0, 0.0), 1e-12)
        assertEquals(0.2, store.score(2.0, 0.0), 1e-12)
    }

    @Test
    fun `spatial propagator should honor overridden improvement threshold`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 100.0),
                SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 100.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(0, 1),
                    coefficients = doubleArrayOf(1.0, -1.0),
                    lower = 0.0,
                    upper = 0.0,
                ),
            ),
            ops = emptyList(),
            objective = null,
        )

        val looseBoxes = arrayOf(RealBox(0.0, 100.0), RealBox(0.0, 99.5))
        val tight = SpatialPropagator.propagateNumerical(
            graph = graph,
            boxes = looseBoxes,
            tuning = BnbTuning.DEFAULT.copy(spatialMinImprovement = 0.1),
        )
        assertIs<SpatialPropagationResult.Tightened>(tight)
        assertEquals(100.0, looseBoxes[0].upper)

        val strictBoxes = arrayOf(RealBox(0.0, 100.0), RealBox(0.0, 99.5))
        val tightened = SpatialPropagator.propagateNumerical(
            graph = graph,
            boxes = strictBoxes,
            tuning = BnbTuning.DEFAULT.copy(spatialMinImprovement = 1e-4),
        )
        assertIs<SpatialPropagationResult.Tightened>(tightened)
        assertEquals(99.5, strictBoxes[0].upper)
    }

    @Test
    fun `spatial point polish should skip newton rounds when polish max rounds is zero`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 10.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(0),
                    coefficients = doubleArrayOf(1.0),
                    lower = 3.0,
                    upper = 3.0,
                ),
            ),
            ops = emptyList(),
            objective = null,
        )

        val skipped = SpatialPointPolish(graph, 1e-6, BnbTuning.DEFAULT.copy(polishMaxRounds = 0))
        assertNull(skipped.polish(doubleArrayOf(1.0), ExecutionControl.Never))

        val active = SpatialPointPolish(graph, 1e-6, BnbTuning.DEFAULT)
        val polished = active.polish(doubleArrayOf(1.0), ExecutionControl.Never)
        assertTrue(polished != null && abs(polished[0] - 3.0) < 1e-9)
    }

    @Test
    fun `source execution should accept bnb tuning overrides and solve identically`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 10) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 5),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 3L))
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(problem),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
            ),
        )
        val options = ExecutionOptions().withTuning(
            listOf(
                "bnb.default-pseudocost=2.0",
                "bnb.aggressive-root-cut-rounds=2",
                "bnb.rounding-heuristic-cadence=4",
            ),
        )
        val request = SourceExecutionRequest(invocation, options)
        val result = SourceSetup.execute(request)
        val answer = assertIs<SourceAnswer.Optimal>(result.answer)
        val rational = assertIs<SourceValue.Rational>(answer.value)
        assertEquals(BigFraction.ofLong(10L), rational.value)
    }
}
