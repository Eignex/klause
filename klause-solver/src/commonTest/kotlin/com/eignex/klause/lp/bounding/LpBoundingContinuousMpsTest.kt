package com.eignex.klause.lp.bounding

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.LpCertificationPolicy
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpBoundingContinuousMpsTest {
    @Test
    fun `continuous bounds should retain original MPS objective constants scales and sense`() {
        for ((sense, minimum) in listOf("MIN" to 0.5, "MAX" to -1.125)) {
            val compiled = Mps.parse(
                """
                NAME SOURCE
                OBJSENSE
                 $sense
                ROWS
                 N COST
                COLUMNS
                 M0 'MARKER' 'INTORG'
                 I COST 0.125
                 M1 'MARKER' 'INTEND'
                 X COST 0.5
                RHS
                 R COST -0.375
                BOUNDS
                 LO B I 0
                 UP B I 1
                 LO B X 0.25
                 UP B X 1.25
                ENDATA
                """.trimIndent(),
                SemanticOverrides(feasibilityTolerance = SourceTolerance()),
            ).toProblem()
            val sourceObjective = assertNotNull(compiled.objective).toLinearObjective()
            val objective = if (compiled.maximize) sourceObjective.negated() else sourceObjective
            val scaledMinimum = minimum * compiled.objectiveScale
            val scaledStep = 0.125 * compiled.objectiveScale
            val sink = SolveStatsSink(backend = "continuous-original-source")
            val context = LpSolveContext(
                certificationPolicy = LpCertificationPolicy { certifier, successful ->
                    successful && certifier == LpCertifier.SAFE_OBJECTIVE
                },
            )
            val params = LpParams(lpPlan = LpPlan(bounding = true))
            LpEngine(compiled.model, objective, params, sink, context, exactCertifier = ExactLpCertifier(context)).use {
                    engine
                ->
                val relaxer = assertNotNull(engine.lpRelaxer)

                assertEquals(8L, compiled.objectiveScale)
                assertEquals(scaledMinimum, engine.rootLpRelaxationBound(relaxer, emptyList()))
                assertTrue(
                    engine.sparseSafePrune(
                        relaxer,
                        PropagationSession(compiled.model),
                        scaledMinimum - scaledStep,
                        sink,
                        ExecutionControl.Never,
                        -1,
                        true,
                        null,
                        false,
                    ).prune,
                )
                assertFalse(
                    engine.sparseCertifiedPrune(
                        relaxer,
                        PropagationSession(compiled.model),
                        scaledMinimum,
                        sink,
                        ExecutionControl.Never,
                    ).prune,
                )
            }
        }
    }
}
