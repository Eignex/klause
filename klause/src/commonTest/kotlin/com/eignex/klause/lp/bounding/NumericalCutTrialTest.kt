package com.eignex.klause.lp.bounding

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.cut.NumericalMpsCutSource
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class NumericalCutTrialTest {
    @Test
    fun `a widened source cut should close an open committed float node`() {
        assertFalse(prunes(0.65, sourceCuts = false))
        assertTrue(prunes(0.65, sourceCuts = true))
    }

    @Test
    fun `a float cut bound should admit a point using declaration tolerance`() {
        assertFalse(prunes(0.75, sourceCuts = true))
    }

    @Test
    fun `near cutoff admission should decline a distant ordinary point`() {
        withWorker(sourceCuts = true, nearCutoffOnly = true) { engine, session, sink ->
            assertFalse(query(engine, session, sink, 0.65))
            assertTrue(sink.lp.snapshot().phases.values.any { "POINT_TOO_FAR" in it.outcomes })
        }
    }

    @Test
    fun `receipt only should leave a cut supported node open`() {
        withWorker(sourceCuts = true, receiptOnly = true, trace = true) { engine, session, sink ->
            assertFalse(query(engine, session, sink, 0.65))
            assertTrue(sink.lp.snapshot().phases.any { (stage, stats) ->
                stage.endsWith("_FLOAT_SCOPE_CONSULTATION") &&
                    stats.outcomes.keys.singleOrNull()?.endsWith("_BOUND_WITHHELD") == true
            })
        }
    }

    @Test
    fun `the scope trace should record a cutoff read after a premise retracts`() {
        withWorker(sourceCuts = true, trace = true) { engine, session, sink ->
            val observation = assertNotNull(engine.numericalCutTrial?.scopeTrace)
            observation.beforeNode(engine, session, 0.75, 0.75, 0.75)
            assertFalse(query(engine, session, sink, 0.75))
            session.popLast()

            observation.beforeNode(engine, session, 0.75, 0.65, 0.65)

            val readings = sink.lp.snapshot().phases.values.flatMap { it.outcomes.keys }
            assertTrue(readings.any { it.endsWith("_LIVE0_BOX0_POINT1_BELOW1") })
        }
    }

    private fun prunes(cutoff: Double, sourceCuts: Boolean): Boolean = withWorker(sourceCuts) { engine, session, sink ->
        query(engine, session, sink, cutoff)
    }

    private fun query(engine: LpEngine, session: PropagationSession, sink: SolveStatsSink, cutoff: Double): Boolean =
        engine.lpBoundAndFix(assertNotNull(engine.lpRelaxer), session, cutoff, sink, -1, true,
            ExecutionControl.Never).prune

    private fun <T> withWorker(
        sourceCuts: Boolean,
        receiptOnly: Boolean = false,
        trace: Boolean = false,
        nearCutoffOnly: Boolean = false,
        run: (LpEngine, PropagationSession, SolveStatsSink) -> T,
    ): T {
        val policy = SemanticOverrides(feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.of(BIG_ONE, bigIntOf(10L)),
        ))
        val mps = Mps.parse(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 R 1\n Z COST 0\n" +
                " M1 'MARKER' 'INTEND'\n Y COST 3 R 1\nRHS\n RHS R 0.5\n" +
                "BOUNDS\n BV B X\n BV B Z\n LO B Y 0\nENDATA", policy,
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val objective = assertNotNull(view.objective).toLinearObjective()
        val lp = if (sourceCuts) {
            LpConfig.AUTO.withNumericalMpsCutSource(NumericalMpsCutSource(source, view.columns,
                receiptOnly = receiptOnly, traceScopes = trace, nearCutoffOnly = nearCutoffOnly))
        } else LpConfig.AUTO
        val sink = SolveStatsSink("numerical-cut-trial")
        val session = PropagationSession(view.model)
        session.pinInt(1, 0)
        return LpEngine(view.model, objective, LpParams(lpConfig = lp), sink,
            solveContext = LpSolveContext.finite(numerical = true)).use { engine ->
            engine.cpAdapter.attach(session, feasibility = false)
            run(engine, session, sink)
        }
    }
}
