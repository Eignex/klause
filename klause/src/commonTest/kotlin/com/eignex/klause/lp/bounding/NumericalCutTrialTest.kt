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
import kotlin.test.assertEquals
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
    fun `a stronger incumbent should consume a cut bound on its committed scope`() {
        withWorker(sourceCuts = true) { engine, session, sink ->
            assertFalse(query(engine, session, sink, 0.75))

            assertTrue(query(engine, session, sink, 0.65))

            assertEquals(1L, inheritedPrunes(sink))
        }
    }

    @Test
    fun `releasing a committed premise should prevent inherited pruning`() {
        withWorker(sourceCuts = true) { engine, session, sink ->
            assertFalse(query(engine, session, sink, 0.75))
            session.popLast()
            session.pinInt(1, 1)

            query(engine, session, sink, 0.65)

            assertEquals(0L, inheritedPrunes(sink))
        }
    }

    private fun inheritedPrunes(sink: SolveStatsSink): Long =
        sink.lp.snapshot().phases.values.sumOf { it.outcomes["INHERITED_BOUND_PRUNE"] ?: 0L }

    private fun prunes(cutoff: Double, sourceCuts: Boolean): Boolean = withWorker(sourceCuts) { engine, session, sink ->
        query(engine, session, sink, cutoff)
    }

    private fun query(engine: LpEngine, session: PropagationSession, sink: SolveStatsSink, cutoff: Double): Boolean =
        engine.lpBoundAndFix(assertNotNull(engine.lpRelaxer), session, cutoff, sink, -1, true,
            ExecutionControl.Never).prune

    private fun <T> withWorker(sourceCuts: Boolean, run: (LpEngine, PropagationSession, SolveStatsSink) -> T): T {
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
            LpConfig.AUTO.withNumericalMpsCutSource(NumericalMpsCutSource(source, view.columns))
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
