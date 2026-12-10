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
    fun `withholding a checked source cut bound should leave the committed node open`() {
        assertFalse(prunes(0.65, sourceCuts = true, receiptOnly = true))
    }

    private fun prunes(cutoff: Double, sourceCuts: Boolean, receiptOnly: Boolean = false): Boolean {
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
            LpConfig.AUTO.withNumericalMpsCutSource(NumericalMpsCutSource(source, view.columns, receiptOnly))
        } else LpConfig.AUTO
        val sink = SolveStatsSink("numerical-cut-trial")
        val session = PropagationSession(view.model)
        session.pinInt(1, 0)
        return LpEngine(view.model, objective, LpParams(lpConfig = lp), sink,
            solveContext = LpSolveContext.finite(numerical = true)).use { engine ->
            engine.cpAdapter.attach(session, feasibility = false)
            val result = engine.lpBoundAndFix(assertNotNull(engine.lpRelaxer), session, cutoff, sink, -1, true,
                ExecutionControl.Never)
            if (receiptOnly) assertTrue(sink.lp.snapshot().phases.values.any { "BOUND_WITHHELD" in it.outcomes })
            result.prune
        }
    }
}
