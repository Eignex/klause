package com.eignex.klause.lp.bounding

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.cut.NumericalMpsCutSource
import com.eignex.klause.lp.cut.NumericalMpsRootSeed
import com.eignex.klause.lp.cut.numericalMpsRootBound
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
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
    fun `a retained float owner should use the current sibling interval`() {
        val result = withNode(sourceCuts = true) { engine, session, sink ->
            assertTrue(prunes(engine, session, sink, 0.65))
            session.popLast()
            session.pinInt(1, 1)

            val sibling = prunes(engine, session, sink, 0.65)
            assertTrue(sink.lp.snapshot().phases.any { (stage, stats) ->
                stage.contains("FLOAT_UNCUT_OWNER") && "RETAINED" in stats.outcomes
            })
            sibling
        }

        assertFalse(result)
    }

    @Test
    fun `the first cut-free scope should accept its original source root basis`() {
        withNode(sourceCuts = true, seedRoot = true) { engine, session, sink ->
            val result = prunes(engine, session, sink, 0.65)

            assertTrue(sink.lp.snapshot().phases.any { (stage, stats) ->
                stage.contains("FLOAT_UNCUT_OWNER") && "ROOT_BASIS_ACCEPTED" in stats.outcomes
            })
            result
        }
    }

    private fun prunes(cutoff: Double, sourceCuts: Boolean): Boolean = withNode(sourceCuts) { engine, session, sink ->
        prunes(engine, session, sink, cutoff)
    }

    private fun prunes(engine: LpEngine, session: PropagationSession, sink: SolveStatsSink, cutoff: Double): Boolean =
        engine.lpBoundAndFix(assertNotNull(engine.lpRelaxer), session, cutoff, sink, -1, true, ExecutionControl.Never).prune

    private fun withNode(
        sourceCuts: Boolean,
        seedRoot: Boolean = false,
        run: (LpEngine, PropagationSession, SolveStatsSink) -> Boolean,
    ): Boolean {
        val policy = SemanticOverrides(feasibilityTolerance = SourceTolerance(
            absolute = SemanticRational.of(BIG_ONE, bigIntOf(10L)),
        ))
        val mps = Mps.parse(
            "ROWS\n N COST\n G R\nCOLUMNS\n M0 'MARKER' 'INTORG'\n X COST 1 R 1\n Z R 0.4\n" +
                " M1 'MARKER' 'INTEND'\n Y COST 3 R 1\nRHS\n RHS R 0.5\n" +
                "BOUNDS\n BV B X\n BV B Z\n LO B Y 0\nENDATA", policy,
        )
        val source = assertNotNull(mps.toLinearSourceProblem())
        val view = assertNotNull(lowerLinearSource(source, ProblemSettings(), true, ExecutionControl.Never))
        val objective = assertNotNull(view.objective).toLinearObjective()
        var rootSeed: NumericalMpsRootSeed? = null
        if (seedRoot) {
            numericalMpsRootBound(NumericalMpsCutSource(source, view.columns), false, ProductionLpEngineFactory,
                ExecutionControl.Never, onBasis = { rootSeed = it })
        }
        val lp = if (sourceCuts) {
            LpConfig.AUTO.withNumericalMpsCutSource(NumericalMpsCutSource(source, view.columns, rootSeed = rootSeed))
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
