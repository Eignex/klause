package com.eignex.klause.lp.bounding

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpBoundingClosureTest : RuntimeInitializedTest() {
    @Test
    fun `cut infeasibility closes independently of the objective cutoff`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.EQ, 1),
        ))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L))
        val session = PropagationSession(problem)
        val sink = SolveStatsSink("cut-closure")
        boundingEngine(problem, objective, sink).use { engine ->
            val relaxer = assertNotNull(engine.lpRelaxer)
            val base = assertNotNull(engine.nodeRelaxation(relaxer, session))
            assertTrue(engine.cutPool.add(Cut(base.intColOf, longArrayOf(1L, 1L, 1L),
                Relation.GE, 2L, global = true), base))

            val result = engine.safePrune(session, 100.0, sink)

            assertTrue(result.prune)
            assertEquals(Double.POSITIVE_INFINITY, engine.lastPruneBound)
        }
    }

    @Test
    fun `mixed row conflict closes independently of the objective cutoff`() {
        for (learn in listOf(false, true)) {
            val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), arrayOf(
                Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.5),
            ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(0.25))
            val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
            val session = PropagationSession(problem)
            val sink = SolveStatsSink("mixed-row-closure")
            boundingEngine(problem, objective, sink).use { engine ->
                val result = engine.safePrune(session, 100.0, sink, learn = learn)

                assertTrue(result.prune)
                assertEquals(Double.POSITIVE_INFINITY, engine.lastPruneBound)
            }
        }
    }

    @Test
    fun `strict source infeasibility closes independently of the objective cutoff`() {
        val problem = Problem(0, 0, emptyArray(), arrayOf(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, -1.0),
                LinearOp.GE, -2.0, strict = true),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.GE, 3.0),
        ), numRealVars = 2, realLower = doubleArrayOf(0.0, 0.0), realUpper = doubleArrayOf(1.0, 1.0))
        val session = PropagationSession(problem)
        val sink = SolveStatsSink("strict-closure")
        boundingEngine(problem, LinearObjective(realCoefficients = doubleArrayOf(1.0, 1.0)), sink).use { engine ->
            val result = engine.safePrune(session, 100.0, sink)

            assertTrue(result.prune)
            assertEquals(Double.POSITIVE_INFINITY, engine.lastPruneBound)
        }
    }

    @Test
    fun `strict source dominance retains the proved bound above the gap cutoff`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 5)), arrayOf(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0),
                LinearOp.GE, 2.5, strict = true),
        ), numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val session = PropagationSession(problem)
        val sink = SolveStatsSink("strict-bound-closure")
        boundingEngine(problem, LinearObjective(intCoefficients = longArrayOf(1L)), sink).use { engine ->
            val result = engine.safePrune(session, 1.0, sink)

            assertTrue(result.prune)
            assertEquals(1.5, engine.lastPruneBound)
        }
    }

    @Test
    fun `objective propagation conflict closes independently of the objective cutoff`() {
        for (learn in listOf(false, true)) {
            val problem = Problem(0, 4,
                arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3)),
                arrayOf(
                    Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                    Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
                    Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
                    Linear(intArrayOf(2, 2, 2, -1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 0),
                ))
            val session = PropagationSession(problem)
            val sink = SolveStatsSink("objective-conflict-closure")
            boundingEngine(problem, LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1)), sink).use { engine ->
                val result = engine.sparseSafePrune(assertNotNull(engine.lpRelaxer), session, 100.0,
                    sink, ExecutionControl.Never, 3, true, learn = learn)

                assertTrue(result.prune)
                assertEquals(Double.POSITIVE_INFINITY, engine.lastPruneBound)
            }
        }
    }

    @Test
    fun `lagrangian dual prune records proved lower bound above cutoff`() {
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 4) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L))
        val session = PropagationSession(problem)
        val sink = SolveStatsSink("lagrangian-bound-closure")
        LpEngine(problem, objective, LpParams(lpPlan = LpPlan(lagrangian = true)), sink,
            LpSolveContext.Production).use { engine ->
            val pruned = engine.pruneNode(session, 2.0, objectiveVar = -1, objectiveAscending = true)

            assertTrue(pruned)
            assertEquals(3.0, engine.lastPruneBound)
        }
    }

    @Test
    fun `lagrangian infeasibility prune closes independently of the objective cutoff`() {
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 1) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L, 1L))
        val session = PropagationSession(problem)
        val sink = SolveStatsSink("lagrangian-infeasible-closure")
        LpEngine(problem, objective, LpParams(lpPlan = LpPlan(lagrangian = true)), sink,
            LpSolveContext.Production).use { engine ->
            val pruned = engine.pruneNode(session, 100.0, objectiveVar = -1, objectiveAscending = true)

            assertTrue(pruned)
            assertEquals(Double.POSITIVE_INFINITY, engine.lastPruneBound)
        }
    }

    @Test
    fun `mixed integer-real objective with negative real term is not pruned by lagrangian arm`() {
        val problem = Problem(
            0,
            3,
            Array(3) { IntDomain(0, 2) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val objective = LinearObjective(
            intCoefficients = longArrayOf(1L, 1L, 1L),
            realCoefficients = doubleArrayOf(-10.0),
        )
        val session = PropagationSession(problem)
        val sink = SolveStatsSink("lagrangian-real-objective")
        LpEngine(problem, objective, LpParams(lpPlan = LpPlan(lagrangian = true)), sink,
            LpSolveContext.Production).use { engine ->
            val pruned = engine.pruneNode(session, 3.0, objectiveVar = -1, objectiveAscending = true)

            assertFalse(pruned)
        }
    }
}
