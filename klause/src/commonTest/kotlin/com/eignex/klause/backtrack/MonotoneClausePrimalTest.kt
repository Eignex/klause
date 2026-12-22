package com.eignex.klause.backtrack

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MonotoneClausePrimalTest {
    @Test
    fun `a completed model should be polished after its search slice ends`() {
        val problem = Problem(
            3,
            0,
            emptyArray(),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            ),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L))
        lateinit var primal: MonotoneClausePrimal
        primal = assertNotNull(
            MonotoneClausePrimal.create(
                BacktrackSolver(problem),
                objective,
                BacktrackParams(randomSeed = 0L, cancellation = ExecutionControl { primal.models > 1L }),
                ExecutionControl.Never,
            ),
        )

        primal.use {
            val sample = assertNotNull(it.advance())

            assertEquals(1L, objective.evaluateLong(sample))
            assertTrue(sample.bools[0])
            assertTrue(!sample.bools[2])
        }
    }

    @Test
    fun `closing should keep the work its walk already charged`() {
        val pairs = 600
        val problem = Problem(2 * pairs, 0, emptyArray(), Array(pairs) {
            Clause(intArrayOf(Lit.make(2 * it, true), Lit.make(2 * it + 1, true)))
        }).bake()
        val objective = LinearObjective(boolWeights = LongArray(2 * pairs) { if (it < 4) 1L else 0L })
        val primal = assertNotNull(MonotoneClausePrimal.create(
            BacktrackSolver(problem), objective, BacktrackParams(randomSeed = 1L), ExecutionControl.Never,
        ))
        assertNotNull(primal.advance())
        val charged = primal.work

        primal.close()

        assertTrue(primal.work >= charged, "${primal.work} after $charged")
    }

    @Test
    fun `greedy feasible assumptions should preserve hard clauses and improve cost`() {
        val problem = Problem(
            3,
            0,
            emptyArray(),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            ),
        ).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 0L))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                BacktrackSolver(problem),
                objective,
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )
        primal.use {
            val sample = assertNotNull(it.advance())
            assertEquals(1L, objective.evaluateLong(sample))
            assertTrue(
                problem.factors.all { factor ->
                    (factor as Clause).literals.any { literal ->
                        Lit.evaluate(literal, sample.bools[Lit.variable(literal)])
                    }
                },
            )
            while (!it.isDone) it.advance()
        }
    }

    @Test
    fun `relaxation channels should retain the necessary source cost`() {
        val solver = BacktrackSolver(
            Problem(
                4,
                0,
                emptyArray(),
                arrayOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                    Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                    Clause(intArrayOf(Lit.make(1, false), Lit.make(3, true))),
                ),
            ).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(0L, 0L, 1L, 2L))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                solver,
                objective,
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )
        primal.use {
            val sample = assertNotNull(it.advance())
            assertEquals(1L, objective.evaluateLong(sample))
            assertTrue(sample.bools[0] || sample.bools[1])
        }
    }

    @Test
    fun `polishing should preserve caller pins on free variables`() {
        val solver = BacktrackSolver(
            Problem(
                3,
                0,
                emptyArray(),
                arrayOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                    Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
                ),
            ).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 0L))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                solver,
                objective,
                BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(2 to true))),
                ExecutionControl.Never,
            ),
        )
        primal.use {
            val sample = assertNotNull(it.advance())
            assertEquals(2L, objective.evaluateLong(sample))
            assertTrue(sample.bools[2])
        }
    }

    @Test
    fun `a feasibility trial should resume across small work slices`() {
        val solver = BacktrackSolver(
            Problem(
                12,
                0,
                emptyArray(),
                arrayOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))),
            ).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                solver,
                objective,
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )
        primal.use { probe ->
            var sample = probe.advance(sliceNodes = 1L)
            repeat(30) { if (sample == null && !probe.isDone) sample = probe.advance(sliceNodes = 1L) }
            assertEquals(0L, objective.evaluateLong(assertNotNull(sample)))
        }
    }

    @Test
    fun `a feasible decision model should supply an incumbent`() {
        val solver = BacktrackSolver(
            Problem(
                3,
                0,
                emptyArray(),
                arrayOf(
                    Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
                    Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
                    Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
                ),
            ).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                solver,
                objective,
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )
        primal.use {
            val sample = assertNotNull(it.advance())
            assertEquals(0L, objective.evaluateLong(sample))
            assertTrue(sample.bools[1] != sample.bools[2])
        }
    }

    @Test
    fun `clausal trials should retain original coordinates and caller pins`() {
        val solver = BacktrackSolver(
            Problem(
                33,
                0,
                emptyArray(),
                arrayOf(
                    Clause(intArrayOf(Lit.make(28, true), Lit.make(31, true))),
                    Clause(intArrayOf(Lit.make(29, true), Lit.make(31, false))),
                ),
            ).bake(),
        )
        val objective = LinearObjective(
            boolWeights = LongArray(33).apply {
                this[28] = 1L
                this[29] = 2L
            },
        )
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                solver,
                objective,
                BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(32 to true))),
                ExecutionControl.Never,
            ),
        )

        primal.use {
            val sample = assertNotNull(it.advance())

            assertEquals(33, sample.bools.size)
            assertEquals(1L, objective.evaluateLong(sample))
            assertTrue(sample.bools[28])
            assertTrue(sample.bools[32])
        }
    }

    @Test
    fun `baked root pins should survive clausal trials`() {
        val problem = Problem(
            4,
            0,
            emptyArray(),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            ),
        ).bake().conditionedRoot(Assumptions(bools = mapOf(3 to true)), ExecutionControl.Never)
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L))
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                BacktrackSolver(problem),
                objective,
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )

        primal.use {
            val sample = assertNotNull(it.advance())

            assertTrue(sample.bools[3])
            assertEquals(1L, objective.evaluateLong(sample))
        }
    }

    @Test
    fun `a negative occurrence of a costly variable should disable the probe`() {
        val solver = BacktrackSolver(
            Problem(
                1,
                0,
                emptyArray(),
                arrayOf(Clause(intArrayOf(Lit.make(0, false)))),
            ).bake(),
        )
        assertNull(
            MonotoneClausePrimal.create(
                solver,
                LinearObjective(boolWeights = longArrayOf(1L)),
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )
    }

    @Test
    fun `pinned costly variables should disable the probe`() {
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())
        assertNull(
            MonotoneClausePrimal.create(
                solver,
                LinearObjective(boolWeights = longArrayOf(1L)),
                BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(0 to true))),
                ExecutionControl.Never,
            ),
        )
    }

    @Test
    fun `a cancelled probe should publish no candidate`() {
        val solver = BacktrackSolver(Problem(1, 0, emptyArray(), emptyArray()).bake())
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                solver,
                LinearObjective(boolWeights = longArrayOf(1L)),
                BacktrackParams(randomSeed = 0L),
                ExecutionControl { true },
            ),
        )
        primal.use { assertNull(it.advance()) }
    }
}
