package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.conditionedRoot
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MonotoneClausePrimalTest {
    @Test
    fun `a completed model should be polished after its search slice ends`() {
        val problem = switchedCover(numBoolVars = 3)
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
        val problem = switchedCover(numBoolVars = 3)
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 0L))
        val primal = clausePrimal(BacktrackSolver(problem), objective)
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
            boolProblem(
                4,
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(3, true))),
            ).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(0L, 0L, 1L, 2L))
        val primal = clausePrimal(solver, objective)
        primal.use {
            val sample = assertNotNull(it.advance())
            assertEquals(1L, objective.evaluateLong(sample))
            assertTrue(sample.bools[0] || sample.bools[1])
        }
    }

    @Test
    fun `polishing should preserve caller pins on free variables`() {
        val solver = BacktrackSolver(switchedCover(numBoolVars = 3))
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 0L))
        val primal = clausePrimal(
            solver,
            objective,
            BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(2 to true))),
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
            boolProblem(12, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L))
        val primal = clausePrimal(solver, objective)
        primal.use { probe ->
            var sample = probe.advance(sliceNodes = 1L)
            repeat(30) { if (sample == null && !probe.isDone) sample = probe.advance(sliceNodes = 1L) }
            assertEquals(0L, objective.evaluateLong(assertNotNull(sample)))
        }
    }

    @Test
    fun `a feasible decision model should supply an incumbent`() {
        val solver = BacktrackSolver(
            boolProblem(
                3,
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
            ).bake(),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(1L))
        val primal = clausePrimal(solver, objective)
        primal.use {
            val sample = assertNotNull(it.advance())
            assertEquals(0L, objective.evaluateLong(sample))
            assertTrue(sample.bools[1] != sample.bools[2])
        }
    }

    @Test
    fun `clausal trials should retain original coordinates and caller pins`() {
        val solver = BacktrackSolver(
            boolProblem(
                33,
                Clause(intArrayOf(Lit.make(28, true), Lit.make(31, true))),
                Clause(intArrayOf(Lit.make(29, true), Lit.make(31, false))),
            ).bake(),
        )
        val objective = LinearObjective(
            boolWeights = LongArray(33).apply {
                this[28] = 1L
                this[29] = 2L
            },
        )
        val primal = clausePrimal(
            solver,
            objective,
            BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = mapOf(32 to true))),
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
        val problem = switchedCover(numBoolVars = 4)
            .conditionedRoot(Assumptions(bools = mapOf(3 to true)), ExecutionControl.Never)
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L))
        val primal = clausePrimal(BacktrackSolver(problem), objective)

        primal.use {
            val sample = assertNotNull(it.advance())

            assertTrue(sample.bools[3])
            assertEquals(1L, objective.evaluateLong(sample))
        }
    }

    @Test
    fun `a negative occurrence of a costly variable should disable the probe`() {
        val solver = BacktrackSolver(
            boolProblem(1, Clause(intArrayOf(Lit.make(0, false)))).bake(),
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
        val primal = clausePrimal(
            solver,
            LinearObjective(boolWeights = longArrayOf(1L)),
            cancellation = ExecutionControl { true },
        )
        primal.use { assertNull(it.advance()) }
    }

    @Test
    fun `objectives with more than 64 positive cost variables should still run the clause primal`() {
        val costCount = 80
        val clauses = Array<Factor>(costCount) { index ->
            Clause(intArrayOf(Lit.make(index, true), Lit.make(costCount + index, true)))
        }
        val problem = Problem(2 * costCount, 0, emptyArray(), clauses).bake()
        val objective = LinearObjective(boolWeights = LongArray(2 * costCount) { if (it < costCount) 1L else 0L })
        val primal = assertNotNull(
            MonotoneClausePrimal.create(
                BacktrackSolver(problem),
                objective,
                BacktrackParams(randomSeed = 0L),
                ExecutionControl.Never,
            ),
        )

        primal.use {
            var best = Long.MAX_VALUE
            var bestSample: Sample? = null
            while (!it.isDone) {
                val sample = it.advance() ?: break
                val cost = objective.evaluateLong(sample)
                if (cost < best) {
                    best = cost
                    bestSample = sample
                }
            }
            val witness = assertNotNull(bestSample)
            assertEquals(0L, best)
            assertTrue(
                problem.factors.all { factor ->
                    (factor as Clause).literals.any { literal ->
                        Lit.evaluate(literal, witness.bools[Lit.variable(literal)])
                    }
                },
            )
        }
    }

    @Test
    fun `a zero node slice should pause without ending the clause primal`() {
        val problem = switchedCover(numBoolVars = 3)
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L, 0L))
        val primal = clausePrimal(BacktrackSolver(problem), objective)

        primal.use {
            assertNull(it.advance(sliceNodes = 0L))
            assertFalse(it.isDone)
            val sample = assertNotNull(it.advance())
            assertEquals(1L, objective.evaluateLong(sample))
        }
    }

    @Test
    fun `a small work slice should pause multi variable repair trials and resume to completion`() {
        val costVars = 6
        val fillerClauses = 600
        val numVars = 2 * costVars + 2 * fillerClauses
        val clauses = ArrayList<Clause>(2 * costVars + fillerClauses)
        for (i in 0 until costVars) {
            val aux = costVars + i
            clauses += Clause(intArrayOf(Lit.make(i, true), Lit.make(aux, true)))
            clauses += Clause(intArrayOf(Lit.make(i, true), Lit.make(aux, false)))
        }
        for (i in 0 until fillerClauses) {
            val base = 2 * costVars + 2 * i
            clauses += Clause(intArrayOf(Lit.make(base, true), Lit.make(base + 1, true)))
        }
        val problem = Problem(numVars, 0, emptyArray(), clauses.toTypedArray<Factor>()).bake()
        val objective = LinearObjective(boolWeights = LongArray(numVars) { if (it < costVars) 1L else 0L })
        val primal = clausePrimal(BacktrackSolver(problem), objective)

        primal.use {
            var steps = 0
            while (!it.isDone && steps < 200) {
                it.advance(sliceNodes = 1L)
                steps++
            }
            assertTrue(steps > 1, "expected small work slices to pause before exhausting all trials")
            assertTrue(it.isDone)
        }
    }

    @Test
    fun `polishing should pause and resume cleanly across small work slices`() {
        val costVars = 40
        val clausesPerCost = 60
        val freeVar = costVars
        val clauses = ArrayList<Factor>(costVars * clausesPerCost)
        for (i in 0 until costVars) {
            for (copy in 0 until clausesPerCost) {
                clauses += Clause(intArrayOf(Lit.make(i, true), Lit.make(freeVar, true)))
            }
        }
        val problem = Problem(costVars + 1, 0, emptyArray(), clauses.toTypedArray()).bake()
        val objective = LinearObjective(boolWeights = LongArray(costVars + 1) { if (it < costVars) 1L else 0L })
        val primal = clausePrimal(BacktrackSolver(problem), objective)

        primal.use {
            var sample: Sample? = null
            var pauses = 0
            while (sample == null && !it.isDone && pauses < 200) {
                sample = it.advance(sliceNodes = 1L)
                if (sample == null) pauses++
            }
            val witness = assertNotNull(sample)
            assertTrue(pauses > 0, "expected polishing to pause across 1-node slices")
            assertEquals(0L, objective.evaluateLong(witness))
        }
    }

    // Clauses (0 or 2) and (1 or not 2): variable 2 chooses which costly variable is needed.
    private fun switchedCover(numBoolVars: Int) = boolProblem(
        numBoolVars,
        Clause(intArrayOf(Lit.make(0, true), Lit.make(2, true))),
        Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
    ).bake()

    private fun clausePrimal(
        solver: BacktrackSolver,
        objective: LinearObjective,
        params: BacktrackParams = BacktrackParams(randomSeed = 0L),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): MonotoneClausePrimal = assertNotNull(MonotoneClausePrimal.create(solver, objective, params, cancellation))
}
