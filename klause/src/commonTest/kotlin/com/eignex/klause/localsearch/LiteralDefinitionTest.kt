package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.FunctionalObjective
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LiteralDefinitionTest {
    @Test
    fun `arithmetic objective hotspots should retain source input order`() {
        val problem = Problem(
            0,
            5,
            Array(5) { IntDomain(0, 4) },
            arrayOf<Factor>(Product(0, 1, 2), Product(2, 3, 4)),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem))
        val shaping = ObjectiveShaping()
        shaping.objective = assertNotNull(sweep.functionalObjective(intArrayOf(4), longArrayOf(1), 0, true))
        val rng = Random(3)
        val control = Random(3)
        val sourceInputs = intArrayOf(0, 1, 3)

        repeat(16) {
            assertEquals(sourceInputs[control.nextInt(sourceInputs.size)], shaping.objectiveHotSpotIntVar(rng))
        }
    }

    @Test
    fun `hinted literal channels should follow free Boolean inputs`() {
        for (bound in listOf(0, 1)) {
            val problem = Problem(
                1,
                1,
                arrayOf(IntDomain(0, 1)),
                arrayOf<Factor>(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, bound)),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(0))).network(1, 1)
            state.assignment.setBool(0, false)
            state.assignment.setInt(0, if (bound == 1) 0L else 1L)
            state.recompute()

            val predicted = state.netDelta(Move.BoolFlip(0))
            state.apply(Move.BoolFlip(0))

            assertEquals(if (bound == 1) 1L else 0L, state.assignment.intValue(0))
            assertEquals(0L, predicted)
            assertEquals(0L, state.cost)
            state.recompute()
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `clipped channels should preserve source predicates during seeding`() {
        val problem = Problem(
            1,
            2,
            arrayOf(IntDomain(0, 2), IntDomain(1, 1)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 0),
            ),
        )
        val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignment.setInt(0, 0)
        state.assignment.setBool(0, false)

        sweep.sweep(state.assignment, state.rootDomains, problem.factors)
        state.recompute()

        assertTrue(state.assignment.boolValue(0))
        assertEquals(1L, state.assignment.intValue(1))
        assertEquals(0, state.factorDegree[0])
        assertTrue(state.factorDegree[1] > 0)
        assertTrue(state.cost > 0L)
    }

    @Test
    fun `predicates constrained outside channel cones should retain Boolean repairs`() {
        val problem = Problem(
            1,
            2,
            arrayOf(IntDomain(0, 2), IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                Clause(intArrayOf(Lit.make(0, true))),
            ),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1))).network(2, 1)
        state.assignment.setInt(0, 0)
        state.assignment.setInt(1, 1)
        state.assignment.setBool(0, true)
        state.recompute()

        state.moveSink.addBoolFlip(0)
        val move = state.moveSink.list.single()
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(0L, state.assignment.intValue(1))
        assertTrue(state.factorDegree[0] > 0)
        assertEquals(0, state.factorDegree[1])
        assertTrue(state.factorDegree[2] > 0)
        assertEquals(state.cost, predicted)
        val cost = state.cost
        state.recompute()
        assertEquals(cost, state.cost)
    }

    @Test
    fun `unhinted and wider channels should remain searchable`() {
        for (hinted in listOf(false, true)) {
            val problem = Problem(
                1,
                1,
                arrayOf(IntDomain(0, if (hinted) 2L else 1L)),
                arrayOf<Factor>(Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1)),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            val hints = if (hinted) intArrayOf(0) else intArrayOf()
            state.invariants = DefinitionalSweep.infer(problem, hints)?.network(1, 1)

            state.moveSink.addIntSet(0, 1)

            assertEquals(Move.IntSet(0, 1), state.moveSink.list.single())
        }
    }

    @Test
    fun `competing channel definitions should remain searchable`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
            ),
        )

        val sweep = DefinitionalSweep.infer(problem, intArrayOf(0))

        assertNull(sweep)
    }

    @Test
    fun `cyclic predicate channel and product cones should remain searchable`() {
        val problem = Problem(
            1,
            3,
            arrayOf(IntDomain(0, 1), IntDomain(1, 1), IntDomain(0, 1)),
            arrayOf<Factor>(
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 1),
                Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Product(0, 1, 2),
            ),
        )

        val sweep = DefinitionalSweep.infer(problem, intArrayOf(0))

        assertNull(sweep)
    }

    @Test
    fun `functional gradients should follow free Boolean channel leaves`() {
        for (bound in listOf(0, 1)) {
            val problem = Problem(
                1,
                3,
                arrayOf(IntDomain(0, 1), IntDomain(3, 3), IntDomain(0, 3)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, bound),
                    Product(0, 1, 2),
                ),
            )
            val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(0)))
            val objective = assertNotNull(sweep.functionalObjective(intArrayOf(2), longArrayOf(1), 0, true))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.invariants = sweep.network(3, 1)
            state.assignment.setBool(0, false)
            state.assignment.setInt(1, 3)
            sweep.sweep(state.assignment, state.rootDomains)
            state.recompute()
            val before = objective.evaluate(state.assignment)
            val move = Move.BoolFlip(0)

            val predicted = objective.deltaIfApplied(state.assignment, move)
            val probed = state.objectiveDelta(objective, move)
            state.apply(move)

            assertEquals(if (bound == 1) 3.0 else 0.0, objective.evaluate(state.assignment))
            assertEquals(objective.evaluate(state.assignment) - before, predicted)
            assertEquals(predicted, probed)
            assertEquals(0L, state.cost)
            assertEquals(setOf(0), (objective as FunctionalObjective).boolLeafVars.toSet())
        }
    }

    @Test
    fun `unary predicate channel products should agree with source truth tables`() {
        for (op in LinearOp.entries) {
            for (coefficient in listOf(-1, 1)) {
                for (bound in listOf(0, 1)) {
                    val problem = Problem(
                        1,
                        4,
                        arrayOf(IntDomain(-2, 2), IntDomain(0, 1), IntDomain(3, 3), IntDomain(0, 3)),
                        arrayOf<Factor>(
                            Linear.reified(Lit.make(0, true), intArrayOf(coefficient), intArrayOf(0), op, 0),
                            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, bound),
                            Product(1, 2, 3),
                        ),
                    )
                    val sweep = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1)))
                    val objective = assertNotNull(
                        sweep.functionalObjective(
                            intArrayOf(3),
                            longArrayOf(2),
                            7,
                            false,
                            intArrayOf(0),
                            longArrayOf(5),
                        ),
                    )
                    val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
                    state.invariants = sweep.network(4, 1)
                    state.assignment.setInt(0, -2)
                    state.assignment.setInt(2, 3)
                    sweep.sweep(state.assignment, state.rootDomains)
                    state.recompute()
                    for (value in -2L..2L) {
                        val activity = coefficient * value
                        val holds = when (op) {
                            LinearOp.EQ -> activity == 0L
                            LinearOp.NE -> activity != 0L
                            LinearOp.LE -> activity <= 0L
                            LinearOp.GE -> activity >= 0L
                        }
                        val channel = if (holds == (bound == 1)) 1L else 0L
                        val expected = -(7L + 6L * channel + if (holds) 5L else 0L).toDouble()
                        val before = objective.evaluate(state.assignment)
                        val move = Move.IntSet(0, value)
                        val predicted = objective.deltaIfApplied(state.assignment, move)
                        val probed = state.objectiveDelta(objective, move)
                        state.apply(move)

                        assertEquals(3L * channel, state.assignment.intValue(3))
                        assertEquals(expected - before, predicted)
                        assertEquals(predicted, probed)
                        assertEquals(0L, state.cost)
                    }
                }
            }
        }
    }

    @Test
    fun `ordered predicates with other Boolean consumers should remain searched`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.NE)) {
            val problem = Problem(
                1,
                2,
                arrayOf(IntDomain(-2, 2), IntDomain(0, 1)),
                arrayOf<Factor>(
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), op, 0),
                    Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
                    Clause(intArrayOf(Lit.make(0, true))),
                ),
            )
            val network = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1))).network(2, 1)

            assertTrue(network.isDefinedInt(1))
            assertTrue(!network.isDefinedBool(0))
        }
    }
}
