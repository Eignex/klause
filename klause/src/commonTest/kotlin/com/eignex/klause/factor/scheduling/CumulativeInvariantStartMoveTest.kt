package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.scheduling.internals.CumulativeLsState
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Move.IntSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CumulativeInvariantStartMoveTest {
    @Test
    fun `unequal duration start swaps should repair jointly improving overloads`() {
        for (variableFootprints in listOf(false, true)) {
            val factor = Cumulative(
                intArrayOf(0, 1, 2, 3),
                longArrayOf(2, 1, 3, 1),
                longArrayOf(1, 1, 1, 1),
                2,
                durationVars = if (variableFootprints) intArrayOf(4, 5, 6, 5) else intArrayOf(),
                resourceVars = if (variableFootprints) intArrayOf(7, 7, 7, 7) else intArrayOf(),
            )
            val problem = intProblem(
                factor,
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(0, 0),
                IntDomain(1, 1),
                IntDomain(2, 2),
                IntDomain(1, 1),
                IntDomain(3, 3),
                IntDomain(1, 1),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignAndRecompute(0, 2, 0, 1, 2, 1, 3, 1)
            state.weights.factorWeights[0] = 3.5

            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

            val move = assertNotNull(
                state.moveSink.list.filterIsInstance<Move.Compound>().firstOrNull {
                    it.parts.toSet() == setOf(IntSet(0, 2), IntSet(1, 0))
                },
            )
            assertEquals(-3.5, state.weightedNetDelta(move))
            state.apply(move)
            assertEquals(0L, state.cost)
            assertEquals(0, state.intPayload[0])
        }
    }

    @Test
    fun `start swap filters should retain ties and worsening overloads`() {
        for (worsening in listOf(false, true)) {
            val values = if (worsening) longArrayOf(0, 3, 0, 1, 3) else longArrayOf(0, 2, 0, 2)
            val durations = if (worsening) longArrayOf(3, 1, 6, 1, 3) else longArrayOf(2, 1, 3, 1)
            val problem = intProblem(
                Cumulative(
                    IntArray(values.size) { it },
                    durations,
                    LongArray(values.size) { 1L },
                    2,
                ),
                *Array(values.size) {
                    if (it < 2) IntDomain(0, values[1]) else IntDomain(values[it], values[it])
                },
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignAndRecompute(*values)
            val swap = Move.Compound(listOf(IntSet(0, values[1]), IntSet(1, 0)))
            assertEquals(if (worsening) 1L else 0L, state.netDelta(swap))

            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

            assertTrue(state.moveSink.list.none { it is Move.Compound })
        }
    }

    @Test
    fun `start swaps should grade every aliased role and restore the profile`() {
        for (alias in listOf("shared starts", "remapped starts", "duration", "resource", "capacity")) {
            val shared = alias == "shared starts" || alias == "remapped starts"
            val source = Cumulative(
                if (shared) {
                    intArrayOf(0, 1, 2, 3, if (alias == "remapped starts") 8 else 0, 1)
                } else {
                    intArrayOf(0, 1, 2, 3)
                },
                if (shared) longArrayOf(2, 1, 3, 1, 1, 1) else longArrayOf(2, 1, 3, 1),
                LongArray(if (shared) 6 else 4) { 1L },
                2,
                durationVars = if (alias == "duration") intArrayOf(1, 4, 5, 4) else intArrayOf(),
                resourceVars = if (alias == "resource") intArrayOf(1, 4, 4, 4) else intArrayOf(),
                capacityVar = if (alias == "capacity") 0 else -1,
            )
            val factor = if (alias == "remapped starts") {
                source.remap(VarRemap(intArrayOf(), intArrayOf(0, 1, 2, 3, 4, 5, 6, 7, 0)))
            } else {
                source
            }
            val problem = intProblem(
                factor,
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(0, 0),
                IntDomain(1, 1),
                IntDomain(1, 1),
                IntDomain(3, 3),
                IntDomain(0, 0),
                IntDomain(0, 0),
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignAndRecompute(0, 2, 0, 1, 1, 3, 0, 0)
            val before = state.cost
            val snapshot = state.assignment.snapshot()
            val payload = state.refPayload[0] as CumulativeLsState
            val usage = payload.usage.copyOf()
            val cap = payload.cap

            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

            val move = assertNotNull(
                state.moveSink.list.filterIsInstance<Move.Compound>().firstOrNull {
                    it.parts.toSet() == setOf(IntSet(0, 2), IntSet(1, 0))
                },
                alias,
            )
            assertEquals(snapshot, state.assignment.snapshot(), alias)
            assertContentEquals(usage, payload.usage, alias)
            assertEquals(before, payload.overage, alias)
            assertEquals(cap, payload.cap, alias)
            val predicted = state.netDelta(move)
            state.apply(move)
            assertEquals(before + predicted, state.cost, alias)
            assertEquals(if (shared) 2L else 0L, state.cost, alias)
        }
    }

    @Test
    fun `start swaps should require two admissible searched coordinates`() {
        for (protection in listOf("domain", "pin", "owner", "definition")) {
            for (protected in 0..1) {
                val factors = arrayListOf<Factor>(
                    Cumulative(
                        intArrayOf(0, 1, 2, 3),
                        longArrayOf(2, 1, 3, 1),
                        longArrayOf(1, 1, 1, 1),
                        2,
                    ),
                )
                if (protection == "definition") factors.add(Product(4, 5, protected))
                val problem = intProblem(
                    arrayOf(
                        IntDomain(0, if (protection == "domain" && protected == 0) 1 else 2),
                        IntDomain(if (protection == "domain" && protected == 1) 1 else 0, 2),
                        IntDomain(0, 0),
                        IntDomain(1, 1),
                        IntDomain(0, 2),
                        IntDomain(1, 1),
                    ),
                    *factors.toTypedArray(),
                )
                val assumptions = if (protection == "pin") {
                    Assumptions.None.withInt(protected, if (protected == 0) 0L else 2L)
                } else {
                    Assumptions.None
                }
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
                if (protection == "owner") state.moveSink.setOwners(IntArray(6) { if (it == protected) 7 else -1 })
                if (protection == "definition") {
                    state.invariants = assertNotNull(DefinitionalSweep.infer(factors.toTypedArray(), 6)).network(6, 0)
                }
                state.assignAndRecompute(0, 2, 0, 1, if (protected == 0) 0 else 2, 1)

                state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

                assertTrue(state.moveSink.list.none { it is Move.Compound }, "$protection/$protected")
            }
        }
    }

    @Test
    fun `start swap grading should include maintained durations in other resources`() {
        val factors = arrayOf<Factor>(
            Cumulative(intArrayOf(0, 1, 2, 3), longArrayOf(2, 1, 3, 1), longArrayOf(1, 1, 1, 1), 2),
            Product(0, 4, 5),
            Cumulative(intArrayOf(6), longArrayOf(6), longArrayOf(2), 1, durationVars = intArrayOf(5)),
        )
        val problem = Problem(
            0,
            7,
            arrayOf(
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(0, 0),
                IntDomain(1, 1),
                IntDomain(3, 3),
                IntDomain(0, 6),
                IntDomain(0, 0),
            ),
            factors,
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(factors, 7)).network(7, 0)
        state.assignAndRecompute(0, 2, 0, 1, 3, 0, 0)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        val move = assertNotNull(
            state.moveSink.list.filterIsInstance<Move.Compound>().firstOrNull {
                it.parts.toSet() == setOf(IntSet(0, 2), IntSet(1, 0))
            },
        )
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(5L, predicted)
        assertEquals(0, state.factorDegree[0])
        assertEquals(6L, state.assignment.intValue(5))
        assertEquals(6L, state.cost)
    }

    @Test
    fun `start repairs should skip tasks without a resource footprint`() {
        for (inactive in listOf(
            "duration",
            "resource",
            "variable duration",
            "variable resource",
            "presence",
            "negated presence",
        )) {
            val optional = inactive == "presence" || inactive == "negated presence"
            val present = inactive == "negated presence"
            val factor = Cumulative(
                intArrayOf(0, 1, 2),
                longArrayOf(2, 2, if (inactive == "duration") 0 else 2),
                longArrayOf(1, 1, if (inactive == "resource") 0 else 1),
                1,
                presents = if (optional) {
                    intArrayOf(Lit.make(0, present), Lit.make(0, present), Lit.make(0, !present))
                } else {
                    intArrayOf()
                },
                durationVars = if (inactive == "variable duration") intArrayOf(3, 3, 4) else intArrayOf(),
                resourceVars = if (inactive == "variable resource") intArrayOf(5, 5, 6) else intArrayOf(),
            )
            val problem = intProblem(
                arrayOf(
                    IntDomain(0, 4),
                    IntDomain(0, 4),
                    IntDomain(0, 4),
                    IntDomain(2, 2),
                    IntDomain(0, 2),
                    IntDomain(1, 1),
                    IntDomain(0, 1),
                ),
                factor,
                numBoolVars = 1,
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            state.assignAndRecompute(0, 0, 0, 2, 0, 1, 0, bools = booleanArrayOf(present))

            state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

            val moves = state.moveSink.list
            assertTrue(moves.isNotEmpty(), inactive)
            assertTrue(moves.all { it is IntSet && it.varId < 2 }, inactive)
            assertTrue(moves.any { state.netDelta(it) < 0L }, inactive)
        }
    }

    @Test
    fun `start repairs should retain improvements outside the maximum peak`() {
        val problem = intProblem(
            Cumulative(intArrayOf(0, 1, 2, 3), longArrayOf(2, 2, 2, 2), longArrayOf(1, 1, 1, 1), 1),
            *Array(4) { IntDomain(0, 9) },
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(0, 0, 5, 5)
        val before = state.cost

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)
        val move = state.moveSink.list.first { it is IntSet && it.varId == 2 && it.newValue == 6L }
        val predicted = state.netDelta(move)
        state.apply(move)

        assertTrue(predicted < 0L)
        assertEquals(predicted, state.cost - before)
    }
}
