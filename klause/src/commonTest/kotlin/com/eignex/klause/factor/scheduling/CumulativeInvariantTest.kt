package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.FactorPropagationOracle
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Move.IntSet
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CumulativeInvariantTest {
    @Test
    fun `finite cumulative should grade the same repair across short and wide horizons`() {
        for (far in listOf(3L, 1L shl 21)) {
            val factor = Cumulative(intArrayOf(0, 1, 2), longArrayOf(1, 1, 1), longArrayOf(1, 1, 1), 1)
            val problem = intProblem(factor, IntDomain(0, 2), IntDomain(0, 2), IntDomain(far, far)).bake()
            val state = LocalSearchState(LocalSearchModel.of(problem), Random(3))
            state.assignAndRecompute(0, 0, far)
            val move = IntSet(0, 1)

            val predicted = state.netDelta(move)
            state.apply(move)

            assertEquals(-1L, predicted)
            assertEquals(0L, state.cost)
        }
    }

    @Test
    fun `wide cumulative should restore overlap after a shared presence probe`() {
        val far = 1L shl 21
        val problem = intProblem(
            arrayOf(IntDomain(0, far), IntDomain(0, far)),
            Cumulative(
                intArrayOf(0, 0, 1), longArrayOf(2, 2, 1), longArrayOf(1, 1, 1), 1,
                presents = intArrayOf(Lit.make(0, true), Lit.make(0, true), Lit.make(0, false)),
            ),
            numBoolVars = 1,
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(far, 0, bools = booleanArrayOf(true))
        val move = Move.BoolFlip(0)

        val predicted = state.netDelta(move)

        assertEquals(-2L, predicted)
        assertEquals(2L, state.cost)
        state.apply(move)
        assertEquals(0L, state.cost)
    }

    @Test
    fun `unary tasks should be seeded left packed in release order`() {
        val factor = Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 3))
        val problem = intProblem(factor, IntDomain(1, 9), IntDomain(0, 9))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))

        assertTrue(state.factors[0].seedFeasible(state, 0))

        assertEquals(listOf(3L, 0L), listOf(state.assignment.intValue(0), state.assignment.intValue(1)))
    }

    @Test
    fun `optional unary tasks should decline seeding`() {
        val presents = intArrayOf(Lit.make(0, true), Lit.make(0, false))
        val factor = Cumulative.unary(intArrayOf(0, 1), longArrayOf(2, 3), presents)
        val problem = Problem(1, 2, arrayOf(IntDomain(0, 9), IntDomain(0, 9)), arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))

        assertFalse(state.factors[0].seedFeasible(state, 0))
    }

    @Test
    fun `cumulative should grade overlap beyond the last representable start`() {
        val last = Long.MAX_VALUE
        val problem = intProblem(
            Cumulative(intArrayOf(0, 1), longArrayOf(2, 2), longArrayOf(1, 1), 1),
            IntDomain(last - 1, last), IntDomain(last, last),
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(last, last)
        val move = IntSet(0, last - 1)

        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(-1L, predicted)
        assertEquals(1L, state.cost)
    }

    @Test
    fun `wide cumulative scoring should stop inside a candidate and preserve its committed grade`() {
        val far = 1L shl 21
        val problem = intProblem(
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), 1),
            *Array(2) { IntDomain(0, far) },
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(0, 0)
        val move = IntSet(0, far)
        var polls = 0
        var scored = false

        val chosen = state.scoringPick(ExecutionControl { ++polls > 1 }) {
            state.factors[0].deltaIfIntSet(state, 0, move.varId, move.newValue)
            scored = true
            move
        }

        assertNull(chosen)
        assertFalse(scored)
        assertEquals(1L, state.cost)
        assertEquals(-1L, state.netDelta(move))
    }

    @Test
    fun `shared starts should preserve simultaneous overload after a shift`() {
        for (remapped in listOf(false, true)) {
            for (unary in listOf(false, true)) {
                val starts = if (remapped) intArrayOf(0, 1) else intArrayOf(0, 0)
                val source = if (unary) {
                    Cumulative.unary(starts, longArrayOf(1, 1))
                } else {
                    Cumulative(starts, longArrayOf(1, 1), longArrayOf(2, 2), 3)
                }
                val factor = if (remapped) source.remap(VarRemap(intArrayOf(), intArrayOf(0, 0))) else source
                val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), arrayOf<Factor>(factor))
                val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
                state.assignment.setInt(0, 0)
                state.recompute()
                state.weights.factorWeights[0] = 3.5
                assertEquals(1L, state.cost)

                for (target in listOf(1L, 3L, 0L)) {
                    val move = IntSet(0, target)
                    assertEquals(0.0, state.weightedNetDelta(move))
                    state.apply(move)
                    assertEquals(1, state.intPayload[0])
                }
            }
        }
    }

    @Test
    fun `aliased integer and presence moves should agree with independent overloads`() {
        val positive = Lit.make(0, true)
        val negative = Lit.make(0, false)
        val factors = listOf(
            Cumulative(intArrayOf(0, 0), longArrayOf(1, 2), longArrayOf(2, 1), 2),
            Cumulative(intArrayOf(0, 1), longArrayOf(2, 2), longArrayOf(2, 2), 2, durationVars = intArrayOf(1, 1)),
            Cumulative(intArrayOf(0, 1), longArrayOf(2, 1), longArrayOf(2, 2), 1, resourceVars = intArrayOf(1, 1)),
            Cumulative(intArrayOf(0, 1), longArrayOf(2, 2), longArrayOf(2, 1), 2, durationVars = intArrayOf(0, 1)),
            Cumulative(intArrayOf(0, 1), longArrayOf(2, 1), longArrayOf(2, 2), 1, resourceVars = intArrayOf(0, 1)),
            Cumulative(
                intArrayOf(0, 0),
                longArrayOf(2, 2),
                longArrayOf(2, 2),
                2,
                durationVars = intArrayOf(1, 1),
                resourceVars = intArrayOf(1, 1),
                capacityVar = 1,
            ),
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 2), longArrayOf(2, 1), 2, capacityVar = 0),
            Cumulative(
                intArrayOf(0, 0),
                longArrayOf(2, 1),
                longArrayOf(2, 2),
                2,
                presents = intArrayOf(positive, positive),
            ),
            Cumulative(
                intArrayOf(0, 0),
                longArrayOf(2, 1),
                longArrayOf(2, 2),
                2,
                presents = intArrayOf(positive, negative),
                durationVars = intArrayOf(1, 1),
            ),
        )
        for ((index, factor) in factors.withIndex()) {
            val problem = Problem(1, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(factor))
            FactorPropagationOracle.assertMoveScoring(problem, "aliases/$index") { sample ->
                var overage = 0L
                val cap = if (factor.capacityVar < 0) factor.capacity else sample.ints[factor.capacityVar]
                for (time in 0L..3L) {
                    var usage = 0L
                    for (task in factor.starts.indices) {
                        val present = factor.presents.isEmpty() ||
                            sample.bools[Lit.variable(factor.presents[task])] == Lit.isPositive(factor.presents[task])
                        val start = sample.ints[factor.starts[task]]
                        val duration = if (factor.durationVars.isEmpty()) {
                            factor.durations[task]
                        } else {
                            sample.ints[factor.durationVars[task]]
                        }
                        val resource = if (factor.resourceVars.isEmpty()) {
                            factor.resources[task]
                        } else {
                            sample.ints[factor.resourceVars[task]]
                        }
                        if (present && time >= start && time < start + duration) usage += resource
                    }
                    overage += maxOf(0L, usage - cap)
                }
                overage.toInt()
            }
        }
    }

    @Test
    fun `mixed moves should preserve aliased overloads through probes and recomputation`() {
        val factor = Cumulative(
            intArrayOf(0, 0, 1),
            longArrayOf(2, 2, 2),
            longArrayOf(2, 2, 2),
            3,
            presents = intArrayOf(Lit.make(0, true), Lit.make(0, true), Lit.make(0, false)),
            durationVars = intArrayOf(2, 2, 2),
            resourceVars = intArrayOf(3, 3, 3),
            capacityVar = 4,
        )
        val problem = Problem(1, 5, Array(5) { IntDomain(0, 3) }, arrayOf<Factor>(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.assignAndRecompute(0, 1, 1, 2, 3, bools = booleanArrayOf(true))
        state.weights.factorWeights[0] = 3.5
        val moves = listOf(
            Move.Compound(listOf(IntSet(0, 1), IntSet(2, 2), IntSet(3, 3))),
            Move.Compound(listOf(Move.BoolFlip(0), IntSet(0, 2), IntSet(1, 0), IntSet(4, 1))),
            Move.Compound(listOf(IntSet(2, 0), Move.BoolFlip(0), IntSet(2, 3), IntSet(0, 0))),
            Move.Compound(listOf(IntSet(3, 0), IntSet(4, 0), Move.BoolFlip(0))),
        )
        for (move in moves) {
            val before = state.cost
            val predicted = state.netDelta(move)
            assertEquals(3.5 * predicted, state.weightedNetDelta(move))

            state.apply(move)

            var expected = 0L
            for (time in 0L..5L) {
                var usage = 0L
                for (task in factor.starts.indices) {
                    val present = state.assignment.boolValue(0) == Lit.isPositive(factor.presents[task])
                    val start = state.assignment.intValue(factor.starts[task])
                    val duration = state.assignment.intValue(2)
                    if (present && time >= start && time < start + duration) usage += state.assignment.intValue(3)
                }
                expected += maxOf(0L, usage - state.assignment.intValue(4))
            }
            assertEquals(expected - before, predicted)
            assertEquals(expected, state.cost)
            assertEquals(expected.toInt(), state.intPayload[0])
        }
    }

    @Test
    fun `primitive deltas should match committed grades across payload saturation`() {
        val demand = Int.MAX_VALUE.toLong()
        for (coordinate in listOf("start", "duration", "resource", "capacity", "presence")) {
            val start = coordinate == "start"
            val presence = coordinate == "presence"
            val domains = arrayOf(
                IntDomain(0, 1),
                IntDomain(0, 0),
                IntDomain(1, 2),
                IntDomain(demand, demand + 20),
                IntDomain(1, 21),
                IntDomain(1, 1),
            )
            val resources = when (coordinate) {
                "start" -> longArrayOf(demand + 63, 32)
                "capacity", "presence" -> longArrayOf(demand + 20)
                else -> longArrayOf(demand)
            }
            val problem = intProblem(
                domains,
                Cumulative(
                    if (start) intArrayOf(0, 1) else intArrayOf(0),
                    if (start) longArrayOf(1, 1) else longArrayOf(1),
                    resources,
                    if (start) 64 else 1,
                    presents = if (presence) intArrayOf(Lit.make(0, true)) else intArrayOf(),
                    durationVars = if (coordinate == "duration") intArrayOf(2) else intArrayOf(),
                    resourceVars = if (coordinate == "resource") intArrayOf(3) else intArrayOf(),
                    capacityVar = if (coordinate == "capacity") 4 else -1,
                ),
                numBoolVars = if (presence) 1 else 0,
            )
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
            if (presence) state.assignment.setBool(0, false)
            state.assignAndRecompute(if (start) 1 else 0, 0, 1, demand, 1, 1)
            state.weights.factorWeights[0] = 3.5
            val before = state.cost
            val move = when (coordinate) {
                "start" -> IntSet(0, 0)
                "duration" -> IntSet(2, 2)
                "resource" -> IntSet(3, demand + 20)
                "capacity" -> IntSet(4, 21)
                else -> Move.BoolFlip(0)
            }
            val expectedDelta = if (presence) 47L else 0L

            val predicted = state.netDelta(move)
            val weighted = state.weightedNetDelta(move)

            assertEquals(expectedDelta, predicted, coordinate)
            assertEquals(3.5 * expectedDelta, weighted, coordinate)
            state.apply(move)
            assertEquals(before + predicted, state.cost, coordinate)
        }
    }

    @Test
    fun `capacity aware seeding should pack concurrent tasks within tight horizons`() {
        val factor = Cumulative(
            intArrayOf(0, 1, 2, 3),
            longArrayOf(4, 4, 4, 4),
            longArrayOf(2, 2, 2, 2),
            capacity = 4,
        )
        // Serial seeding needs horizon 16; capacity 4 fits two tasks in parallel in horizon 8 (starts in [0, 4]).
        val problem = intProblem(factor, *Array(4) { IntDomain(0, 4) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        state.recompute()
        assertEquals(0L, state.cost)
    }

    @Test
    fun `direct refined cumulative delta should match probe evaluation above soft cap`() {
        val factor = Cumulative(
            intArrayOf(0, 1, 2, 3),
            longArrayOf(50, 50, 50, 50),
            longArrayOf(3, 3, 3, 3),
            capacity = 2,
        )
        val problem = intProblem(factor, *Array(4) { IntDomain(0, 100) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.violationSoftCap = 16
        state.assignAndRecompute(0, 0, 0, 0)
        state.weights.factorWeights[0] = 2.5

        for (target in listOf(5L, 25L, 60L)) {
            val move = IntSet(0, target)
            val probeEval = state.evaluateMove(move, refineCumulative = true, weightedResidual = true)
            val expected = probeEval.weightedNetDelta + probeEval.cumulativeDelta
            val direct = state.repairNetDelta(move, weighted = true)
            assertEquals(expected, direct, 1e-9)
        }
    }
}
