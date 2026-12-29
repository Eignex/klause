package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.assertClears
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.FunctionalObjective
import com.eignex.klause.localsearch.InvariantNetwork
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.localsearch.assignInts
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Move.IntSet
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CumulativeInvariantConditionalRepairTest {
    @Test
    fun `conditional choice swaps should repair both resources without moving starts`() {
        for (bound in 0..1) {
            for (reversed in listOf(false, true)) {
                for (reduced in listOf(false, true)) {
                    val source = Problem(4, 16, choiceSwapDomains(), choiceSwapFactors(bound, reversed))
                    val state = conditionalState(source, choiceSwapNetwork(source), reduced, 8..11)
                    val first = if (bound == 1) 0L else 1L
                    state.assignChoiceSwap(first)
                    val before = state.cost

                    state.factors[12].proposeRepairMoves(state, 12, state.moveSink)
                    val move = assertNotNull(state.moveSink.list.firstOrNull { state.netDelta(it) < 0L })
                    val predicted = state.netDelta(move)
                    state.apply(move)

                    assertEquals(
                        listOf(1L - first, first, 0L, 0L, 2L),
                        listOf(0, 1, 12, 13, 14).map { state.assignment.intValue(it) },
                    )
                    assertEquals(-before, predicted)
                    assertEquals(0L, state.cost)
                }
            }
        }
    }

    @Test
    fun `conditional choice swaps should preserve protected coordinates`() {
        val values = choiceSwapValues(first = 0L)
        for (protection in listOf(
            "first choice pin",
            "second choice owner",
            "first channel owner",
            "second indicator pin",
            "first duration pin",
            "second duration owner",
            "destination domain",
        )) {
            for (reduced in listOf(false, true)) {
                val domains = choiceSwapDomains()
                if (protection == "destination domain") domains[1] = IntDomain(1, 1)
                val source = Problem(4, 16, domains, choiceSwapFactors())
                val variable = when {
                    protection.contains("choice") -> if (protection.startsWith("first")) 0 else 1
                    protection.contains("channel") -> if (protection.startsWith("first")) 2 else 3
                    protection.contains("duration") -> if (protection.startsWith("first")) 8 else 9
                    else -> -1
                }
                val assumptions = when {
                    protection.contains("indicator") -> Assumptions.None.withBool(1, false)
                    protection.endsWith("pin") -> Assumptions.None.withInt(variable, values[variable])
                    else -> Assumptions.None
                }
                val state = conditionalState(source, choiceSwapNetwork(source), reduced, 8..11, assumptions)
                if (protection.endsWith("owner")) {
                    state.moveSink.setOwners(IntArray(16) { if (it == variable) 16 else -1 })
                }
                state.assignChoiceSwap(first = 0L)

                state.factors[12].proposeRepairMoves(state, 12, state.moveSink)

                assertTrue(
                    state.moveSink.list.none { move ->
                        move is Move.Compound && move.parts.any { it is IntSet && it.varId == 0 } &&
                            move.parts.any { it is IntSet && it.varId == 1 }
                    },
                    protection,
                )
            }
        }
    }

    @Test
    fun `conditional repairs should reach improving tasks beyond earlier candidates`() {
        val factors = ArrayList<Factor>()
        repeat(6) { i ->
            factors.add(Linear.reified(Lit.make(i, true), intArrayOf(1), intArrayOf(i), LinearOp.EQ, 0))
            factors.add(Linear.reified(Lit.make(i, true), intArrayOf(1), intArrayOf(6 + i), LinearOp.EQ, 1))
            factors.add(Product(6 + i, 12, 13 + i))
        }
        val cumulative = factors.size
        factors.add(
            Cumulative(
                IntArray(6) { 19 + it },
                LongArray(6) { 1 },
                LongArray(6) { 1 },
                5,
                durationVars = IntArray(6) { 13 + it },
            ),
        )
        repeat(5) { factors.add(Clause(intArrayOf(Lit.make(it, true)))) }
        val problem = intProblem(
            Array(25) {
                when (it) {
                    in 0..5 -> IntDomain(0, 4)
                    in 6..11, in 13..18 -> IntDomain(0, 1)
                    12 -> IntDomain(1, 1)
                    else -> IntDomain(0, 0)
                }
            },
            *factors.toTypedArray(),
            numBoolVars = 6,
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem, IntArray(6) { 6 + it })).network(25, 6)
        state.assignAndRecompute(*LongArray(25) { if (it in 6..18) 1L else 0L }, bools = BooleanArray(6) { true })
        val before = state.cost
        val moves = ArrayList<Move>()

        repeat(2) {
            state.moveSink.clear()
            state.factors[cumulative].proposeRepairMoves(state, cumulative, state.moveSink)
            assertTrue(state.moveSink.size <= 16)
            moves.addAll(state.moveSink.list)
        }
        val move = assertNotNull(moves.firstOrNull { state.netDelta(it) < 0L })
        state.assertClears(move, before)

        assertTrue(state.assignment.intValue(5) > 0L)
    }

    @Test
    fun `conditional duration choice repairs should grade other Boolean constraints`() {
        for (bound in 0..1) {
            for (reduced in listOf(false, true)) {
                val factors = durationChoiceFactors(bound) + Clause(intArrayOf(Lit.make(0, bound == 1)))
                val source = Problem(1, 7, durationChoiceDomains(), factors)
                val network = assertNotNull(DefinitionalSweep.infer(source, intArrayOf(1))).network(7, 1)
                val state = conditionalState(source, network, reduced, 3..3)
                state.assignDurationChoice(bound)
                val before = state.cost

                state.factors[3].proposeRepairMoves(state, 3, state.moveSink)
                val move = state.moveSink.list.first()
                val predicted = state.netDelta(move)
                state.apply(move)

                assertEquals(0L, state.assignment.intValue(3))
                assertEquals(0, state.factorDegree[3])
                assertTrue(state.factorDegree[4] > 0)
                assertEquals(state.cost - before, predicted)
            }
        }
    }

    @Test
    fun `conditional durations should repair overload through admissible choices`() {
        for (bound in 0..1) {
            for (retained in listOf(false, true)) {
                for (reduced in listOf(false, true)) {
                    val factors = durationChoiceFactors(bound)
                    val source = Problem(1, 7, durationChoiceDomains(), factors)
                    val sweep = if (retained) {
                        DefinitionalSweep.infer(source, intArrayOf(1))
                    } else {
                        DefinitionalSweep.infer(factors, 7)
                    }
                    val state = conditionalState(source, assertNotNull(sweep).network(7, 1), reduced, 3..3)
                    state.assignDurationChoice(bound)
                    val before = state.cost

                    state.factors[3].proposeRepairMoves(state, 3, state.moveSink)
                    val move = state.moveSink.list.first()
                    state.assertClears(move, before)

                    assertEquals(state.assignment.intValue(0) == 0L, state.assignment.boolValue(0))
                    assertEquals(0L, state.assignment.intValue(3))
                }
            }
        }
    }

    @Test
    fun `conditional choice repairs should retain destination overload`() {
        val factors = arrayOf<Factor>(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, 1),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(2), LinearOp.EQ, 1),
            Product(1, 3, 4),
            Product(2, 3, 5),
            Cumulative(intArrayOf(6, 8), longArrayOf(3, 3), longArrayOf(1, 1), 1, durationVars = intArrayOf(4, 7)),
            Cumulative(intArrayOf(6, 9), longArrayOf(3, 3), longArrayOf(1, 1), 1, durationVars = intArrayOf(5, 7)),
        )
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(3, 3),
                IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 0), IntDomain(3, 3),
                IntDomain(0, 0), IntDomain(0, 0),
            ),
            *factors,
            numBoolVars = 2,
        )
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(3))
        state.invariants = assertNotNull(DefinitionalSweep.infer(problem, intArrayOf(1, 2))).network(10, 2)
        state.assignAndRecompute(0, 1, 0, 3, 3, 0, 0, 3, 0, 0, bools = booleanArrayOf(true, false))
        val before = state.cost

        state.factors[6].proposeRepairMoves(state, 6, state.moveSink)
        val move = state.moveSink.list.single()
        val predicted = state.netDelta(move)
        state.apply(move)

        assertEquals(3L, state.assignment.intValue(5))
        assertTrue(state.factorDegree[7] > 0)
        assertEquals(0L, predicted)
        assertEquals(before, state.cost)
    }

    @Test
    fun `conditional duration repairs should preserve pinned and owned coordinates`() {
        for (protection in listOf(
            "choice pin",
            "choice owner",
            "channel pin",
            "channel owner",
            "indicator pin",
            "duration pin",
            "duration owner",
        )) {
            val factors = durationChoiceFactors()
            val assumptions = when (protection) {
                "choice pin" -> Assumptions.None.withInt(0, 0L)
                "channel pin" -> Assumptions.None.withInt(1, 1L)
                "indicator pin" -> Assumptions.None.withBool(0, true)
                "duration pin" -> Assumptions.None.withInt(3, 3L)
                else -> Assumptions.None
            }
            val problem = Problem(1, 7, durationChoiceDomains(), factors)
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions)
            state.invariants = assertNotNull(DefinitionalSweep.infer(factors, 7)).network(7, 1)
            val owned = when (protection) {
                "choice owner" -> 0
                "channel owner" -> 1
                "duration owner" -> 3
                else -> -1
            }
            if (owned >= 0) state.moveSink.setOwners(IntArray(7) { if (it == owned) 7 else -1 })
            state.assignDurationChoice()

            state.factors[3].proposeRepairMoves(state, 3, state.moveSink)

            assertTrue(state.moveSink.list.isEmpty(), protection)
        }
    }

    @Test
    fun `conditional durations should not be removed outside their root domains`() {
        for (zeroMissing in listOf("channel", "duration")) {
            val factors = durationChoiceFactors()
            val domains = durationChoiceDomains(
                channelMin = if (zeroMissing == "channel") 1L else 0L,
                durationMin = if (zeroMissing == "duration") 1L else 0L,
            )
            val state = LocalSearchState(LocalSearchModel.open(Problem(1, 7, domains, factors)), Random(3))
            state.invariants = assertNotNull(DefinitionalSweep.infer(factors, 7)).network(7, 1)
            state.assignDurationChoice()

            state.factors[3].proposeRepairMoves(state, 3, state.moveSink)

            assertTrue(state.moveSink.list.isEmpty(), zeroMissing)
        }
    }

    private fun choiceSwapFactors(bound: Int = 1, reversed: Boolean = false): Array<Factor> {
        val factors = ArrayList<Factor>()
        repeat(4) { i ->
            factors.add(Linear.reified(Lit.make(i, true), intArrayOf(1), intArrayOf(i % 2), LinearOp.EQ, i / 2))
            factors.add(Linear.reified(Lit.make(i, true), intArrayOf(1), intArrayOf(2 + i), LinearOp.EQ, bound))
            factors.add(if (reversed) Product(6 + i % 2, 2 + i, 8 + i) else Product(2 + i, 6 + i % 2, 8 + i))
        }
        factors.add(
            Cumulative(
                intArrayOf(12, 13, 14),
                longArrayOf(3, 1, 1),
                longArrayOf(1, 1, 1),
                1,
                durationVars = intArrayOf(8, 9, 15),
            ),
        )
        factors.add(
            Cumulative(
                intArrayOf(12, 13),
                longArrayOf(3, 1),
                longArrayOf(1, 1),
                1,
                durationVars = intArrayOf(10, 11),
            ),
        )
        return factors.toTypedArray()
    }

    private fun choiceSwapDomains(): Array<IntDomain> = Array(16) {
        when (it) {
            in 0..5 -> IntDomain(0, 1)
            6 -> IntDomain(3, 3)
            7, 15 -> IntDomain(1, 1)
            in 8..11 -> IntDomain(0, 3)
            14 -> IntDomain(2, 2)
            else -> IntDomain(0, 0)
        }
    }

    private fun choiceSwapNetwork(source: Problem): InvariantNetwork =
        assertNotNull(DefinitionalSweep.infer(source, intArrayOf(2, 3, 4, 5))).network(16, 4)

    private fun choiceSwapValues(first: Long): LongArray =
        longArrayOf(first, 1L - first, 1, 0, 0, 1, 3, 1, 3, 0, 0, 1, 0, 0, 2, 1)

    private fun LocalSearchState.assignChoiceSwap(first: Long) {
        assignInts(*choiceSwapValues(first))
        repeat(4) { assignment.setBool(it, assignment.intValue(it % 2) == (it / 2).toLong()) }
        recompute()
    }

    private fun durationChoiceFactors(bound: Int = 1): Array<Factor> = arrayOf(
        Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 0),
        Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(1), LinearOp.EQ, bound),
        Product(1, 2, 3),
        Cumulative(intArrayOf(4, 6), longArrayOf(3, 3), longArrayOf(1, 1), 1, durationVars = intArrayOf(3, 5)),
    )

    private fun durationChoiceDomains(channelMin: Long = 0L, durationMin: Long = 0L): Array<IntDomain> = arrayOf(
        IntDomain(0, 2),
        IntDomain(channelMin, 1L),
        IntDomain(3, 3),
        IntDomain(durationMin, 3L),
        IntDomain(0, 0),
        IntDomain(3, 3),
        IntDomain(0, 0),
    )

    private fun LocalSearchState.assignDurationChoice(bound: Int = 1) {
        assignAndRecompute(if (bound == 1) 0L else 1L, 1, 3, 3, 0, 3, 0, bools = booleanArrayOf(bound == 1))
    }

    private fun conditionalState(
        source: Problem,
        network: InvariantNetwork,
        reduced: Boolean,
        channelOutputs: IntRange,
        assumptions: Assumptions = Assumptions.None,
    ): LocalSearchState {
        if (!reduced) return stateOf(source, network, assumptions)
        val domains = source.finiteIntDomains()
        val factors = source.factors.map { factor ->
            if (factor is Product) {
                val rewrite = factor.structuralReduce(domains)
                assertTrue(rewrite is FactorReduction.Rewrite)
                rewrite.replacement.single()
            } else {
                factor
            }
        }
        val problem = Problem(source.numBoolVars, source.numIntVars, domains, factors.toTypedArray())
        val channels = factors.filterIsInstance<Linear>()
        val linearized = InvariantNetwork(
            List(network.size) { index ->
                val node = network.node(index)
                val linear = channels.firstOrNull {
                    !node.outIsBool && node.out in channelOutputs && node.out in it.vars
                }
                if (linear == null) {
                    node
                } else {
                    val row = assertNotNull(linear.integerConstants)
                    val output = linear.vars.indexOf(node.out)
                    val input = 1 - output
                    DefinitionalSweep.SweepNode.IntDef(
                        FunctionalObjective.Lin(
                            node.out,
                            row.coeff(output),
                            longArrayOf(row.coeff(input)),
                            arrayOf(FunctionalObjective.Operand.v(linear.vars[input])),
                            row.bound,
                        ),
                        intArrayOf(linear.vars[input]),
                    )
                }
            },
            source.numIntVars,
            source.numBoolVars,
        )
        return stateOf(problem, linearized, assumptions)
    }

    private fun stateOf(problem: Problem, network: InvariantNetwork, assumptions: Assumptions): LocalSearchState =
        LocalSearchState(LocalSearchModel.open(problem), Random(3), assumptions).also { it.invariants = network }
}
