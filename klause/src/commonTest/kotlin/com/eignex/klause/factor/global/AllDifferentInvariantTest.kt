package com.eignex.klause.factor.global

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Move.BoolFlip
import com.eignex.klause.solution.Move.Compound
import com.eignex.klause.solution.Move.IntSet
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AllDifferentInvariantTest {

    @Test
    fun `sparse matching should seed domains spanning the signed word range`() {
        val problem = Problem(0, 3, arrayOf(
            IntDomain(Long.MIN_VALUE, Long.MAX_VALUE),
            IntDomain(Long.MIN_VALUE, Long.MIN_VALUE),
            IntDomain(Long.MIN_VALUE + 1, Long.MAX_VALUE),
        ), arrayOf(AllDifferent(intArrayOf(0, 1, 2))))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))

        assertTrue(state.factors[0].seedFeasible(state, 0))
        state.recompute()

        assertEquals(Long.MIN_VALUE, state.assignment.intValue(1))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `wide excepted moves should grade repeated nonzero values and ignore repeated zeroes`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3000000000) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2), exceptSet = longArrayOf(0))))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(3000000000, 3000000000, 0)

        assertEquals(-1L, state.netDelta(IntSet(1, 0)))
        state.apply(IntSet(1, 0))

        assertEquals(0L, state.cost)
        assertEquals(1L, state.netDelta(IntSet(1, 3000000000)))
    }

    @Test
    fun `wide domain repairs should propose unused values without walking the interval`() {
        val problem = intProblem(AllDifferent(intArrayOf(0, 1, 2)), *Array(3) { IntDomain(0, 1000000000) })
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(5, 5, 0)
        val sink = MoveSink()

        state.factors[0].proposeRepairMoves(state, 0, sink)

        assertTrue(sink.list.isNotEmpty())
        for (move in sink.list) assertEquals(-1L, state.netDelta(move))
    }

    @Test
    fun `matching seed should succeed where first-fit greedy fails on tight domains`() {
        val problem = intProblem(
            AllDifferent(intArrayOf(0, 1, 2)),
            IntDomain(0, 2), IntDomain(0, 0), IntDomain(1, 2),
        )
        val state = LocalSearchState(problem.bake(), Random(0))
        assertTrue(state.factors[0].seedFeasible(state, 0))
        state.recompute()
        assertEquals(0L, state.cost)
    }

    @Test
    fun `repair should propose multiple unused targets when the domain has spare values`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2))
        val problem = intProblem(factor, IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignment.setInt(0, 5)
        state.assignment.setInt(1, 5)
        state.assignment.setInt(2, 0)
        for (i in 0 until problem.numFactors) state.factors[i].initialize(state, i)
        val sink = MoveSink()
        state.factors[0].proposeRepairMoves(state, factorId = 0, sink = sink)
        val intSets = sink.list.filterIsInstance<IntSet>()
        assertTrue(intSets.size in 2..4, "$intSets")
        val occupantSet = intSets.map { it.varId }.toSet()
        assertTrue(occupantSet.size == 1 && (occupantSet.contains(0) || occupantSet.contains(1)), "$occupantSet")
        val targetSet = intSets.map { it.newValue }.toSet()
        assertEquals(intSets.size, targetSet.size, "$intSets")
        for (t in targetSet) {
            assertTrue(t != 5L && t != 0L, "target $t")
        }
    }

    @Test
    fun `repair should emit value-swap candidates when the domain is saturated`() {
        val factor = AllDifferent(intArrayOf(0, 1, 2, 3))
        val problem = intProblem(factor, IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2))
        val state = LocalSearchState(problem.bake(), Random(0))
        state.assignAndRecompute(0, 1, 2, 0)
        val sink = MoveSink()
        state.factors[0].proposeRepairMoves(state, factorId = 0, sink = sink)
        val compounds = sink.list.filterIsInstance<Compound>()
        assertTrue(compounds.isNotEmpty(), "${sink.list}")
        for (c in compounds) {
            assertEquals(2, c.parts.size)
            val a = c.parts[0] as IntSet
            val b = c.parts[1] as IntSet
            assertTrue(a.varId != b.varId)
            assertEquals(state.assignment.intValue(b.varId), a.newValue)
            assertEquals(state.assignment.intValue(a.varId), b.newValue)
        }
    }

    @Test
    fun `walking through distinct values should preserve violation grading across departures and collisions`() {
        val problem = intProblem(AllDifferent(intArrayOf(0, 1)), IntDomain(0, 1000), IntDomain(0, 0))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(1L, 0L)

        for (value in 2L..200L) state.apply(IntSet(0, value))

        assertEquals(0L, state.cost)
        assertEquals(1L, state.netDelta(IntSet(0, 0L)))

        state.apply(IntSet(0, 0L))
        assertEquals(1L, state.cost)
        val sink = MoveSink()
        state.factors[0].proposeRepairMoves(state, 0, sink)
        assertTrue(sink.list.isNotEmpty())
        assertTrue(sink.list.all { state.netDelta(it) == -1L })
        assertEquals(-1L, state.netDelta(IntSet(0, 50L)))

        state.apply(IntSet(0, 50L))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `optional presence flips and probes should preserve violation grading across distinct values`() {
        val factor = AllDifferent(
            vars = intArrayOf(0, 1),
            presents = intArrayOf(Lit.make(0, true), Lit.make(1, true)),
        )
        val problem = Problem(2, 2, arrayOf(IntDomain(0, 100), IntDomain(0, 0)), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setBool(0, false)
        state.assignment.setBool(1, true)
        state.assignAndRecompute(1L, 0L)

        for (value in 1L..50L) {
            state.apply(IntSet(0, value))
            assertEquals(0L, state.netDelta(BoolFlip(0)))
            state.apply(BoolFlip(0))
            assertEquals(0L, state.cost)
            state.apply(BoolFlip(0))
        }

        state.apply(IntSet(0, 0L))
        assertEquals(1L, state.netDelta(BoolFlip(0)))
        state.apply(BoolFlip(0))
        assertEquals(1L, state.cost)
        state.apply(BoolFlip(0))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `non finite real distinct should remain violated when soft cap is zero`() {
        val factor = AllDifferent(
            listOf(
                AllDifferent.Operand(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE)),
                AllDifferent.Operand(intArrayOf(Term.ofRealVar(1)), listOf(BigFraction.ONE)),
            ),
        )
        val source = realProblem(
            factor,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 1.0),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(0))
        state.violationSoftCap = 0
        state.assignment.setReal(0, Double.POSITIVE_INFINITY)
        state.assignment.setReal(1, 0.0)

        state.recompute()

        assertTrue(state.factors[0].isViolated(state, 0))
        assertTrue(state.cost > 0L)
    }
}
