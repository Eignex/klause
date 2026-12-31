package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.factor.arithmetic.WideAffineInt
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.localsearch.DivModDefinition
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.localsearch.maintainedState
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DivModInvariantTest {
    @Test
    fun `aliased moves should predict the complete relation grade`() {
        for (roles in listOf(
            intArrayOf(0, 1, 2, 3),
            intArrayOf(0, 0, 1, 2),
            intArrayOf(0, 1, 0, 2),
            intArrayOf(0, 1, 2, 2),
            intArrayOf(0, 1, 2, 0),
        )) {
            val problem = intProblem(DivMod(roles[0], roles[1], roles[2], roles[3]), *Array(4) { IntDomain(-8, 8) })
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(1))
            for (v in 0..3) state.assignment.setInt(v, (v + 1).toLong())
            state.recompute()
            val before = state.cost
            val predicted = state.netDelta(Move.IntSet(0, -7))

            state.apply(Move.IntSet(0, -7))
            val committed = state.cost
            state.recompute()

            assertEquals(state.cost - before, predicted, roles.contentToString())
            assertEquals(state.cost, committed, roles.contentToString())
        }
    }

    @Test
    fun `maintained quotient and remainder should follow dividend moves together`() {
        val source = intProblem(DivMod(0, bigIntOf(3), 1, 2), IntDomain(-8, 8), IntDomain(-3, 3), IntDomain(-2, 2))
        val sweep = assertNotNull(DefinitionalSweep.infer(source))
        val state = sweep.maintainedState(source, 7, seed = 1, factors = source.factors)

        state.apply(Move.IntSet(0, -7))

        assertEquals(-2L, state.assignment.intValue(1))
        assertEquals(-1L, state.assignment.intValue(2))
        assertEquals(0L, state.cost)
    }

    @Test
    fun `overflowing quotient should clamp without losing the exact remainder`() {
        val relation = DivMod(0, 1, 2, 3)
        val assignment = Assignment(0, 4)
        assignment.setInt(0, Long.MIN_VALUE)
        assignment.setInt(1, -1)
        val domains = arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(-1, -1),
            IntDomain(-5, 5), IntDomain(-1, 1))

        assertEquals(5L, DivModDefinition(relation, 2).eval(assignment, domains))
        assertEquals(0L, DivModDefinition(relation, 3).eval(assignment, domains))
    }

    @Test
    fun `wide digit outputs should follow source moves without open scalar coordinates`() {
        val scale = parseBigInt("1000000000000000000000000000000")
        val relation = DivMod(
            dividend = WideAffineInt(mapOf(0 to BIG_ONE), scale),
            divisor = scale,
            quotient = WideAffineInt(mapOf(1 to BIG_ONE), BIG_ZERO),
            remainder = WideAffineInt(mapOf(2 to BIG_ONE), BIG_ZERO),
            convention = DivisionConvention.EUCLIDEAN,
        )
        val source = intProblem(relation, IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2))
        val factorId = source.factors.indexOf(relation)
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        val sweep = assertNotNull(DefinitionalSweep.infer(source))
        state.invariants = sweep.network(source.numIntVars, source.numBoolVars)
        for (variable in 0 until source.numIntVars) state.assignment.setInt(variable, state.rootDomains[variable].min)
        val input = 0
        state.assignment.setInt(input, 0)
        sweep.sweep(state.assignment, state.rootDomains, source.factors)
        state.recompute()

        state.apply(Move.IntSet(input, 2))

        assertTrue(
            (0 until source.numIntVars).all {
                !source.intBounds.isOpenLower(it) && !source.intBounds.isOpenUpper(it)
            },
        )
        assertEquals(0, state.factors[factorId].violationDegree(state, factorId))
        assertEquals(bigIntOf(1), checkNotNull(relation.wideQuotient).evaluate(state.assignment::intValue))
        assertEquals(bigIntOf(2), checkNotNull(relation.wideRemainder).evaluate(state.assignment::intValue))
    }

    @Test
    fun `direct divisor repairs should use both current outputs`() {
        val source = intProblem(
            DivMod(0, 1, 2, 3),
            IntDomain(17, 17),
            IntDomain(1, 8),
            IntDomain(0, 8),
            IntDomain(0, 8),
        )
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignAndRecompute(17, 6, 3, 2)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.any { it is Move.IntSet && it.varId == 1 && it.newValue == 5L })
    }

    @Test
    fun `direct repairs should offer a correlated output update`() {
        val source = intProblem(DivMod(0, bigIntOf(3), 1, 2), IntDomain(-8, 8), IntDomain(-3, 3), IntDomain(-2, 2))
        val state = LocalSearchState(LocalSearchModel.open(source), Random(1))
        state.assignAndRecompute(-7, 0, 0)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.any { move -> state.netDelta(move) == -state.cost })
    }
}
