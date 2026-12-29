package com.eignex.klause.localsearch
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.*
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class LocalSearchStateBreakCacheTest {

    private fun naiveBreakScore(state: LocalSearchState, boolVar: Int): Int {
        var count = 0
        for (factorId in state.problem.boolOccurrences[boolVar]) {
            val f = state.factors[factorId]
            if (f.deltaIfBoolFlipped(state, factorId, boolVar) > 0) count++
        }
        return count
    }

    private fun assertCacheConsistent(state: LocalSearchState, label: String) {
        for (v in 0 until state.problem.numBoolVars) {
            val cached = state.breakScore(Move.BoolFlip(v))
            val naive = naiveBreakScore(state, v)
            assertEquals(naive, cached, "boolVar=$v $label")
            val naiveMake = state.problem.boolOccurrences[v].count { factorId ->
                state.factors[factorId].deltaIfBoolFlipped(state, factorId, v) < 0
            }
            assertEquals(naiveMake, state.makeScore(Move.BoolFlip(v)), "make boolVar=$v $label")
        }
    }

    @Test
    fun `cached scores should match scans when first queried before or after mixed moves`() {
        val numBool = 4
        val numInt = 2
        val intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5))
        val factors = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(2, true))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(3, true))),
            Cardinality(
                literals = intArrayOf(Lit.make(0, true), Lit.make(2, true), Lit.make(3, true)),
                min = 1,
                max = 2,
            ),
            Linear.reified(
                activatorLit = Lit.make(1, true),
                coeffs = intArrayOf(1, 2),
                vars = intArrayOf(0, 1),
                op = LinearOp.LE,
                bound = 4,
            ),
        )
        val problem = Problem(numBool, numInt, intDomains, factors)
        val moves = listOf(
            Move.BoolFlip(1),
            Move.IntSet(0, 5),
            Move.BoolFlip(0),
            Move.IntSet(1, 0),
            Move.BoolFlip(3),
            Move.IntSet(0, 1),
            Move.BoolFlip(2),
        )
        for (queryBeforeMoves in listOf(false, true)) {
            val state = LocalSearchState(problem.bake(), Random(42))
            state.restart()
            if (queryBeforeMoves) assertCacheConsistent(state, "after restart")

            for (move in moves) {
                state.apply(move)
                if (queryBeforeMoves) assertCacheConsistent(state, "after $move")
            }
            assertCacheConsistent(state, "after mixed moves")
        }
    }

    @Test
    fun `a flip within a violated inequality should preserve the other flip scores`() {
        val factor = PseudoBoolean(longArrayOf(3, 20, -2), IntArray(3) { Lit.make(it, true) }, PbOp.GE, 8L)
        val problem = Problem(3, 0, emptyArray(), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.violationSoftCap = 8
        for (v in 0..2) state.assignment.setBool(v, false)
        state.recompute()
        assertCacheConsistent(state, "before")

        state.apply(Move.BoolFlip(0))

        assertCacheConsistent(state, "after")
    }

    @Test
    fun `a light flip should update the only heavy break across the slack boundary`() {
        for ((op, sign) in listOf(PbOp.LE to 1L, PbOp.GE to -1L)) {
            val weights = longArrayOf(3 * sign, 10 * sign, -2 * sign)
            val factor = PseudoBoolean(weights, IntArray(3) { Lit.make(it, true) }, op, 10 * sign)
            val problem = Problem(3, 0, emptyArray(), arrayOf(factor))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            for (v in 0..2) state.assignment.setBool(v, false)
            state.recompute()
            assertCacheConsistent(state, "$op before")

            state.apply(Move.BoolFlip(0))

            assertCacheConsistent(state, "$op after")
        }
    }

    @Test
    fun `restart should clear the stale cache`() {
        val factors = arrayOf<Factor>(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        )
        val problem = Problem(2, 0, emptyArray(), factors)
        val state = LocalSearchState(problem.bake(), Random(0))
        state.restart()

        state.apply(Move.BoolFlip(0))
        assertCacheConsistent(state, "after first flip")
        state.restart()
        assertCacheConsistent(state, "after restart")
    }
}
