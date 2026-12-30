package com.eignex.klause.localsearch

import com.eignex.klause.factor.Reified
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.global.ValuePrecedeChain
import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.factor.table.Regular
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Move
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DomainCandidatesTest {
    private val wide = IntDomain(0L, 1_000_000_000L)

    @Test
    fun `firstCandidate should charge each sparse value before testing it and stop at the first match`() {
        val domain = RunsDomain(-5L, Long.MAX_VALUE, longArrayOf(-5, -4, 10, 11, Long.MAX_VALUE, Long.MAX_VALUE))
        val visits = mutableListOf<Long>()
        var steps = 0

        val pick = domain.firstCandidate(Random(0), onStep = { steps++ }) { value ->
            visits.add(value)
            assertEquals(visits.size, steps)
            value >= 0
        }

        assertEquals(10L, pick)
        assertEquals(listOf(-5L, -4L, 10L), visits)
    }

    @Test
    fun `wide integer domain should sample bounded candidates instead of walking every value`() {
        val visited = ArrayList<Long>()

        wide.forEachCandidate(Random(0), wideDomainDraws = 16) { visited += it }

        assertEquals(18, visited.size)
        assertEquals(0L, visited[0])
        assertEquals(1_000_000_000L, visited[1])
    }

    @Test
    fun `firstCandidate should stop on the first accepted value`() {
        var steps = 0

        val pick = IntDomain(0L, 1_000L).firstCandidate(
            Random(0),
            onStep = { steps++ },
        ) { candidate -> candidate != 0L }

        assertEquals(1L, pick)
        assertEquals(2, steps)
    }

    @Test
    fun `candidate walk should stop when scoring cancellation fires mid walk`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0L, 4_095L)), emptyArray())
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        var polls = 0
        var visited = 0
        val cancellation = ExecutionControl { ++polls >= 2 }

        val move = state.scoringPick(cancellation) {
            state.rootDomains[0].forEachCandidate(state) { visited++ }
            Move.IntSet(0, 1L)
        }

        assertNull(move)
        assertTrue(visited < 1_000, "expected early cancellation during walk, visited $visited")
    }

    @Test
    fun `wide domain nvalue decrease repair should target an occupied value`() {
        val domains = arrayOf(IntDomain(4L, 4L)) + Array(12) { wide }
        val problem = Problem(0, 13, domains, arrayOf(NValue(0, IntArray(12) { it + 1 })))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setInt(0, 4L)
        for (i in 1..12) state.assignment.setInt(i, i * 100_000L)
        state.recompute()

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        val occupied = (1..12).map { it * 100_000L }.toSet()
        assertTrue(state.moveSink.list.any { it is Move.IntSet && it.varId in 1..12 && it.newValue in occupied })
    }

    @Test
    fun `wide domain regular repair should find an alphabet transition`() {
        val factor = Regular(
            seq = intArrayOf(0, 1),
            numStates = 2,
            alphabetSize = 2,
            transitions = longArrayOf(1, 2, 1, 2),
            q0 = 1,
            accepting = intArrayOf(2),
        )
        val problem = Problem(0, 2, arrayOf(wide, wide), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(500_000_000L, 500_000_000L)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.any { it is Move.IntSet && it.varId == 0 && it.newValue in 1L..2L })
    }

    @Test
    fun `wide domain conflict table repair should escape a large forbidden interval`() {
        val factor = ConflictTable(
            xs = intArrayOf(0),
            tuples = longArrayOf(0L),
            hi = longArrayOf(999_999_999L),
        )
        val problem = Problem(0, 1, arrayOf(wide), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(500_000_000L)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.any { it == Move.IntSet(0, 1_000_000_000L) })
    }

    @Test
    fun `wide domain negated reified repair should propose an alternative value`() {
        val body = Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 0)
        val problem = Problem(1, 1, arrayOf(wide), arrayOf(Reified(0, body)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, bools = booleanArrayOf(false))

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.any { it is Move.IntSet && it.varId == 0 && it.newValue != 0L })
    }

    @Test
    fun `wide domain global cardinality repair should stay bounded`() {
        val factor = GlobalCardinality(
            intArrayOf(0, 1),
            longArrayOf(0L),
            countLow = intArrayOf(0),
            countHigh = intArrayOf(1),
        )
        val problem = Problem(0, 2, arrayOf(wide, wide), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, 0L)

        state.factors[0].proposeRepairMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.any { it is Move.IntSet && it.newValue != 0L })
    }

    @Test
    fun `wide domain value precede structured moves should stay bounded`() {
        val precede = ValuePrecedeChain(longArrayOf(1L, 2L), intArrayOf(0, 1))
        val problem = Problem(0, 2, arrayOf(wide, wide), arrayOf(precede))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, 0L)

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.isNotEmpty())
    }

    @Test
    fun `wide domain lex less structured moves should stay bounded`() {
        val problem = Problem(0, 4, Array(4) { wide }, arrayOf(LexLess(intArrayOf(0, 1), intArrayOf(2, 3), true)))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(0L, 5L, 1L, 5L)

        state.factors[0].proposeStructuredMoves(state, 0, state.moveSink)

        assertTrue(state.moveSink.list.isNotEmpty())
    }

    @Test
    fun `local search on wide domain nvalue should respect logical cancellation`() {
        val domains = arrayOf(IntDomain(4L, 4L)) + Array(12) { wide }
        val factors = arrayOf<Factor>(
            NValue(0, IntArray(12) { it + 1 }),
            Linear(longArrayOf(1L, 1L), intArrayOf(1, 2), LinearOp.EQ, 2_000_000_001L),
            Product(a = 3, b = 4, result = 5),
            Linear(longArrayOf(1L), intArrayOf(5), LinearOp.GE, 100_000_000L),
        )
        val problem = Problem(0, 13, domains, factors)
        var polls = 0
        val params = LocalSearchParams(
            randomSeed = 1L,
            cancellation = ExecutionControl { ++polls >= 32 },
        )

        val result = LocalSearchEngine(LocalSearchModel.open(problem)).solve(params, warm = null)

        assertIs<SolveResult.Unknown>(result)
    }
}
