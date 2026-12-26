package com.eignex.klause.presolve

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

class AmoCliqueMergeTest {
    private fun atMostOne(vararg lits: Int) = Cardinality(lits, min = 0, max = 1)

    private fun satisfies(f: Factor, a: BooleanArray): Boolean = when (f) {
        is Clause -> f.literals.any { Lit.evaluate(it, a[Lit.variable(it)]) }

        is Cardinality -> {
            val t = f.literals.count { Lit.evaluate(it, a[Lit.variable(it)]) }
            t in f.min..f.max
        }

        else -> true
    }

    private fun feasibleCount(factors: Array<Factor>, numBool: Int): Int {
        var count = 0
        for (mask in 0 until (1 shl numBool)) {
            val a = boolPoint(mask, numBool)
            if (factors.all { satisfies(it, a) }) count++
        }
        return count
    }

    private fun checkMerge(numBool: Int, factors: List<Factor>): Problem {
        val problem = Problem(numBool, 0, emptyArray(), factors).bake()
        val reduced = Presolver.run(
            problem,
            PresolveConfig.parse("off,+amo-clique").withEffort(maxRounds = 1),
        ).problem
        assertEquals(
            feasibleCount(problem.factors, numBool),
            feasibleCount(reduced.factors, numBool),
            "clique merge changed the feasible set",
        )
        return reduced
    }

    private fun clauses(p: Problem) = p.factors.filterIsInstance<Clause>().size
    private fun cardinalities(p: Problem) = p.factors.filterIsInstance<Cardinality>().size

    @Test
    fun `clauses should be kept when cancellation follows clique analysis`() {
        val problem = boolProblem(3, clause(pos(0), pos(1)), clause(pos(0), pos(2)), clause(pos(1), pos(2)))
        val matrix = checkNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        var polls = 0

        val result = AmoCliqueMerge.mergeOnMatrix(
            matrix,
            matrix.newCursor(),
            source = false,
            control = ExecutionControl { ++polls > 3 },
        )

        assertTrue(result.interrupted)
        assertTrue(!result.changed)
        assertEquals(3, matrix.liveSlotCount)
    }

    @Test
    fun `an unfunded literal index should leave its AMO invocation interrupted`() {
        val problem = boolProblem(
            3,
            clause(pos(0), pos(1)), clause(pos(0), pos(2)), clause(pos(1), pos(2)),
            clause(neg(0), neg(1), neg(2)),
        )
        val budget = PresolveBudget(2_200L)
        val config = PresolveConfig.parse("off,+amo-clique")

        PresolvePipeline.prepareSource(problem, config, presolveBudget = budget)

        assertEquals(PresolveInvocationOutcome.INTERRUPTED, budget.invocations.single().outcome)
        assertTrue(budget.remaining() > 0L)
    }

    @Test
    fun `an interrupted source collection should keep the original clauses`() {
        val problem = boolProblem(3, clause(pos(0), pos(1)), clause(pos(0), pos(2)), clause(pos(1), pos(2)))
        val budget = PresolveBudget(300L)
        val config = PresolveConfig.parse("off,+amo-clique")

        val prepared = PresolvePipeline.prepareSource(problem, config, presolveBudget = budget)

        assertSame(problem, prepared.problem)
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, budget.invocations.single().outcome)
    }

    @Test
    fun `a compact repeated cardinality should still fund clique merging`() {
        val repeated = Cardinality.atMostOne(IntArray(257) { if (it == 0) pos(1) else pos(0) })
        val problem = boolProblem(3, repeated, clause(neg(0), neg(2)), clause(neg(1), neg(2)))
        val budget = PresolveBudget(3_000L)
        val config = PresolveConfig.parse("off,+amo-clique")

        val prepared = PresolvePipeline.prepareSource(problem, config, presolveBudget = budget)

        assertEquals(0, clauses(prepared.problem))
    }

    @Test
    fun `a triangle of binary clauses should merge into one at-most-one`() {
        val reduced = checkMerge(3, listOf(clause(pos(0), pos(1)), clause(pos(0), pos(2)), clause(pos(1), pos(2))))
        assertEquals(0, clauses(reduced))
        assertEquals(1, cardinalities(reduced))
    }

    @Test
    fun `clique merging should preserve exclusions from repeated literals`() {
        checkMerge(
            3,
            listOf(
                atMostOne(pos(0), pos(0), pos(1)),
                clause(neg(0), neg(2)),
                clause(neg(1), neg(2)),
            ),
        )
    }

    @Test
    fun `an at-most-one clique plus a matching clause should fold into an exactly-one`() {
        val reduced = checkMerge(
            3,
            listOf(
                clause(pos(0), pos(1)),
                clause(pos(0), pos(2)),
                clause(pos(1), pos(2)),
                clause(neg(0), neg(1), neg(2)),
            ),
        )
        assertEquals(0, clauses(reduced))
        val cards = reduced.factors.filterIsInstance<Cardinality>()
        assertEquals(1, cards.size)
        assertEquals(1, cards[0].min)
        assertEquals(1, cards[0].max)
    }

    @Test
    fun `clique merging should preserve the feasible set on a mixed formula`() {
        checkMerge(
            4,
            listOf(
                clause(pos(0), pos(1)),
                clause(pos(0), pos(2)),
                clause(pos(1), pos(2)),
                clause(neg(2), pos(3)),
                atMostOne(pos(0), pos(3)),
            ),
        )
    }

    @Test
    fun `finite clique merging should honor budget funding and remain retryable when merge is unfunded`() {
        val n = 12
        val clauses = ArrayList<Clause>()
        for (i in 0 until n) {
            for (j in i + 1 until n) {
                clauses.add(clause(neg(i), neg(j)))
            }
        }
        val baked = Problem(n, 0, emptyArray(), clauses).bake()
        val matrix = checkNotNull(PresolveMatrixCodec.loadFinite(baked, foldSingleVar = false))
        val cursor = matrix.newCursor()
        // Enough to collect all 66 binary clauses, but too tight for conflict-graph construction and merging.
        val budget = PresolveBudget(12_000L)

        val stopped = AmoCliqueMerge.mergeOnMatrix(
            matrix, cursor, source = false, control = budget.orSpent(ExecutionControl.Never),
        )

        assertTrue(stopped.interrupted)
        assertTrue(!stopped.changed)
        assertTrue(budget.spent() <= budget.allowance)
        assertEquals(clauses.size, matrix.liveSlotCount)

        // Because the cursor was not synchronized on funding refusal, a funded retry merges the clique.
        val resumed = AmoCliqueMerge.mergeOnMatrix(matrix, cursor, source = false)
        assertTrue(resumed.changed)
        assertTrue(!resumed.interrupted)
        assertEquals(1, matrix.liveSlotCount)
    }
}
