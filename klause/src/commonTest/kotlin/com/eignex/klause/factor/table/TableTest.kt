package com.eignex.klause.factor.table

import com.eignex.klause.factor.FactorPropagationOracle
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.projection.executionCapabilities
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class TableTest {

    private val allPairs = Table(intArrayOf(0, 1), longArrayOf(0, 0, 0, 1, 1, 0, 1, 1))

    private val tableSemantics = listOf(
        Table(intArrayOf(0, 1), longArrayOf(0, 0, 2, 2)) to
            { x: Long, y: Long -> x == y && x != 1L },
        Table(intArrayOf(0, 1), longArrayOf(0, 1), longArrayOf(1, Long.MAX_VALUE)) to
            { x: Long, y: Long -> x <= 1L && y >= 1L },
        Table(intArrayOf(0, 0), longArrayOf(0, 1, 2, 2)) to
            { x: Long, _: Long -> x == 2L },
    )

    @Test
    fun `streamed keys should match materialized keys for sorted point and interval rows`() {
        val xs = intArrayOf(2, 0, 2)
        val rows = longArrayOf(3, -1, 3, 1, Long.MIN_VALUE, 1, 3, -1, 3)
        val upper = longArrayOf(4, 0, 4, 1, Long.MAX_VALUE, 1, 3, -1, 3)
        for (table in listOf(Table(xs, rows), Table(xs, rows, upper))) {
            assertStreamedKeyMatches(table, table::writeStructuralKey)
        }
    }

    @Test
    fun `reduction should preserve survivor order duplicates and repeated columns`() {
        val expected = longArrayOf(2, 1, 2, 0, 2, 0, 2, 1, 2, 1, 0, 1)
        val xs = intArrayOf(1, 0, 1)
        val domains = arrayOf(IntDomain(0, 2), IntDomain(0, 2))
        for (rejectedRow in 0..4) {
            val split = rejectedRow * xs.size
            val tuples = LongArray(expected.size + 2 * xs.size)
            expected.copyInto(tuples, endIndex = split)
            longArrayOf(0, 3, 0).copyInto(tuples, split)
            expected.copyInto(tuples, split + xs.size, split)
            longArrayOf(0, 3, 0).copyInto(tuples, expected.size + xs.size)
            val table = Table(xs, tuples)

            val r = table.structuralReduce(domains)

            assertTrue(r is FactorReduction.Rewrite)
            val reduced = r.replacement.single() as Table
            assertContentEquals(xs, reduced.xs)
            assertContentEquals(expected, reduced.tuples)
        }
    }

    @Test
    fun `feasible tuples should leave the table unchanged`() {
        val domains = arrayOf(IntDomain(0, 1), IntDomain(0, 1))
        for (table in listOf(allPairs, Table(intArrayOf(0, 1), longArrayOf(0, 1)))) {
            assertEquals(FactorReduction.Unchanged, table.structuralReduce(domains))
        }
    }

    @Test
    fun `a single surviving tuple should become equalities and drop the table`() {
        for (x in 0L..1L) {
            for (y in 0L..1L) {
                val domains = arrayOf(IntDomain(x, x), IntDomain(y, y))

                val r = allPairs.structuralReduce(domains)

                assertTrue(r is FactorReduction.Rewrite)
                val expected = listOf(
                    Linear(longArrayOf(1), intArrayOf(0), LinearOp.EQ, x),
                    Linear(longArrayOf(1), intArrayOf(1), LinearOp.EQ, y),
                )
                assertEquals(expected.map { it.structuralKey() }, r.replacement.map { it.structuralKey() })
            }
        }
    }

    @Test
    fun `table filtering should preserve every independently allowed assignment`() {
        for ((table, satisfies) in tableSemantics) {
            val problem = Problem(0, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(table))
            FactorPropagationOracle.assertSound(problem) { satisfies(it.ints[0], it.ints[1]) }
        }
    }

    @Test
    fun `complete table checks should agree with independent source semantics`() {
        for ((table, satisfies) in tableSemantics) {
            val problem = Problem(0, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(table))
            val session = PropagationSession(problem)
            for (x in 0L..2L) {
                for (y in 0L..2L) {
                    session.popToLevel(0)
                    val accepted = session.pinInt(0, x) !is PropagationResult.Unsat &&
                        session.pinInt(1, y) !is PropagationResult.Unsat
                    assertEquals(satisfies(x, y), accepted)
                }
            }
        }
    }

    @Test
    fun `table invariant satisfaction should agree with independent source semantics`() {
        for ((table, satisfies) in tableSemantics) {
            val problem = Problem(0, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(table))
            val state = LocalSearchState(problem.bake(), Random(0))
            for (x in 0L..2L) {
                for (y in 0L..2L) {
                    state.assignAndRecompute(x, y)

                    assertEquals(satisfies(x, y), !state.factors[0].isViolated(state, 0))
                    assertEquals(satisfies(x, y), state.factorDegree[0] == 0)
                }
            }
        }
    }

    @Test
    fun `table move scoring should agree with the committed assignment`() {
        val table = Table(intArrayOf(0, 1), longArrayOf(0, 0, 2, 2))
        val state = LocalSearchState(
            Problem(0, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(table)).bake(),
            Random(0),
        )
        state.assignAndRecompute(0, 0)
        val before = state.factorDegree[0]

        val delta = state.factors[0].deltaIfIntSet(state, 0, 0, 2)
        state.apply(Move.IntSet(0, 2))

        assertEquals(before + delta, state.factorDegree[0])
        assertTrue(state.factors[0].isViolated(state, 0))
        state.apply(Move.IntSet(1, 2))
        assertFalse(state.factors[0].isViolated(state, 0))
    }

    @Test
    fun `ground table hull should retain every independently allowed assignment`() {
        val table = Table(intArrayOf(0, 1), longArrayOf(0, 0, 2, 2))
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(table))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val relaxation = CpToLpRelaxation(problem, objective, tableHull = true).build(PropagationSession(problem))
        val model = relaxation.model
        assertTrue(0 in relaxation.hullFactorIds)

        for (value in listOf(0L, 2L)) {
            val point = LongArray(model.n) { col ->
                if (relaxation.colVarId[col] >= 0) {
                    value - model.loShift[col]
                } else {
                    val requirements = relaxation.colReq[col]!!
                    if ((requirements.indices step 2).all { requirements[it + 1] == value }) 1L else 0L
                }
            }
            val sums = LongArray(model.m)
            for (col in point.indices) {
                assertTrue(point[col] >= 0)
                if (model.hasUpper[col]) assertTrue(point[col] <= model.upper[col])
                model.forEachInColumn(col) { row, coefficient -> sums[row] += coefficient * point[col] }
            }
            for (row in sums.indices) {
                val slack = model.rhs[row] - sums[row]
                assertTrue(slack >= 0)
                if (model.hasUpper[model.n + row]) assertTrue(slack <= model.upper[model.n + row])
            }
        }
    }

    @Test
    fun `short table intervals should decline point tuple hulls`() {
        val table = Table(intArrayOf(0, 1), longArrayOf(0, 0), longArrayOf(2, 2))
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 2) }, arrayOf<Factor>(table))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val session = PropagationSession(problem)

        val enabled = CpToLpRelaxation(problem, objective, tableHull = true).build(session)
        val disabled = CpToLpRelaxation(problem, objective, tableHull = false).build(session)

        assertEquals(RelaxationCapability.NONE, table.executionCapabilities().relaxation)
        assertEquals(disabled.model.m, enabled.model.m)
        assertEquals(disabled.model.n, enabled.model.n)
    }

    @Test
    fun `structural reduction should drop dead tuples beyond 4096 rows`() {
        val rows = 5000
        val tuples = LongArray(rows * 2) { idx ->
            val r = idx / 2
            if (r < 2) r.toLong() else 10L
        }
        val table = Table(intArrayOf(0, 1), tuples)
        val reduced = table.structuralReduce(arrayOf(IntDomain(0, 1), IntDomain(0, 1)))
        assertTrue(reduced is FactorReduction.Rewrite)
        val kept = reduced.replacement.single() as Table
        assertEquals(2, kept.numTuples)
    }

    @Test
    fun `structural reduction should return unchanged when cancelled mid-scan`() {
        val rows = 5000
        val tuples = LongArray(rows * 2) { idx -> if (idx < 4) 0L else 10L }
        val table = Table(intArrayOf(0, 1), tuples)
        val reduced = table.structuralReduce(arrayOf(IntDomain(0, 1), IntDomain(0, 1)), ExecutionControl { true })
        assertEquals(FactorReduction.Unchanged, reduced)
    }

    @Test
    fun `interval table value relabelling should decline swaps on non-trivial interval cells`() {
        val intervalTable = Table(
            xs = intArrayOf(0, 1),
            tuples = longArrayOf(2L, 0L, Long.MIN_VALUE, 5L),
            hi = longArrayOf(4L, 0L, Long.MAX_VALUE, 5L),
        )
        val swap13 = { v: Long ->
            when (v) {
                1L -> 3L
                3L -> 1L
                else -> v
            }
        }

        assertEquals(null, intervalTable.remapValues(swap13))

        val wildcardPointTable = Table(
            xs = intArrayOf(0, 1),
            tuples = longArrayOf(1L, 0L, Long.MIN_VALUE, 5L),
            hi = longArrayOf(1L, 0L, Long.MAX_VALUE, 5L),
        )
        val remapped = wildcardPointTable.remapValues(swap13) as Table
        assertContentEquals(longArrayOf(3L, 0L, Long.MIN_VALUE, 5L), remapped.tuples)
        assertContentEquals(longArrayOf(3L, 0L, Long.MAX_VALUE, 5L), remapped.hi)
    }

    @Test
    fun `affine table substitution should compute exact inverse images near 64-bit limits`() {
        val cases = listOf(
            Triple(Long.MAX_VALUE, 2 to -1, 4_611_686_018_427_387_904L),
            Triple(Long.MIN_VALUE, -2 to 2, 4_611_686_018_427_387_905L),
            Triple(Long.MIN_VALUE, -1 to -1, Long.MAX_VALUE),
        )
        for ((cell, transform, expected) in cases) {
            val (scale, offset) = transform
            val table = Table(intArrayOf(0), longArrayOf(cell))

            assertTrue(table.canSubstituteAffine(x = 0, scale = scale, offset = offset, replacement = 1))
            val rewritten = assertIs<Table>(
                table.substituteAffine(x = 0, scale = scale, offset = offset, replacement = 1),
            )
            assertContentEquals(intArrayOf(1), rewritten.xs)
            assertContentEquals(longArrayOf(expected), rewritten.tuples)
        }
    }

    @Test
    fun `affine table substitution should decline unit rewrites whose inverse overflows 64-bit signed range`() {
        val cases = listOf(
            Triple(longArrayOf(0L, Long.MAX_VALUE), 1, -1),
            Triple(longArrayOf(Long.MIN_VALUE), -1, 0),
        )
        for ((tuples, scale, offset) in cases) {
            val table = Table(intArrayOf(0), tuples)

            assertFalse(table.canSubstituteAffine(x = 0, scale = scale, offset = offset, replacement = 1))
            assertNull(table.substituteAffine(x = 0, scale = scale, offset = offset, replacement = 1))
        }
    }
}
