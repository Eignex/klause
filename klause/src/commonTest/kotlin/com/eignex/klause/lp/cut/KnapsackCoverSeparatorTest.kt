package com.eignex.klause.lp.cut

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class KnapsackCoverSeparatorTest {

    private fun posLits(n: Int) = IntArray(n) { Lit.make(it, true) }

    private fun coverVarsOf(r: LpRelaxation, cut: Cut): Set<Int> = cut.cols.map { r.colVarId[it] }.toSet()

    @Test
    fun `separator should lift a violated cover into a valid cut`() {
        val p = boolProblem(3, PseudoBoolean(longArrayOf(3, 3, 2), posLits(3), PbOp.LE, 4L))
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, 0))).build(PropagationSession(p))
        val sol = requireNotNull(RevisedSimplex(r.model).solve())
        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, PropagationSession(p)))

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        assertEquals(Relation.LE, cut.rel)
        assertEquals(setOf(0, 1, 2), coverVarsOf(r, cut))
        assertEquals(1L, cut.rhs)
    }

    @Test
    fun `extended cover should fold in a heavy item and separate a point the bare cover misses`() {
        val p = boolProblem(3, PseudoBoolean(longArrayOf(3, 3, 3), posLits(3), PbOp.LE, 4L))
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, -1))).build(PropagationSession(p))
        val sol = requireNotNull(RevisedSimplex(r.model).solve())
        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, PropagationSession(p)))
        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        assertEquals(setOf(0, 1, 2), coverVarsOf(r, cut))
        assertEquals(1L, cut.rhs)
    }

    @Test
    fun `lifting can combine conflicts from different source rows`() {
        val (a, b, c) = posLits(3)
        val p = boolProblem(
            4,
            PseudoBoolean(longArrayOf(3, 3, 3, 2), posLits(4), PbOp.LE, 8L),
            Cardinality(intArrayOf(a, b), min = 0, max = 1),
            Clause(intArrayOf(Lit.negate(b), Lit.negate(c))),
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(a, c), PbOp.LE, 1L),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, -1, -1))).build(session)
        val sol = requireNotNull(RevisedSimplex(r.model).solve())

        val cut = KnapsackCoverSeparator().separate(CutContext(p, r, sol.primal, session)).first()

        assertEquals(setOf(0, 1, 2, 3), coverVarsOf(r, cut))
        assertEquals(listOf(1L, 1L, 1L, 1L), cut.coeffs.toList())
        assertEquals(2L, cut.rhs)
    }

    @Test
    fun `separator should handle mixed sign pseudo boolean rows by complementing negative weights`() {
        // 3*x0 + 3*x1 - 2*x2 <= 2  <=>  3*x0 + 3*x1 + 2*(1 - x2) <= 4.
        // Fractional point x = (2/3, 2/3, 1) violates x0 + x1 + (1 - x2) <= 1 <=> x0 + x1 - x2 <= 0.
        val p = boolProblem(3, PseudoBoolean(longArrayOf(3, 3, -2), posLits(3), PbOp.LE, 2L))
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = longArrayOf(-1, -1, 0))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.boolColOf[0]] = 0.7
        primal[r.boolColOf[1]] = 0.7
        primal[r.boolColOf[2]] = 1.0

        val cuts = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session))

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first()
        val lpLhs = cut.cols.indices.sumOf { cut.coeffs[it] * primal[cut.cols[it]] }
        assertTrue(lpLhs > cut.rhs + 1e-6)
        for (vals in listOf(
            longArrayOf(1L, 0L, 1L),
            longArrayOf(0L, 1L, 1L),
            longArrayOf(0L, 0L, 0L),
            longArrayOf(0L, 0L, 1L),
        )) {
            val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * vals[r.colVarId[cut.cols[it]]] }
            assertTrue(lhs <= cut.rhs)
        }
    }

    @Test
    fun `linear binary knapsack lifting should use at most one linear clique groups`() {
        // 3*x0 + 3*x1 + 3*x2 + 2*x3 <= 8 with clique x0 + x1 + x2 <= 1 over binary integers.
        // Without cliques, lifting x3 gets alpha = 0; with the clique, max cover sum in {0,1,2} is 1, so alpha = 1.
        val p = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(3, 3, 3, 2), intArrayOf(0, 1, 2, 3), LinearOp.LE, 8),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.LE, 1),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1))).build(session)
        val primal = DoubleArray(r.model.n)
        primal[r.intColOf[0]] = 0.8
        primal[r.intColOf[1]] = 0.8
        primal[r.intColOf[2]] = 0.8
        primal[r.intColOf[3]] = 0.8

        val cut = KnapsackCoverSeparator().separate(CutContext(p, r, primal, session)).first()

        assertEquals(setOf(0, 1, 2, 3), coverVarsOf(r, cut))
        assertEquals(listOf(1L, 1L, 1L, 1L), cut.coeffs.toList())
        assertEquals(2L, cut.rhs)
    }

    @Test
    fun `separator should record positive work and poll cancellation across lifting`() {
        val n = 24
        val lits = posLits(n)
        val factors = buildList<Factor> {
            for (row in 0 until 6) {
                add(PseudoBoolean(LongArray(n) { i -> if (i % 6 == row) 17L else 11L }, lits, PbOp.LE, 60L))
            }
            for (i in 0 until n) {
                for (j in i + 1 until minOf(n, i + 4)) add(Clause(intArrayOf(Lit.negate(lits[i]), Lit.negate(lits[j]))))
            }
        }.toTypedArray()
        val p = boolProblem(n, *factors)
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(n) { -1L })).build(session)
        var work = 0L
        var polls = 0

        KnapsackCoverSeparator().separate(
            CutContext(
                p, r, DoubleArray(r.model.n) { 0.45 }, session,
                cancellation = ExecutionControl {
                    polls++
                    false
                },
                onWork = { work += it },
            ),
        )

        assertTrue(work > 0L, "expected positive recorded work, got $work")
        assertTrue(polls > 1, "expected cancellation polls during separation, got $polls")
    }

    @Test
    fun `separator should stop early when cancellation poll trips mid separation`() {
        val n = 24
        val lits = posLits(n)
        val factors = buildList<Factor> {
            for (row in 0 until 6) {
                add(PseudoBoolean(LongArray(n) { i -> if (i % 6 == row) 17L else 11L }, lits, PbOp.LE, 60L))
            }
            for (i in 0 until n) {
                for (j in i + 1 until minOf(n, i + 4)) add(Clause(intArrayOf(Lit.negate(lits[i]), Lit.negate(lits[j]))))
            }
        }.toTypedArray()
        val p = boolProblem(n, *factors)
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(n) { -1L })).build(session)
        val primal = DoubleArray(r.model.n) { 0.45 }
        var fullWork = 0L
        KnapsackCoverSeparator().separate(CutContext(p, r, primal, session, onWork = { fullWork += it }))
        var cancelledWork = 0L
        var polls = 0

        KnapsackCoverSeparator().separate(
            CutContext(
                p, r, primal, session,
                cancellation = ExecutionControl { ++polls >= 3 },
                onWork = { cancelledWork += it },
            ),
        )

        assertTrue(cancelledWork > 0L, "expected cancellation after work started, got $cancelledWork")
        assertTrue(cancelledWork < fullWork, "expected early stop work $cancelledWork < $fullWork")
    }

    @Test
    fun `separator should stop within the configured work limit`() {
        val n = 24
        val lits = posLits(n)
        val factors = buildList<Factor> {
            for (row in 0 until 6) {
                add(PseudoBoolean(LongArray(n) { i -> if (i % 6 == row) 17L else 11L }, lits, PbOp.LE, 60L))
            }
            for (i in 0 until n) {
                for (j in i + 1 until minOf(n, i + 4)) add(Clause(intArrayOf(Lit.negate(lits[i]), Lit.negate(lits[j]))))
            }
        }.toTypedArray()
        val p = boolProblem(n, *factors)
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(n) { -1L })).build(session)
        var recorded = 0L
        val limit = 300L

        KnapsackCoverSeparator().separate(
            CutContext(p, r, DoubleArray(r.model.n) { 0.45 }, session, onWork = { recorded += it }, workLimit = limit),
        )

        assertTrue(recorded in 1L..limit, "expected work in 1..$limit, got $recorded")
    }
}
