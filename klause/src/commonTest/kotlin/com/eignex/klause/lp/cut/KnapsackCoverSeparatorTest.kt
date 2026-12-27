package com.eignex.klause.lp.cut

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.intProblem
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
        // Verify soundness on all 8 Boolean assignments satisfying 3*x0 + 3*x1 - 2*x2 <= 2.
        for (mask in 0 until 8) {
            val x0 = (mask and 1).toLong()
            val x1 = ((mask shr 1) and 1).toLong()
            val x2 = ((mask shr 2) and 1).toLong()
            if (3 * x0 + 3 * x1 - 2 * x2 <= 2) {
                val vals = longArrayOf(x0, x1, x2)
                val lhs = cut.cols.indices.sumOf { cut.coeffs[it] * vals[r.colVarId[cut.cols[it]]] }
                assertTrue(lhs <= cut.rhs)
            }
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
}
