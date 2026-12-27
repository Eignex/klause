package com.eignex.klause.lp.cut

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BqpCutSeparatorTest {

    @Test
    fun `triangle separation cuts off infeasible McCormick point on K3`() {
        // Vertices x0=col0, x1=col1, x2=col2; products y01=col3, y02=col4, y12=col5.
        val graph = BqpProductGraph(
            vertexCols = intArrayOf(0, 1, 2),
            edges = listOf(
                BqpEdge(0, 1, wCol = 3),
                BqpEdge(0, 2, wCol = 4),
                BqpEdge(1, 2, wCol = 5),
            ),
        )
        // McCormick-feasible point x=(0.5, 0.5, 0.5), y=(0, 0, 0) violates x0 + x1 + x2 - y01 - y02 - y12 <= 1.
        val primal = doubleArrayOf(0.5, 0.5, 0.5, 0.0, 0.0, 0.0)
        val cuts = graph.separate(primal, 1e-7, maxCuts = 8, workLimit = 100_000L, stop = ExecutionControl.Never)

        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            assertValidOnBinaryCube(cut, 3)
            assertTrue(evaluateCut(cut, primal) > cut.rhs + 1e-4)
        }
    }

    @Test
    fun `triangle separation catches one-plus Padberg triangle inequality`() {
        val graph = BqpProductGraph(
            vertexCols = intArrayOf(0, 1, 2),
            edges = listOf(
                BqpEdge(0, 1, wCol = 3),
                BqpEdge(0, 2, wCol = 4),
                BqpEdge(1, 2, wCol = 5),
            ),
        )
        // x=(0.5, 0.5, 0.5), y01=0.5, y02=0.5, y12=0.0 violates y01 + y02 - y12 - x0 <= 0 (lhs = 0.5 > 0).
        val primal = doubleArrayOf(0.5, 0.5, 0.5, 0.5, 0.5, 0.0)
        val cuts = graph.separate(primal, 1e-7, maxCuts = 8, workLimit = 100_000L, stop = ExecutionControl.Never)

        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            assertValidOnBinaryCube(cut, 3)
            assertTrue(evaluateCut(cut, primal) > cut.rhs + 1e-4)
        }
    }

    @Test
    fun `odd cycle separation cuts off infeasible point on four cycle with no triangles`() {
        // 4-cycle: 0-1-2-3-0 with products y01=4, y12=5, y23=6, y03=7 (no triangles exist).
        val graph = BqpProductGraph(
            vertexCols = intArrayOf(0, 1, 2, 3),
            edges = listOf(
                BqpEdge(0, 1, wCol = 4),
                BqpEdge(1, 2, wCol = 5),
                BqpEdge(2, 3, wCol = 6),
                BqpEdge(0, 3, wCol = 7),
            ),
        )
        // x=(0.5, 0.5, 0.5, 0.5), y01=0 (z01=1), y12=0.5 (z12=0), y23=0.5 (z23=0), y03=0.5 (z03=0).
        // Violates z01 - z12 - z23 - z03 <= 0 (violation 1.0 in z, 0.5 in x/y).
        val primal = doubleArrayOf(0.5, 0.5, 0.5, 0.5, 0.0, 0.5, 0.5, 0.5)
        val cuts = graph.separate(primal, 1e-7, maxCuts = 8, workLimit = 100_000L, stop = ExecutionControl.Never)

        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            assertValidOn4Cycle(cut)
            assertTrue(evaluateCut(cut, primal) > cut.rhs + 1e-4)
        }
    }

    @Test
    fun `separator extracts Tseitin AND gates with negated literals from clauses`() {
        // b0, b1, b2 are original booleans; b3 = b0 AND b1, b4 = (~b0) AND b2, b5 = b1 AND b2.
        fun andClauses(target: Int, l1: Int, l2: Int): List<Clause> = listOf(
            Clause(intArrayOf(Lit.negate(target), l1)),
            Clause(intArrayOf(Lit.negate(target), l2)),
            Clause(intArrayOf(target, Lit.negate(l1), Lit.negate(l2))),
        )
        val b0 = Lit.make(0, true)
        val b1 = Lit.make(1, true)
        val b2 = Lit.make(2, true)
        val b3 = Lit.make(3, true)
        val b4 = Lit.make(4, true)
        val b5 = Lit.make(5, true)
        val factors = andClauses(b3, b0, b1) + andClauses(b4, Lit.negate(b0), b2) + andClauses(b5, b1, b2)
        val problem = boolProblem(6, *factors.toTypedArray())
        val session = PropagationSession(problem)
        val rel = CpToLpRelaxation(problem, LinearObjective(boolWeights = LongArray(6))).build(session)

        // x=(0.5, 0.5, 0.5), y01=b3=0, y02=b2-b4=0 => b4=0.5, y12=b5=0.
        val primal = DoubleArray(rel.model.n)
        primal[rel.boolColOf[0]] = 0.5
        primal[rel.boolColOf[1]] = 0.5
        primal[rel.boolColOf[2]] = 0.5
        primal[rel.boolColOf[3]] = 0.0
        primal[rel.boolColOf[4]] = 0.5
        primal[rel.boolColOf[5]] = 0.0

        val cuts = BqpCutSeparator().separate(CutContext(problem, rel, primal, session))
        assertTrue(cuts.isNotEmpty())
        for (cut in cuts) {
            assertEquals(CutFamily.BQP, cut.family)
            assertEquals(Relation.LE, cut.rel)
            // Verify cut holds on all 8 binary assignments of (b0, b1, b2).
            for (mask in 0 until 8) {
                val x0 = mask and 1
                val x1 = (mask ushr 1) and 1
                val x2 = (mask ushr 2) and 1
                val vals = LongArray(rel.model.n)
                vals[rel.boolColOf[0]] = x0.toLong()
                vals[rel.boolColOf[1]] = x1.toLong()
                vals[rel.boolColOf[2]] = x2.toLong()
                vals[rel.boolColOf[3]] = (x0 * x1).toLong()
                vals[rel.boolColOf[4]] = ((1 - x0) * x2).toLong()
                vals[rel.boolColOf[5]] = (x1 * x2).toLong()
                var lhs = 0L
                for (i in 0 until cut.terms.size) lhs += cut.terms.coefficientAt(i) * vals[cut.terms.columnAt(i)]
                assertTrue(lhs <= cut.rhs, "BQP cut violated at mask=$mask: $lhs > ${cut.rhs}")
            }
        }
    }

    @Test
    fun `separator extracts zero one integer products`() {
        val zeroOne = IntDomain.range(0L, 1L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 6,
            declaredIntDomains = Array(6) { zeroOne },
            factors = arrayOf(
                Product(0, 1, 3),
                Product(0, 2, 4),
                Product(1, 2, 5),
            ),
        )
        val session = PropagationSession(problem)
        val rel = CpToLpRelaxation(problem, LinearObjective(intCoefficients = LongArray(6))).build(session)
        val primal = DoubleArray(rel.model.n)
        primal[rel.intColOf[0]] = 0.5
        primal[rel.intColOf[1]] = 0.5
        primal[rel.intColOf[2]] = 0.5
        primal[rel.intColOf[3]] = 0.0
        primal[rel.intColOf[4]] = 0.0
        primal[rel.intColOf[5]] = 0.0

        val cuts = BqpCutSeparator().separate(CutContext(problem, rel, primal, session))
        assertTrue(cuts.isNotEmpty())
        assertEquals(CutFamily.BQP, cuts.first().family)
    }

    private fun evaluateCut(cut: BqpCut, primal: DoubleArray): Double {
        var sum = 0.0
        for (i in cut.columns.indices) sum += cut.coefficients[i] * primal[cut.columns[i]]
        return sum
    }

    private fun assertValidOnBinaryCube(cut: BqpCut, n: Int) {
        for (mask in 0 until (1 shl n)) {
            val x = LongArray(n) { ((mask ushr it) and 1).toLong() }
            val vals = longArrayOf(x[0], x[1], x[2], x[0] * x[1], x[0] * x[2], x[1] * x[2])
            var lhs = 0L
            for (i in cut.columns.indices) lhs += cut.coefficients[i] * vals[cut.columns[i]]
            assertTrue(lhs <= cut.rhs, "Cut violated at binary assignment $mask: $lhs > ${cut.rhs}")
        }
    }

    private fun assertValidOn4Cycle(cut: BqpCut) {
        for (mask in 0 until 16) {
            val x = LongArray(4) { ((mask ushr it) and 1).toLong() }
            val vals = longArrayOf(
                x[0], x[1], x[2], x[3],
                x[0] * x[1], x[1] * x[2], x[2] * x[3], x[0] * x[3],
            )
            var lhs = 0L
            for (i in cut.columns.indices) lhs += cut.coefficients[i] * vals[cut.columns[i]]
            assertTrue(lhs <= cut.rhs, "4-cycle cut violated at mask=$mask: $lhs > ${cut.rhs}")
        }
    }
}
