package com.eignex.klause.lp.cut

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class BqpCutSeparatorTest {

    @Test
    fun `triangle separation emits all-minus Padberg inequality on K3`() {
        val graph = BqpProductGraph(
            vertexCols = intArrayOf(0, 1, 2),
            edges = listOf(
                BqpEdge(0, 1, wCol = 3),
                BqpEdge(0, 2, wCol = 4),
                BqpEdge(1, 2, wCol = 5),
            ),
        )
        // McCormick point x=(0.5, 0.5, 0.5), y=(0, 0, 0) violates x0 + x1 + x2 - y01 - y02 - y12 <= 1.
        val primal = doubleArrayOf(0.5, 0.5, 0.5, 0.0, 0.0, 0.0)
        val cuts = graph.separate(primal, 1e-7, maxCuts = 8, workLimit = 100_000L, stop = ExecutionControl.Never)

        val cut = cuts.single()
        assertEquals(listOf(0, 1, 2, 3, 4, 5), cut.columns.toList())
        assertEquals(listOf(1L, 1L, 1L, -1L, -1L, -1L), cut.coefficients.toList())
        assertEquals(1L, cut.rhs)
        assertTrue(evaluateCut(cut, primal) > cut.rhs + 1e-4)
    }

    @Test
    fun `triangle separation emits one-plus Padberg inequality on K3`() {
        val graph = BqpProductGraph(
            vertexCols = intArrayOf(0, 1, 2),
            edges = listOf(
                BqpEdge(0, 1, wCol = 3),
                BqpEdge(0, 2, wCol = 4),
                BqpEdge(1, 2, wCol = 5),
            ),
        )
        // Violates -x0 + y01 + y02 - y12 <= 0 at x=(0.5, 0.5, 0.5), y=(0.5, 0.5, 0.0).
        val primal = doubleArrayOf(0.5, 0.5, 0.5, 0.5, 0.5, 0.0)
        val cuts = graph.separate(primal, 1e-7, maxCuts = 8, workLimit = 100_000L, stop = ExecutionControl.Never)

        val cut = cuts.single()
        assertEquals(listOf(0, 3, 4, 5), cut.columns.toList())
        assertEquals(listOf(-1L, 1L, 1L, -1L), cut.coefficients.toList())
        assertEquals(0L, cut.rhs)
        assertTrue(evaluateCut(cut, primal) > cut.rhs + 1e-4)
    }

    @Test
    fun `odd cycle separation cuts off infeasible point on four cycle with no triangles`() {
        val graph = BqpProductGraph(
            vertexCols = intArrayOf(0, 1, 2, 3),
            edges = listOf(
                BqpEdge(0, 1, wCol = 4),
                BqpEdge(1, 2, wCol = 5),
                BqpEdge(2, 3, wCol = 6),
                BqpEdge(0, 3, wCol = 7),
            ),
        )
        // Violates -x2 - x3 - y01 + y12 + y23 + y03 <= 0.
        val primal = doubleArrayOf(0.5, 0.5, 0.5, 0.5, 0.0, 0.5, 0.5, 0.5)
        val cuts = graph.separate(primal, 1e-7, maxCuts = 8, workLimit = 100_000L, stop = ExecutionControl.Never)

        val cut = cuts.single()
        assertEquals(listOf(2, 3, 4, 5, 6, 7), cut.columns.toList())
        assertEquals(listOf(-1L, -1L, -1L, 1L, 1L, 1L), cut.coefficients.toList())
        assertEquals(0L, cut.rhs)
        assertTrue(evaluateCut(cut, primal) > cut.rhs + 1e-4)
    }

    @Test
    fun `separator extracts Tseitin AND gates with negated literals from clauses`() {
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
        // Substituting y02 = b2 - b4 into x0 + x1 + x2 - y01 - y02 - y12 <= 1 yields b0 + b1 - b3 + b4 - b5 <= 1.
        val primal = DoubleArray(rel.model.n)
        primal[rel.boolColOf[0]] = 0.5
        primal[rel.boolColOf[1]] = 0.5
        primal[rel.boolColOf[2]] = 0.5
        primal[rel.boolColOf[3]] = 0.0
        primal[rel.boolColOf[4]] = 0.5
        primal[rel.boolColOf[5]] = 0.0

        val cuts = BqpCutSeparator().separate(CutContext(problem, rel, primal, session))
        val cut = cuts.single()
        assertEquals(CutFamily.BQP, cut.family)
        assertEquals(Relation.LE, cut.rel)
        assertEquals(1L, cut.rhs)
        val lhsAtPrimal = (0 until cut.terms.size).sumOf {
            cut.terms.coefficientAt(it) * primal[cut.terms.columnAt(it)]
        }
        assertTrue(lhsAtPrimal > cut.rhs + 1e-4)
        // Check a tight feasible corner (b0=0, b1=1, b2=1 -> b3=0, b4=1, b5=1): 0 + 1 - 0 + 1 - 1 = 1 <= 1.
        val corner = LongArray(rel.model.n)
        corner[rel.boolColOf[1]] = 1L
        corner[rel.boolColOf[2]] = 1L
        corner[rel.boolColOf[4]] = 1L
        corner[rel.boolColOf[5]] = 1L
        val lhsCorner = (0 until cut.terms.size).sumOf { cut.terms.coefficientAt(it) * corner[cut.terms.columnAt(it)] }
        assertEquals(1L, lhsCorner)
    }

    @Test
    fun `separator extracts zero one integer products`() {
        val problem = intProblem(
            Array(6) { IntDomain(0L, 1L) },
            Product(0, 1, 3),
            Product(0, 2, 4),
            Product(1, 2, 5),
        )
        val session = PropagationSession(problem)
        val rel = CpToLpRelaxation(problem, LinearObjective(intCoefficients = LongArray(6) { 1L })).build(session)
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

    @Test
    fun `equal Long MIN_VALUE coefficients do not merge opposite signed columns`() {
        val problem = intProblem(
            arrayOf(IntDomain(-1L, 1L), IntDomain(-1L, 1L), IntDomain(-1L, 1L)),
            Linear(longArrayOf(Long.MIN_VALUE, Long.MIN_VALUE), intArrayOf(0, 1), LinearOp.EQ, 0L),
            Product(0, 1, 2),
        )
        val session = PropagationSession(problem)
        val rel = CpToLpRelaxation(problem, LinearObjective(intCoefficients = LongArray(3))).build(session)

        val extracted = extractFiniteQuadraticProducts(problem, rel)

        assertNotEquals(extracted.canonicalCol[rel.intColOf[0]], extracted.canonicalCol[rel.intColOf[1]])
    }

    private fun evaluateCut(cut: BqpCut, primal: DoubleArray): Double {
        var sum = 0.0
        for (i in cut.columns.indices) sum += cut.coefficients[i] * primal[cut.columns[i]]
        return sum
    }
}
