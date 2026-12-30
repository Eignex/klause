package com.eignex.klause.lp.cut

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AggregationMirSeparatorTest {

    private fun separate(p: Problem, obj: LinearObjective): Pair<List<Cut>, LpRelaxation>? {
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, obj).build(session)
        if (r.model.n == 0) return null
        val sol = RevisedSimplex(r.model).solve() ?: return null
        val cuts = AggregationMirSeparator().separate(CutContext(p, r, sol.primal, session))
        return cuts to r
    }

    private fun satisfies(f: Linear, x: IntArray): Boolean {
        var s = 0L
        for (i in f.vars.indices) s += checkNotNull(f.integerConstants).coeffs[i] * x[f.vars[i]]
        return when (f.op) {
            LinearOp.LE -> s <= checkNotNull(f.integerConstants).bound
            LinearOp.GE -> s >= checkNotNull(f.integerConstants).bound
            LinearOp.EQ -> s == checkNotNull(f.integerConstants).bound
            else -> true
        }
    }

    private fun cutHolds(cut: Cut, rel: LpRelaxation, x: IntArray): Boolean {
        var s = 0L
        for (k in cut.cols.indices) s += cut.coeffs[k] * x[rel.colVarId[cut.cols[k]]]
        return s <= cut.rhs
    }

    private fun assertCutsValid(p: Problem, cuts: List<Cut>, rel: LpRelaxation) {
        val lins = p.factors.filterIsInstance<Linear>()
        val x = IntArray(p.numIntVars)
        fun recurse(v: Int) {
            if (v == p.numIntVars) {
                if (lins.all { satisfies(it, x) }) {
                    for (cut in cuts) {
                        assertTrue(
                            cutHolds(cut, rel, x),
                            "cut ${cut.cols.toList()}·x ≤ ${cut.rhs} cuts off feasible ${x.toList()}",
                        )
                    }
                }
                return
            }
            val d = p.finiteIntDomain(v)
            for (value in d.min..d.max) {
                x[v] = value.toInt()
                recurse(v + 1)
            }
        }
        recurse(0)
    }

    @Test
    fun `single row half cut should separate and stay valid`() {
        // 2x + 2y <= 3: the LP reaches x + y = 1.5 while every integer point has x + y <= 1.
        val p = intProblem(Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3), IntDomain(0, 3), IntDomain(0, 3))
        val obj = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val (cuts, rel) = separate(p, obj) ?: error("LP should solve")
        assertTrue(cuts.isNotEmpty())
        assertCutsValid(p, cuts, rel)
    }

    @Test
    fun `half cut preserves column order when repeated literals cancel`() {
        val canceled = Lit.make(5, positive = true)
        val positive = Lit.make(13, positive = true)
        val negative = Lit.make(18, positive = false)
        // The cardinality upper side is 1 + 2a + 2(1 - b) <= 4, so the half cut is a - b <= 0.
        val row = Cardinality(intArrayOf(canceled, Lit.negate(canceled), positive, positive, negative, negative), 0, 4)
        val p = intProblem(arrayOf(IntDomain(0, 1)), row, numBoolVars = 19)
        val session = PropagationSession(p)
        val objective = LinearObjective(boolWeights = LongArray(19) { 1L }, intCoefficients = longArrayOf(1L))
        val rel = CpToLpRelaxation(p, objective).build(session)
        val primal = DoubleArray(rel.model.n)
        val a = rel.boolColOf[Lit.variable(positive)]
        val b = rel.boolColOf[Lit.variable(negative)]
        primal[a] = 0.5

        val cut = AggregationMirSeparator().separate(CutContext(p, rel, primal, session)).single()

        // The canceled column occupies the slot that would otherwise put b ahead of a.
        assertContentEquals(intArrayOf(a, b), cut.cols)
        assertContentEquals(longArrayOf(1L, -1L), cut.coeffs)
        assertEquals(0L, cut.rhs)
    }

    @Test
    fun `paired half cut unshifts the surviving column after cancellation`() {
        val p = intProblem(
            arrayOf(IntDomain(-2, -1), IntDomain(3, 4)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 2),
            Linear(intArrayOf(-1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
        )
        val session = PropagationSession(p)
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, -1L))
        val rel = CpToLpRelaxation(p, objective).build(session)
        val primal = DoubleArray(rel.model.n)
        primal[rel.intColOf[0]] = -1.5
        primal[rel.intColOf[1]] = 3.5

        val cut = AggregationMirSeparator().separate(CutContext(p, rel, primal, session)).single()

        assertContentEquals(intArrayOf(rel.intColOf[1]), cut.cols)
        assertContentEquals(longArrayOf(1L), cut.coeffs)
        assertEquals(3L, cut.rhs)
    }

    @Test
    fun `half cut should not be derived over a column open below`() {
        // The rounding shift x - lo must not lean on an invented endpoint for a global cut.
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            factors = arrayOf<Factor>(Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.LE, 3)),
            openIntLo = booleanArrayOf(true, false),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(-1L, -1L))
        val (cuts, _) = separate(p, obj) ?: error("LP should solve")
        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `half cut reversal preserves the equality witness at the signed limit`() {
        val witness = 1L shl 62
        val p = intProblem(Linear(longArrayOf(-2L), intArrayOf(0), LinearOp.EQ, Long.MIN_VALUE), IntDomain(0L, witness))
        val session = PropagationSession(p)
        val rel = CpToLpRelaxation(p, LinearObjective(intCoefficients = longArrayOf(1L))).build(session)
        val primal = DoubleArray(rel.model.n)
        primal[rel.intColOf[0]] = witness.toDouble()

        val cuts = AggregationMirSeparator().separate(CutContext(p, rel, primal, session))

        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `half cut shift preserves the upper boundary witness at the signed limit`() {
        val p = intProblem(Linear(longArrayOf(2L), intArrayOf(0), LinearOp.LE, 0L), IntDomain(-(1L shl 62), 0L))
        val obj = LinearObjective(intCoefficients = longArrayOf(-1L))
        val session = PropagationSession(p)
        val rel = CpToLpRelaxation(p.withFactors(emptyList()), obj).build(session)
        val primal = DoubleArray(rel.model.n)

        val cuts = AggregationMirSeparator().separate(CutContext(p, rel, primal, session))

        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `single sided cardinalities should not spend aggregation row budget on vacuous sides`() {
        val x0 = Lit.make(0, true)
        val x1 = Lit.make(1, true)
        val x2 = Lit.make(2, true)
        val factors = buildList<Factor> {
            // 30 at-most-one rows would consume 60 slots (> maxAggregationRows = 48) if vacuous >= 0 sides were kept.
            for (i in 0 until 30) {
                add(Cardinality.atMostOne(intArrayOf(Lit.make(3 + 2 * i, true), Lit.make(4 + 2 * i, true))))
            }
            add(Cardinality(intArrayOf(x0, x0, x1, x1, x2), min = 0, max = 3))
        }
        val numBools = 3 + 60
        val p = Problem(numBoolVars = numBools, numIntVars = 0, intDomains = emptyArray(), factors = factors)
        val session = PropagationSession(p)
        val objective = LinearObjective(boolWeights = LongArray(numBools) { 1L })
        val rel = CpToLpRelaxation(p, objective).build(session)
        val primal = DoubleArray(rel.model.n)
        primal[rel.boolColOf[0]] = 1.0
        primal[rel.boolColOf[1]] = 0.5

        val cuts = AggregationMirSeparator().separate(CutContext(p, rel, primal, session))

        assertTrue(cuts.isNotEmpty())
    }
}
