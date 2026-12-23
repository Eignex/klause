package com.eignex.klause.lp.cut

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutPremise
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
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class CliqueCutSeparatorTest {

    private fun excl(a: Int, b: Int): Clause = Clause(intArrayOf(Lit.make(a, false), Lit.make(b, false)))

    private fun cliqueVars(r: LpRelaxation, cut: Cut): Set<Int> = cut.cols.map { r.colVarId[it] }.toSet()

    @Test
    fun `separator should extend a base at-most-one into a full clique cut`() {
        val p = Problem(
            numBoolVars = 4,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), min = 0, max = 1),
                excl(0, 2),
                excl(1, 2),
                excl(0, 3),
                excl(1, 3),
                excl(2, 3),
            ),
        )
        val r = CpToLpRelaxation(
            p,
            LinearObjective(boolWeights = longArrayOf(-1, -1, -1, -1)),
        ).build(PropagationSession(p))
        val sol = requireNotNull(RevisedSimplex(r.model).solve())
        val cuts = CliqueCutSeparator().separate(CutContext(p, r, sol.primal, PropagationSession(p)))

        assertTrue(cuts.isNotEmpty())
        val cut = cuts.first { it.rel == Relation.LE }
        assertEquals(1L, cut.rhs)
        assertEquals(setOf(0, 1, 2, 3), cliqueVars(r, cut))
    }

    @Test
    fun `separator should retain signed binary premises for an edge only cut`() {
        val literals = IntArray(4) { Lit.make(it, positive = it % 2 == 0) }
        val factors = buildList<Factor> {
            for (i in literals.indices) {
                for (j in i + 1 until literals.size) {
                    add(Clause(intArrayOf(Lit.negate(literals[i]), Lit.negate(literals[j]))))
                }
            }
        }
        val p = Problem(numBoolVars = 4, numIntVars = 0, intDomains = emptyArray(), factors = factors.toTypedArray())
        val objective = LinearObjective(boolWeights = longArrayOf(-1, 1, -1, 1))
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, objective).build(session)
        val solution = requireNotNull(RevisedSimplex(r.model).solve())

        val cut = CliqueCutSeparator().separate(CutContext(p, r, solution.primal, session)).single()
        val mapped = assertNotNull(SharedCut.fromCut(cut, r)?.toCut(r))

        assertEquals(Relation.LE, mapped.rel)
        assertEquals(-1L, mapped.rhs)
        assertEquals(
            mapOf(0 to 1L, 1 to -1L, 2 to 1L, 3 to -1L),
            mapped.cols.indices.associate { r.colVarId[mapped.cols[it]] to mapped.coeffs[it] },
        )
        val facts = assertNotNull(mapped.provenance).facts
        assertEquals(6, facts.size)
        assertTrue(facts.all { it.global && it.premise is CutPremise.Row })
    }

    @Test
    fun `separator should find both overlapping cliques without joining nonadjacent literals`() {
        val p = Problem(
            numBoolVars = 4,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(excl(0, 1), excl(0, 2), excl(1, 2), excl(0, 3), excl(1, 3)),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(4))).build(session)

        val cuts = CliqueCutSeparator().separate(CutContext(p, r, DoubleArray(r.model.n) { 0.5 }, session))

        assertEquals(setOf(setOf(0, 1, 2), setOf(0, 1, 3)), cuts.map { cliqueVars(r, it) }.toSet())
        assertEquals(2, cuts.size)
    }

    @Test
    fun `separator should find a violated clique across maximal at-most-one rows`() {
        val p = Problem(
            numBoolVars = 6,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Cardinality(intArrayOf(0, 1, 3).map { Lit.make(it, true) }.toIntArray(), min = 0, max = 1),
                Cardinality(intArrayOf(0, 2, 4).map { Lit.make(it, true) }.toIntArray(), min = 0, max = 1),
                Cardinality(intArrayOf(1, 2, 5).map { Lit.make(it, true) }.toIntArray(), min = 0, max = 1),
            ),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(6))).build(session)
        val primal = DoubleArray(r.model.n) { if (r.colVarId[it] < 3) 0.4 else 0.2 }

        val cut = CliqueCutSeparator().separate(CutContext(p, r, primal, session)).single()

        assertEquals(setOf(0, 1, 2), cliqueVars(r, cut))
    }

    @Test
    fun `separator should keep a violated subset within the portable proof allowance`() {
        val p = Problem(
            numBoolVars = 4,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(excl(0, 1), excl(0, 2), excl(0, 3), excl(1, 2), excl(1, 3), excl(2, 3)),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(4))).build(session)
        val limits = CutMappingLimits(terms = 16)

        val cuts = CliqueCutSeparator(limits.terms).separate(CutContext(p, r, DoubleArray(r.model.n) { 0.5 }, session))

        assertTrue(cuts.isNotEmpty())
        assertTrue(cuts.all { it.cols.size == 3 && SourceCut.fromCut(it, r, limits).orNull() != null })
    }

    @Test
    fun `separator should stop when charged work exhausts the containing allowance`() {
        val p = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(excl(0, 1), excl(0, 2), excl(1, 2)),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(3))).build(session)
        var charged = 0L
        val context = CutContext(
            p, r, DoubleArray(r.model.n) { 0.5 }, session,
            ExecutionControl { charged > 0L }, onWork = { charged += it },
        )

        val cuts = CliqueCutSeparator().separate(context)

        assertTrue(charged > 0L)
        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `separator should use lower pseudo Boolean rows as signed conflicts`() {
        val x = Lit.make(0, true)
        val y = Lit.make(1, true)
        val z = Lit.make(2, true)
        val p = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                PseudoBoolean(longArrayOf(-1, 1), intArrayOf(x, y), PbOp.GE, 0),
                PseudoBoolean(longArrayOf(-1, -1), intArrayOf(x, z), PbOp.GE, -1),
                PseudoBoolean(longArrayOf(1, -1), intArrayOf(y, z), PbOp.GE, 0),
            ),
        )
        val session = PropagationSession(p)
        val r = CpToLpRelaxation(p, LinearObjective(boolWeights = LongArray(3))).build(session)

        val cut = CliqueCutSeparator().separate(CutContext(p, r, DoubleArray(r.model.n) { 0.5 }, session)).single()

        assertEquals(0L, cut.rhs)
        assertEquals(
            mapOf(0 to 1L, 1 to -1L, 2 to 1L),
            cut.cols.indices.associate { r.colVarId[cut.cols[it]] to cut.coeffs[it] },
        )
    }
}
