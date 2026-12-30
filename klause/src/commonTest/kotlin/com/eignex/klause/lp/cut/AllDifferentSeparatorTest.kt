package com.eignex.klause.lp.cut

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.DomainView
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class AllDifferentSeparatorTest {

    private fun setup(
        domainMin: Int,
        domainMax: Int,
        n: Int,
        openAbove: Boolean = false,
    ): Triple<Problem, LpRelaxation, FloatLpResult> {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(domainMin.toLong(), domainMax.toLong()) },
            factors = arrayOf<Factor>(
                AllDifferent(IntArray(n) { it }),
            ),
            openIntHi = BooleanArray(n) { openAbove && it == 0 },
        )
        val session = PropagationSession(p)
        val obj = LinearObjective(intCoefficients = LongArray(n) { 1L })
        val relaxation = CpToLpRelaxation(p, obj).build(session)
        val solution = requireNotNull(RevisedSimplex(relaxation.model).solve())
        return Triple(p, relaxation, solution)
    }

    @Test
    fun `optional and excepted globals should not imply unconditional Hall cuts`() {
        val problem = Problem(1, 3, Array(3) { IntDomain(0, 2) }, arrayOf(
            AllDifferent(intArrayOf(0, 1, 2), presents = IntArray(3) { Lit.make(0, true) }),
            AllDifferent(intArrayOf(0, 1, 2), exceptSet = longArrayOf(0)),
        ))

        assertTrue(allDifferentGroups(problem).isEmpty())
    }

    @Test
    fun `unrepresentable distinct sums should leave the relaxation without Hall cuts`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(Long.MIN_VALUE, Long.MAX_VALUE) },
            arrayOf(AllDifferent(intArrayOf(0, 1, 2))))
        val session = PropagationSession(problem)
        val relaxation = CpToLpRelaxation(problem, null).build(session)

        val cuts = AllDifferentSeparator().separate(CutContext(
            problem, relaxation, DoubleArray(relaxation.model.n), session))

        assertTrue(cuts.isEmpty())
    }

    @Test
    fun `hall cut over an invented endpoint should not be global`() {
        val (open, openRelaxation, openSolution) = setup(0, 5, 3, openAbove = true)
        val openCut = AllDifferentSeparator()
            .separate(CutContext(open, openRelaxation, openSolution.primal, PropagationSession(open)))
            .first { it.rel == Relation.GE }
        assertTrue(!openCut.global)

        val (p, relaxation, solution) = setup(0, 5, 3)
        val cut = AllDifferentSeparator()
            .separate(CutContext(p, relaxation, solution.primal, PropagationSession(p)))
            .first { it.rel == Relation.GE }
        assertTrue(cut.global)
    }

    @Test
    fun `lower bound cut should respect a shifted domain`() {
        val (p, relaxation, solution) = setup(2, 7, 3)
        val cuts = AllDifferentSeparator().separate(CutContext(p, relaxation, solution.primal, PropagationSession(p)))
        assertEquals(9L, cuts.first { it.rel == Relation.GE }.rhs)
    }

    @Test
    fun `a self-inverse should feed the Hall cut once`() {
        val successors = intArrayOf(0, 1, 2)
        val p = intProblem(Array(3) { IntDomain(0, 4) }, Inverse(successors, successors))
        val relaxation = CpToLpRelaxation(p, LinearObjective(intCoefficients = LongArray(3) { 1L }))
            .build(PropagationSession(p))
        val solution = requireNotNull(RevisedSimplex(relaxation.model).solve())

        val geCut = AllDifferentSeparator().separate(CutContext(p, relaxation, solution.primal, PropagationSession(p)))
            .single { it.rel == Relation.GE }

        assertEquals(3L, geCut.rhs)
        assertEquals(3, geCut.cols.size)
        assertTrue(geCut.coeffs.all { it == 1L })
    }

    @Test
    fun `hall cut should separate directly over a domain view`() {
        val problem = intProblem(Array(3) { IntDomain(0, 5) }, AllDifferent(intArrayOf(0, 1, 2)))
        val narrowed = arrayOf(IntDomain(2, 5), IntDomain(2, 5), IntDomain(2, 5))
        val view = object : DomainView {
            override val problem: Problem = problem
            override val decisionLevel: Int = 1
            override fun intDomain(v: Int): IntDomain = narrowed[v]
            override fun boolValue(v: Int): Boolean? = null
        }
        val relaxation = CpToLpRelaxation(problem, LinearObjective(intCoefficients = LongArray(3) { 1L }))
            .build(view)
        val solution = requireNotNull(RevisedSimplex(relaxation.model).solve())

        val cut = AllDifferentSeparator().separate(CutContext(problem, relaxation, solution.primal, view))
            .single { it.rel == Relation.GE }

        assertEquals(9L, cut.rhs)
        assertTrue(!cut.global)
    }
}
