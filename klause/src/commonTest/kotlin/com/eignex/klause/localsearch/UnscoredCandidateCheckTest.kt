package com.eignex.klause.localsearch

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class UnscoredCandidateCheckTest {
    private fun propagationOnlyProduct(): Problem {
        val factor = object : Factor by Product(0, 1, 2), Propagator {
            override fun propagate(state: PropagationState, factorId: Int): Boolean {
                val domains = state.intDomains
                if (domains.any { !it.isFixed }) return true
                return domains[0].min * domains[1].min == domains[2].min
            }
        }
        return intProblem(Array(3) { IntDomain(0, 9) }, factor)
    }

    private fun UnscoredCandidateCheck.decide(vararg ints: Long): Completion =
        check(Sample(BooleanArray(0), ints), Assumptions.None, ExecutionControl.Never)

    @Test
    fun `full integer coordinates should decide a propagation only product`() {
        val check = UnscoredCandidateCheck(propagationOnlyProduct())

        assertIs<Completion.Refuted>(check.decide(2, 3, 5))
        assertIs<Completion.Witness>(check.decide(2, 3, 6))
    }

    @Test
    fun `a baked source should refute a violating candidate after accepting another`() {
        val check = UnscoredCandidateCheck(propagationOnlyProduct().bake())
        check.decide(2, 3, 6)

        val refuted = check.decide(2, 3, 5)
        val accepted = check.decide(1, 4, 4)

        assertIs<Completion.Refuted>(refuted)
        assertIs<Completion.Witness>(accepted)
    }

    @Test
    fun `a baked source should leave a value outside its declared domains to the factors`() {
        val check = UnscoredCandidateCheck(propagationOnlyProduct().bake())

        val decided = check.decide(10, 1, 10)

        assertIs<Completion.Witness>(decided)
    }

    @Test
    fun `contradictory GaussianXor and Xor must not return Sat from local search`() {
        val lits = intArrayOf(Lit.make(0, true), Lit.make(1, true))
        val problem = boolProblem(2, GaussianXor(listOf(Xor(lits, 1))), Xor(lits, 0))
        val params = LocalSearchParams(
            initialAssignment = Sample(booleanArrayOf(false, false), longArrayOf()),
            randomSeed = 0L,
            maxFlips = 1L,
        )

        val result = LocalSearchSolver(problem.bake()).solve(params)

        assertIs<SolveResult.Unknown>(result)
    }

    @Test
    fun `GaussianXor without enforcing peers should check every uncovered row`() {
        val rowA = Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), 1)
        val rowB = Xor(intArrayOf(Lit.make(1, true), Lit.make(2, true)), 1)
        val partial = boolProblem(3, GaussianXor(listOf(rowA, rowB)), rowA)
        val check = UnscoredCandidateCheck(partial.bake())

        assertTrue(check.required)
        val invalid = Sample(booleanArrayOf(true, false, false), longArrayOf())
        val valid = Sample(booleanArrayOf(true, false, true), longArrayOf())
        assertIs<Completion.Refuted>(check.check(invalid, Assumptions.None, ExecutionControl.Never))
        assertIs<Completion.Witness>(check.check(valid, Assumptions.None, ExecutionControl.Never))
    }

    @Test
    fun `GaussianXor with equivalent enforcing Xor peers should require no unscored check`() {
        val row = Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), 1)
        val equivalentPeer = Xor(intArrayOf(Lit.make(1, false), Lit.make(0, true)), 0)
        val problem = boolProblem(2, GaussianXor(listOf(row)), equivalentPeer)

        assertFalse(UnscoredCandidateCheck(problem.bake()).required)
    }
}
