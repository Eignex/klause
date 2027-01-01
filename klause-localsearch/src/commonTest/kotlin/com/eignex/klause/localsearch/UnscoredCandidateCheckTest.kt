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
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.CpRootBakeSupport
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.withPropagation
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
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
        val check = UnscoredCandidateCheck(propagationOnlyProduct(), pointChecker = CpRootBakeSupport)

        assertIs<Completion.Refuted>(check.decide(2, 3, 5))
        assertIs<Completion.Witness>(check.decide(2, 3, 6))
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

    @Test
    fun `standalone GaussianXor check should enforce assumptions and sample dimensions`() {
        val row = Xor(intArrayOf(Lit.make(0, true), Lit.make(1, true)), 1)
        val problem = boolProblem(2, GaussianXor(listOf(row)))
        val check = UnscoredCandidateCheck(problem)
        val valid = Sample(booleanArrayOf(true, false), longArrayOf())

        assertIs<Completion.Witness>(check.check(valid, Assumptions.None, ExecutionControl.Never))
        assertIs<Completion.Refuted>(
            check.check(valid, Assumptions(bools = mapOf(0 to false)), ExecutionControl.Never),
        )
        assertIs<Completion.Refuted>(
            check.check(Sample(booleanArrayOf(true), longArrayOf()), Assumptions.None, ExecutionControl.Never),
        )
    }

    @Test
    fun `open model with propagation and scoring providers should decide custom propagator`() {
        val problem = propagationOnlyProduct()
        val providers = FactorProjectionProviders.Empty
            .withPropagation(BuiltInPropagationProjectionProvider)
            .withScoring(BuiltInScoringProjectionProvider)
        val prepared = providers.prepare(problem)

        assertEquals(ScoringCapability.INERT, prepared.capabilities(0).scoring)
        val check = UnscoredCandidateCheck(problem, prepared)
        assertIs<Completion.Refuted>(check.decide(2, 3, 5))
        assertIs<Completion.Witness>(check.decide(2, 3, 6))
    }

    @Test
    fun `baked problem without root baker should preserve root deductions under assumptions`() {
        val root = PropagationResult.Implied(bools = mapOf(0 to true))
        val baked = BakedProblem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = emptyArray(),
            trustedRootDeductions = root,
            rootBaker = null,
        )
        val model = LocalSearchModel.of(baked)

        val merged = model.pinsUnder(Assumptions(bools = mapOf(1 to false)))
        assertEquals(true, merged?.boolValueOrNull(0))
        assertEquals(false, merged?.boolValueOrNull(1))
        assertNull(model.pinsUnder(Assumptions(bools = mapOf(0 to false))))

        val boundRoot = PropagationResult.Implied.EMPTY.withMin(0, 5L)
        val boundBaked = BakedProblem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 10)),
            factors = emptyArray(),
            trustedRootDeductions = boundRoot,
            rootBaker = null,
        )
        assertNull(LocalSearchModel.of(boundBaked).pinsUnder(Assumptions(ints = mapOf(0 to 2L))))
    }
}
