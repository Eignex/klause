package com.eignex.klause.portfolio

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs

class DiscretePortfolioPolicyTest {
    private val satProfile = ProblemProfile(ProblemClass.Sat, optimizing = false, wide = false, scheduling = false)
    private val maxSatProfile = satProfile.copy(optimizing = true)

    @Test
    fun `clausal CSP policy should reserve refutation share on balanced clausal arm`() {
        val scenario = PortfolioScenario.sequential(Kind.CSP, EngineMix.MIXED)
        val arms = listOf(BacktrackArm.SatOptimized, BacktrackArm.ClausalBalanced)

        val shares = clausalProofShares(scenario, satProfile, arms)

        assertContentEquals(doubleArrayOf(0.0, 0.98), shares)
    }

    @Test
    fun `single core MaxSAT policy should reserve core-guided share`() {
        val scenario = PortfolioScenario.sequential(Kind.COP, EngineMix.MIXED)
        val workers = listOf(
            PortfolioWorker.ofSolve("bt/clausal-balanced", 0) { _, _ -> SolveResult.Unsat() },
            PortfolioWorker.ofSolve("bt/core-guided", 1) { _, _ -> SolveResult.Unsat() },
        )

        val shares = maxSatCoreShares(scenario, maxSatProfile, workers)

        assertContentEquals(doubleArrayOf(0.0, MAXSAT_CORE_SHARE), shares)
    }

    @Test
    fun `boolean incumbent policy should reserve balanced share across complete backtrack workers`() {
        val workers = listOf(
            PortfolioWorker.ofSolve("bt/main", 0) { _, _ -> SolveResult.Unsat() },
            PortfolioWorker.ofSolve("bt/aux", 1) { _, _ -> SolveResult.Unsat() }.also { it.auxiliaryProof = true },
            PortfolioWorker.ofSolve("ls/main", 2, countsInstructions = true) { _, _ -> SolveResult.Unsat() },
        )

        val shares = booleanIncumbentShares(workers)

        assertContentEquals(doubleArrayOf(0.5, 0.0, 0.0), shares)
    }

    @Test
    fun `discrete portfolio builder should solve with default none relaxation`() {
        val problem = boolProblem(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))).bake()
        val scenario = PortfolioScenario.sequential(Kind.CSP, EngineMix.MIXED, arms = 2)

        val workers = PortfolioBuilder.build(problem, scenario)
        val result = Portfolio.thompson(workers).use { it.solve() }

        assertEquals(PortfolioRelaxationSupport.None, scenario.relaxation)
        assertIs<SolveResult.Sat>(result)
    }

    @Test
    fun `native witness verifier should require a native witness certificate`() {
        val source = boolProblem(1, Clause(intArrayOf(Lit.make(0, true))))
        val identity = ModelIdentity.of(source)
        val binding = EngineInvocation(source.testPlanView(), identity)
        val verifier = nativeWitnessVerifier(binding, ExecutionControl.Never)
        val sample = Sample(booleanArrayOf(true), LongArray(0))

        assertIs<Verification.Indeterminate>(verifier.verify(Candidate(sample, null)))

        sample.witnessCertificate =
            EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, sample, null))
        assertIs<Verification.Accepted<*, *>>(verifier.verify(Candidate(sample, null)))
    }
}
