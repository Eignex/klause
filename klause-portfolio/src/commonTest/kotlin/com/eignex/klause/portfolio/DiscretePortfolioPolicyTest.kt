package com.eignex.klause.portfolio

import com.eignex.klause.result.SolveResult
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import kotlin.test.Test
import kotlin.test.assertContentEquals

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
}
