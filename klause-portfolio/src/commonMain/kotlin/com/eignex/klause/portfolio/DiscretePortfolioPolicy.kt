package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile

@InternalKlauseApi
fun finiteProblemProfile(
    problem: BakedProblem,
    optimizing: Boolean,
    weighted: WeightedClauseSource?,
): ProblemProfile {
    val profile = problemProfileOf(problem, optimizing)
    // A soft-only WCNF has clausal structure even though its hard model is empty.
    val softOnly = problem.numFactors == 0 && (weighted?.numSoftClauses ?: 0) > 0
    return if (softOnly) profile.copy(problemClass = ProblemClass.Sat) else profile
}

@InternalKlauseApi
val PortfolioScenario.customArms: Boolean
    get() = btPool != null || lsPool != null || btEdit != null || annotationArm != null

@InternalKlauseApi
fun booleanIncumbentShares(workers: List<PortfolioWorker>): DoubleArray {
    if (workers.none { it.auxiliaryProof }) return DoubleArray(0)
    val complete = workers.indices.filter {
        workers[it].family == ArmFamily.Backtrack && !workers[it].auxiliaryProof &&
            !workers[it].improvementOnly && !workers[it].standbyForLp
    }
    if (complete.isEmpty()) return DoubleArray(0)
    val families = workers.map { it.family }.distinct().size
    val share = 1.0 / families / complete.size
    return DoubleArray(workers.size).also { shares -> complete.forEach { shares[it] = share } }
}

@InternalKlauseApi
fun clausalProofShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    arms: List<BacktrackArm?>,
): DoubleArray {
    if (scenario.kind != Kind.CSP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass != ProblemClass.Sat || scenario.customArms
    ) {
        return DoubleArray(0)
    }
    // A refutation supplies no incumbent progress, so family rewards cannot identify its approaching proof.
    return soloShare(arms.size, arms.indexOf(BacktrackArm.ClausalBalanced), 0.98)
}

@InternalKlauseApi
fun maxSatCoreShares(
    scenario: PortfolioScenario,
    profile: ProblemProfile,
    workers: List<PortfolioWorker>,
): DoubleArray {
    if (scenario.cores != 1 || scenario.kind != Kind.COP || scenario.engine != EngineMix.MIXED ||
        profile.problemClass != ProblemClass.Sat || scenario.customArms
    ) {
        return DoubleArray(0)
    }
    val core = workers.indexOfFirst {
        it.label == "bt/core-guided" && !it.auxiliaryProof && !it.improvementOnly
    }
    return soloShare(workers.size, core, MAXSAT_CORE_SHARE)
}

private fun soloShare(size: Int, arm: Int, share: Double): DoubleArray =
    if (arm < 0) DoubleArray(0) else DoubleArray(size).also { it[arm] = share }
