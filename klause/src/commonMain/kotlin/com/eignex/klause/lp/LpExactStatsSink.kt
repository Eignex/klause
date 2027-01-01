package com.eignex.klause.lp

import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpPhaseMetrics
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolveObserver
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.stats.LpBasisVerificationStats
import com.eignex.klause.stats.LpContinuationStats
import com.eignex.klause.stats.LpPhaseStats
import com.eignex.klause.stats.LpRoute

internal fun ExactContinuationMetrics.toStats() = LpContinuationStats(
    calls = 1, eligible = if (eligible) 1 else 0, successes = if (success) 1 else 0,
    builds = builds.toLong(), imports = imports.toLong(), pivots = pivots.toLong(), repairs = repairs.toLong(),
    restarts = restarts.toLong(), resumes = if (resumed) 1 else 0, invalidations = if (invalidated) 1 else 0,
    checks = checks.toLong(), work = workByPhase.mapKeys { it.key.name },
    allocation = allocationByPhase.mapKeys { it.key.name },
    declines = decline?.let { mapOf("${phase.name}_${it.name}" to 1L) } ?: emptyMap(), elapsedNs = elapsedNs,
)

internal fun LpStatsSink.certificationObserver(route: LpRoute = LpRoute.NODE): LpCertificationObserver {
    val effective = effectiveRoute(route)
    val base: LpSolveObserver = solveObserver(route)
    return object : LpCertificationObserver {
        override fun observePhase(metrics: LpPhaseMetrics) = base.observePhase(metrics)
        override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) =
            base.observe(certifier, success, cost)
        override fun observeExactInput(accepted: Boolean) = base.observeExactInput(accepted)
        override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = base.observeSolve(metrics, component)
        override fun observeDualLeavingPricing(metrics: LpSolveMetrics) = base.observeDualLeavingPricing(metrics)
        override fun observeSolveProgress(metrics: LpSolveMetrics, component: Boolean, finished: Boolean) =
            base.observeSolveProgress(metrics, component, finished)

        override fun observeContinuation(metrics: ExactContinuationMetrics) {
            recordContinuation(metrics.toStats())
            for ((phase, work) in metrics.workByPhase) {
                recordSharedCutPhase(
                    "CONTINUATION_${phase.name}",
                    LpPhaseStats(
                        calls = 1L,
                        work = work,
                        outcomes = mapOf(
                            (metrics.decline?.name ?: "COMPLETED") to 1L,
                            "ALLOCATION" to (metrics.allocationByPhase[phase] ?: 0L),
                        ),
                    ),
                )
            }
        }

        override fun observeBasisVerification(metrics: ExactBasisMetrics) {
            for (operation in metrics.operations) {
                recordSharedCutPhase(
                    "BASIS_${operation.phase.name}",
                    LpPhaseStats(
                        calls = 1L,
                        work = operation.work,
                        outcomes = mapOf(
                            (metrics.decline?.name ?: "COMPLETED") to 1L,
                            "ALLOCATION" to operation.allocation,
                        ),
                    ),
                )
            }
            recordBasisVerification(
                LpBasisVerificationStats(
                    calls = 1L, eligible = if (metrics.eligible) 1L else 0L,
                    factoryCalls = metrics.factoryCalls.toLong(), builds = metrics.builds.toLong(),
                    reuse = metrics.reuse.toLong(), solves = metrics.solves.toLong(),
                    restarts = metrics.restarts.toLong(), checks = metrics.verificationChecks.toLong(),
                    work = metrics.operations.associate { it.phase.name to it.work },
                    allocation = metrics.operations.associate { it.phase.name to it.allocation },
                    declines = metrics.decline?.let { mapOf(it.name to 1L) } ?: emptyMap(),
                    terminalDeclines = metrics.decline?.let {
                        mapOf("${metrics.phase.name}_${it.name}" to 1L)
                    } ?: emptyMap(),
                    routes = mapOf(effective.name to 1L),
                ),
            )
        }
    }
}
