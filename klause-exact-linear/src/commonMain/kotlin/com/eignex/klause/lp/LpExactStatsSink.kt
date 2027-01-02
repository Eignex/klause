package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpSolveObserver
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.simplex.exact.ExactPhaseWork
import com.eignex.klause.stats.LpBasisVerificationStats
import com.eignex.klause.stats.LpContinuationStats
import com.eignex.klause.stats.LpPhaseStats
import com.eignex.klause.stats.LpRoute

internal fun ExactContinuationMetrics.toStats() = LpContinuationStats(
    calls = 1, eligible = if (eligible) 1 else 0, successes = if (success) 1 else 0,
    builds = builds.toLong(), imports = imports.toLong(), pivots = pivots.toLong(), repairs = repairs.toLong(),
    restarts = restarts.toLong(), resumes = if (resumed) 1 else 0, invalidations = if (invalidated) 1 else 0,
    checks = checks.toLong(), work = operations.associate { it.phase.name to it.work },
    allocation = operations.associate { it.phase.name to it.allocation },
    declines = decline?.let { mapOf("${phase.name}_${it.name}" to 1L) } ?: emptyMap(), elapsedNs = elapsedNs,
)

@InternalKlauseApi
fun LpStatsSink.certificationObserver(route: LpRoute = LpRoute.NODE): LpCertificationObserver {
    val effective = effectiveRoute(route)
    val base: LpSolveObserver = solveObserver(route)
    return object : LpCertificationObserver, LpSolveObserver by base {
        override fun observeContinuation(metrics: ExactContinuationMetrics) {
            recordContinuation(metrics.toStats())
            recordCosts("CONTINUATION", metrics.operations, metrics.decline?.name)
        }

        override fun observeBasisVerification(metrics: ExactBasisMetrics) {
            recordCosts("BASIS", metrics.operations, metrics.decline?.name)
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

        private fun recordCosts(prefix: String, operations: List<ExactPhaseWork<*>>, decline: String?) {
            for (operation in operations) {
                recordSharedCutPhase(
                    "${prefix}_${operation.phase.name}",
                    LpPhaseStats(
                        calls = 1L,
                        work = operation.work,
                        outcomes = mapOf((decline ?: "COMPLETED") to 1L, "ALLOCATION" to operation.allocation),
                    ),
                )
            }
        }
    }
}
