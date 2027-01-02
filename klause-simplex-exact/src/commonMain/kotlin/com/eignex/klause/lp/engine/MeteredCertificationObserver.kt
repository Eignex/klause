package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationMetrics

// Charges the work and allocation of metered proof steps. A solve's own work is read from its solver once it returns.
@InternalKlauseApi
class MeteredCertificationObserver(private val charge: (Long, Long) -> Unit) : LpCertificationObserver {
    override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
        if (cost is LpCertifierCost.Metered) charge(cost.work, cost.allocation)
    }

    override fun observeExactInput(accepted: Boolean) = Unit

    override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit

    override fun observeBasisVerification(metrics: ExactBasisMetrics) = charge(metrics.work, metrics.allocation)

    override fun observeContinuation(metrics: ExactContinuationMetrics) = charge(metrics.work, metrics.allocation)
}
