package com.eignex.klause.solver.execution

import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryResource
import com.eignex.klause.solver.open.PolynomialTheoryStats

/** Native arithmetic counters that a run reports beside its [NativeEvidence.Open] payload. */
sealed interface RouteWork {
    /** Counters of a polynomial or nonlinear integer satisfaction run. */
    class Polynomial internal constructor(
        /** Native polynomial counters, excluding source parsing and frontend publication. */
        val stats: PolynomialTheoryStats,
        /** Representation resource on an incomplete resource-limited result, otherwise null. */
        val resource: PolynomialTheoryResource?,
        /** Native owner when the exact source's arithmetic work extends beyond polynomial steps. */
        val nativeWorkScope: String?,
        /** Required representation decline reported by that native owner, otherwise null. */
        val nativeResource: String?,
    ) : RouteWork

    /** Counters of a run over real function constraints. */
    class Transcendental internal constructor(
        /** Cumulative native arithmetic steps, separate from strategy decisions and moves. */
        val workSpent: Long,
        /** Whether a required arithmetic representation exceeded its configured capacity. */
        val representationDeclined: Boolean,
    ) : RouteWork
}

internal val PolynomialTheoryExecution.routeWork: RouteWork
    get() = RouteWork.Polynomial(stats, resource, nativeWorkScope, nativeResource)
