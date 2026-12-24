package com.eignex.klause.localsearch

import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange

// The exchange's verifier and strict-improvement test decide what becomes an incumbent, never the engine's own best.
// Importing is off under assumption pins a foreign assignment may violate; publishing is not, since zero violation
// means every factor holds. Imports are re-scored by evaluate because the caller's objective view need not agree
// numerically with the publisher's. Single-threaded: it remembers the last version imported.
internal class PooledIncumbents(
    private val exchange: IncumbentExchange<Sample, Double>?,
    private val importEnabled: Boolean,
    private val evaluate: (Sample) -> Double,
    private val timing: LocalSearchPhaseTimer? = null,
    private val extend: ((Sample) -> Sample?)? = null,
    private val project: ((Sample) -> Sample?)? = null,
) {
    private var seenVersion = 0L

    fun publish(sample: Sample, objective: Double) {
        val target = exchange ?: return
        timing.inPhase("publication") {
            val offered = if (extend != null) {
                if (target.current()?.let { objective >= it.objective } == true) return@inPhase
                extend.invoke(sample) ?: return@inPhase
            } else sample
            target.offer(offered, objective)
        }
    }

    // Reads the exchange at most once per call.
    fun poll(currentBest: Double): Adoption? {
        if (!importEnabled) return null
        val fresh = exchange?.current() ?: return null
        if (fresh.version <= seenVersion) return null
        val sample = if (project != null) project.invoke(fresh.assignment) ?: return null else fresh.assignment
        seenVersion = fresh.version
        val objective = evaluate(sample)
        return if (objective < currentBest) Adoption(sample, objective) else null
    }

    data class Adoption(val sample: Sample, val objective: Double)
}
