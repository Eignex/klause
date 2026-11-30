package com.eignex.klause.backtrack

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.util.numbers.BigFraction

internal class ControlledOrdinaryCutoff(
    private val condition: SourceCondition,
    private val bound: BigFraction,
    private val receive: Boolean,
    private val apply: Boolean,
) {
    var observation = "route=NoNode receipt=false eligible=false pruned=false"
        private set
    private var visited = false
    val awaitingCutoff: Boolean get() = !visited

    fun observe(
        session: PropagationSession, depth: Int, route: String, cutoff: BigFraction?, ordinaryPruned: Boolean,
    ): BigFraction? {
        if (visited) return null
        visited = cutoff != null || ordinaryPruned
        fun entails(coordinate: SourceCoordinate, endpoint: BigFraction, upper: Boolean): Boolean {
            if (coordinate.kind != SourceCoordinate.Kind.Integer || coordinate.id !in 0 until session.problem.numIntVars)
                return false
            val domain = session.intDomain(coordinate.id)
            return if (upper) BigFraction.ofLong(domain.max) <= endpoint else BigFraction.ofLong(domain.min) >= endpoint
        }
        val scope = condition.bools.isEmpty() && condition.integerRows.isEmpty() &&
            condition.lower.all { (coordinate, bound) -> entails(coordinate, bound, false) } &&
            condition.upper.all { (coordinate, bound) -> entails(coordinate, bound, true) }
        val eligible = scope && cutoff != null && cutoff <= bound && !ordinaryPruned
        val applied = eligible && apply
        observation = "depth=$depth route=$route cutoff=$cutoff scope=$scope ordinaryPruned=$ordinaryPruned " +
            "receipt=${receive && visited} eligible=${eligible && receive} pruned=$applied"
        return bound.takeIf { applied }
    }
}
