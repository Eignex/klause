package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap

internal class LpChildCompletionOrder(
    private val charge: (Long) -> Unit,
    private val spent: () -> Long,
    private val decisionAt: (Int) -> SearchDecision?,
    private val observeRestart: ((String) -> Unit)? = null,
    private val liveOwner: () -> LpExactState? = { null },
) {
    class Scope(
        relaxation: LpRelaxation,
        state: LpExactState,
        val cutoff: Double,
    ) {
        private val model = state.baseModel
        private val rows = state.rows
        private val objectiveRevision = state.objectiveRevision
        private val objectiveConstant = relaxation.objectiveConstant
        private val variables = relaxation.colVarId
        private val booleans = relaxation.colIsBool

        fun matches(other: Scope, charge: (Long) -> Unit): Boolean {
            if (cutoff != other.cutoff || model !== other.model || rows !== other.rows ||
                objectiveRevision != other.objectiveRevision ||
                objectiveConstant != other.objectiveConstant
            ) return false
            if (variables !== other.variables) {
                charge(variables.size.toLong())
                if (!variables.contentEquals(other.variables)) return false
            }
            if (booleans !== other.booleans) {
                charge(booleans.size.toLong())
                if (!booleans.contentEquals(other.booleans)) return false
            }
            return true
        }

        fun matchesOwner(state: LpExactState): Boolean =
            model === state.baseModel && rows === state.rows && objectiveRevision == state.objectiveRevision
    }

    private class Frame(
        val lower: SearchDecision.IntAtMost,
        val upper: SearchDecision.IntAtLeast,
        val depth: Int,
        val stamp: Int,
        val scope: Scope,
        val startWork: Long,
    ) {
        var lowerWork = -1L
        var upperWork = -1L
        var visit: Visit? = null
        var restartOpportunity = false
        var linearOpportunity = false
        var upperLinear = false
        var comparison: WorkComparison? = null
    }

    private class Visit(val upper: Boolean, val decision: SearchDecision, val startWork: Long) {
        var compatible = false
        var linearPruned = false
    }

    private class Sample(frame: Frame, val endWork: Long) {
        val variable = frame.lower.variable
        val split = frame.lower.upper
        val stamp = frame.stamp
        val scope = frame.scope
        val startWork = frame.startWork
        val lowerWork = frame.lowerWork
        val upperWork = frame.upperWork
        val upperLinear = frame.upperLinear
    }

    private class History(var latest: Sample, var previous: Sample? = null)

    private class WorkComparison(val previous: Sample, val latest: Sample)

    private class RestartSample(val pair: Sample, val epoch: Int)

    private class RestartEvidence {
        private val retained = arrayOfNulls<RestartSample>(MAX_AGE + 1)
        private var epoch = 0

        fun restart() {
            epoch++
        }

        fun clear() {
            retained.fill(null)
            epoch = 0
        }

        fun forget(variable: Int) {
            for (index in retained.indices) {
                if (retained[index]?.pair?.variable == variable) retained[index] = null
            }
        }

        fun save(sample: Sample) {
            retained[sample.stamp.mod(retained.size)] = RestartSample(sample, epoch)
        }

        fun wouldReorder(frame: Frame): Boolean {
            if (epoch == 0) return false
            var latest: RestartSample? = null
            for (age in 1..minOf(frame.stamp, MAX_AGE)) {
                val stamp = frame.stamp - age
                val entry = retained[stamp.mod(retained.size)] ?: continue
                val earlier = entry.pair
                if (earlier.stamp != stamp || earlier.variable != frame.lower.variable) continue
                val recent = latest
                if (recent == null) {
                    latest = entry
                    continue
                }
                val later = recent.pair
                return (entry.epoch != epoch || recent.epoch != epoch) &&
                    earlier.split == frame.lower.upper && later.split == earlier.split &&
                    earlier.endWork <= later.startWork && later.endWork <= frame.startWork &&
                    frame.scope.matches(earlier.scope) {} && frame.scope.matches(later.scope) {} &&
                    maxOf(earlier.upperWork, later.upperWork) < minOf(earlier.lowerWork, later.lowerWork)
            }
            return false
        }
    }

    private val active = ArrayList<Frame>()
    private val samples = MutableIntObjectMap<History>()
    private val expiry = arrayOfNulls<Sample>(MAX_AGE + 1)
    private val restartEvidence = observeRestart?.let { RestartEvidence() }
    private var currentStamp = 0
    private var querying: Frame? = null
    val needsChildPoint: Boolean get() = querying?.visit?.compatible == false

    fun owns(state: LpExactState): Boolean {
        val owner = liveOwner() ?: return false
        return state.baseModel === owner.baseModel && state.rows === owner.rows
    }

    fun advance(stamp: Int) {
        // A live scalar point can start one split. Its slot expires when the next point reuses it.
        if (stamp < currentStamp) reset()
        evict(stamp.mod(expiry.size))
        currentStamp = stamp
    }

    fun observe(
        lower: SearchDecision.IntAtMost,
        upper: SearchDecision.IntAtLeast,
        depth: Int,
        stamp: Int,
        scope: Scope,
    ): Boolean {
        charge(5L)
        reportAbandonedVisits("REPLACED", depth)
        discardFrom(depth)
        val frame = Frame(lower, upper, depth, stamp, scope, spent())
        active.add(frame)
        val recommends = recommendsUpper(frame)
        frame.restartOpportunity = !recommends && restartEvidence?.wouldReorder(frame) == true
        return recommends
    }

    private fun recommendsUpper(frame: Frame): Boolean {
        val history = samples[frame.lower.variable] ?: return false
        val previous = history.previous ?: return false
        val latest = history.latest
        charge(8L)
        if (latest.split != frame.lower.upper || previous.split != frame.lower.upper ||
            !frame.scope.matches(latest.scope, charge) || !frame.scope.matches(previous.scope, charge)
        ) return false
        reportVisit("TWO_COMPATIBLE_PAIRS")
        frame.comparison = WorkComparison(previous, latest)
        val recommends = maxOf(latest.upperWork, previous.upperWork) < minOf(latest.lowerWork, previous.lowerWork)
        frame.linearOpportunity = recommends && (latest.upperLinear || previous.upperLinear)
        return recommends
    }

    fun commit(decision: SearchDecision, depth: Int, cancelled: ExecutionControl = ExecutionControl.Never) {
        val frame = active.lastOrNull()?.takeIf { it.depth == depth && it.visit == null } ?: return
        val upper = when {
            decision === frame.lower -> false
            decision === frame.upper -> true
            else -> {
                if (decision == frame.lower || decision == frame.upper) reportVisit("EQUAL_DECISION_REPLACED")
                return
            }
        }
        charge(4L)
        if ((if (upper) frame.upperWork else frame.lowerWork) >= 0L) {
            discardFrom(depth)
            return
        }
        val trail = decisionAt(depth) ?: return
        frame.visit = Visit(upper, trail, spent())
        reportVisit(if (upper) "UPPER_COMMIT" else "LOWER_COMMIT")
        if (!upper && frame.comparison != null && !cancelled() &&
            liveOwner()?.let(frame.scope::matchesOwner) == true
        ) {
            reportWorkComparison(frame, checkNotNull(frame.comparison))
            if (frame.linearOpportunity) {
                reportVisit("LINEAR_SUPPORTED_COMMIT")
                reportVisit("LINEAR_SPLIT_${frame.lower.variable}_${frame.lower.upper}")
            }
        }
        if (!upper && frame.restartOpportunity) {
            observeRestart?.invoke("PASSIVE_COMPLETION_RESTART_ONLY_COMMIT")
            observeRestart?.invoke("PASSIVE_COMPLETION_RESTART_SPLIT_${frame.lower.variable}_${frame.lower.upper}")
        }
    }

    private fun reportWorkComparison(frame: Frame, comparison: WorkComparison) {
        val previous = comparison.previous
        val latest = comparison.latest
        val split = "${frame.lower.variable}_${frame.lower.upper}"
        val work = "${previous.lowerWork}_${previous.upperWork}_${latest.lowerWork}_${latest.upperWork}"
        reportVisit("WORK_FRAME_${split}_$work")
    }

    fun beginNode(depth: Int, cutoff: Double) {
        if (active.lastOrNull()?.let { it.scope.cutoff != cutoff } == true) {
            reportAbandonedVisits("CUTOFF", 0)
            discardFrom(0)
        }
        querying = active.lastOrNull()?.takeIf { it.depth == depth && it.visit != null }
    }

    fun recordObjective(scope: Scope) {
        val frame = querying ?: return
        val visit = frame.visit ?: return
        if (!visit.compatible) {
            charge(3L)
            if (decisionAt(frame.depth) === visit.decision && frame.scope.matches(scope, charge)) {
                visit.compatible = true
                reportVisit("CHILD_ATTESTED")
            } else {
                reportVisit("CHILD_ATTESTATION_MISMATCH")
                discardFrom(frame.depth)
            }
        }
    }

    fun recordLinearPrune() {
        reportVisit("ORDINARY_LINEAR_PRUNE")
        val frame = querying ?: return
        val visit = frame.visit ?: return
        reportVisit("LINEAR_PRUNE_ON_TRACKED_VISIT")
        if (visit.compatible || decisionAt(frame.depth) !== visit.decision ||
            liveOwner()?.let(frame.scope::matchesOwner) != true
        ) return
        visit.compatible = true
        visit.linearPruned = true
        reportVisit("IMMEDIATE_LINEAR_PRUNE")
    }

    fun retract(level: Int, chronological: Boolean) {
        querying = null
        if (!chronological) {
            reportAbandonedVisits("NONCHRONOLOGICAL", level + 1)
            discardFrom(level + 1)
            return
        }
        reportAbandonedVisits("ANCESTOR_RETRACTION", level + 2)
        discardFrom(level + 2)
        val frame = active.lastOrNull()?.takeIf { it.depth == level + 1 } ?: return
        val visit = frame.visit ?: return
        charge(6L)
        val work = spent() - visit.startWork
        if (!visit.compatible || work <= 0L || decisionAt(frame.depth) !== visit.decision) {
            val outcome = when {
                !visit.compatible -> "CHRONOLOGICAL_UNATTESTED"
                work <= 0L -> "CHRONOLOGICAL_NO_WORK"
                else -> "CHRONOLOGICAL_TRAIL_CHANGED"
            }
            reportVisit(outcome)
            discardFrom(frame.depth)
            return
        }
        reportVisit(if (visit.upper) "CHRONOLOGICAL_UPPER" else "CHRONOLOGICAL_LOWER")
        if (visit.upper) {
            frame.upperWork = work
            frame.upperLinear = visit.linearPruned
        } else {
            frame.lowerWork = work
        }
        frame.visit = null
        if (frame.lowerWork >= 0L && frame.upperWork >= 0L) {
            save(frame)
            discardFrom(frame.depth)
        }
    }

    fun newSlice() {
        reportAbandonedVisits("SLICE", 0)
        discardFrom(0)
    }

    fun reset(atRestart: Boolean = false) {
        reportAbandonedVisits(if (atRestart) "RESTART" else "RESET", 0)
        discardFrom(0)
        if (samples.size > 0) {
            charge(samples.size.toLong())
            if (atRestart) observeRestart?.invoke("PASSIVE_COMPLETION_RESTART_WITH_SAMPLE")
        }
        samples.clear()
        expiry.fill(null)
        if (atRestart) restartEvidence?.restart() else restartEvidence?.clear()
    }

    private fun save(frame: Frame) {
        charge(5L)
        if (currentStamp - frame.stamp !in 0..MAX_AGE) {
            samples.remove(frame.lower.variable)
            restartEvidence?.forget(frame.lower.variable)
            return
        }
        val slot = frame.stamp.mod(expiry.size)
        evict(slot)
        val history = samples[frame.lower.variable]
        val current = Sample(frame, spent())
        expiry[slot] = current
        restartEvidence?.save(current)
        observeRestart?.invoke("PASSIVE_COMPLETION_DIAGNOSTIC_PAIR")
        if (current.upperLinear) reportVisit("PAIR_WITH_LINEAR_UPPER")
        if (history == null) {
            samples.put(frame.lower.variable, History(current))
            return
        }
        val latest = history.latest
        history.previous = latest.takeIf {
            it.endWork <= frame.startWork && it.stamp < frame.stamp && it.split == frame.lower.upper &&
                frame.scope.matches(it.scope, charge)
        }
        history.latest = current
    }

    private fun evict(slot: Int) {
        val expired = expiry[slot] ?: return
        charge(1L)
        expiry[slot] = null
        val history = samples[expired.variable] ?: return
        if (history.latest === expired) samples.remove(expired.variable)
        else if (history.previous === expired) history.previous = null
    }

    private fun reportVisit(event: String) {
        observeRestart?.invoke("PASSIVE_COMPLETION_CENSUS_$event")
    }

    private fun reportAbandonedVisits(reason: String, fromDepth: Int) {
        val observer = observeRestart ?: return
        for (index in active.lastIndex downTo 0) {
            val frame = active[index]
            if (frame.depth < fromDepth) break
            if (frame.visit != null || frame.lowerWork >= 0L || frame.upperWork >= 0L) {
                observer("PASSIVE_COMPLETION_CENSUS_ABANDON_$reason")
            }
        }
    }

    private fun discardFrom(depth: Int) {
        if ((active.lastOrNull()?.depth ?: -1) < depth) return
        querying = null
        do {
            charge(1L)
            active.removeAt(active.lastIndex)
        } while ((active.lastOrNull()?.depth ?: -1) >= depth)
    }

    private companion object {
        const val MAX_AGE = 256
    }
}
