package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.collections.MutableIntObjectMap

internal class LpChildCompletionOrder(
    private val charge: (Long) -> Unit,
    private val spent: () -> Long,
    private val decisionAt: (Int) -> SearchDecision?,
    private val trace: (String) -> Unit = {},
) {
    class Scope(
        relaxation: LpRelaxation,
        state: LpExactState,
        val cutoff: Double,
    ) {
        private val model = state.baseModel
        private val rows = state.rows
        private val objectiveConstant = relaxation.objectiveConstant
        private val variables = relaxation.colVarId
        private val booleans = relaxation.colIsBool

        fun matches(other: Scope, charge: (Long) -> Unit): Boolean {
            if (cutoff != other.cutoff || model !== other.model || rows !== other.rows ||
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
    }

    private class Visit(val upper: Boolean, val decision: SearchDecision, val startWork: Long) {
        var compatible = false
    }

    private class Sample(frame: Frame, val endWork: Long) {
        val variable = frame.lower.variable
        val split = frame.lower.upper
        val stamp = frame.stamp
        val scope = frame.scope
        val lowerWork = frame.lowerWork
        val upperWork = frame.upperWork
    }

    private class History(var latest: Sample, var previous: Sample? = null)

    private class CensoredLower(val depth: Int, val upper: SearchDecision.IntAtLeast) {
        var upperTrail: SearchDecision? = null
    }

    private val active = ArrayList<Frame>()
    private val samples = MutableIntObjectMap<History>()
    private val expiry = arrayOfNulls<Sample>(MAX_AGE + 1)
    private val censoredLower = ArrayList<CensoredLower>()
    private var partitionRecords = 0
    private var currentStamp = 0
    private var querying: Frame? = null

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
        discardCensoredFrom(depth)
        if (partitionRecords < 64) {
            partitionRecords++
            trace("COMPLETION_LIVE_PARTITION_${lower.variable}_${lower.upper}_${scope.cutoff.toBits()}")
        } else trace("COMPLETION_PARTITIONS_TRUNCATED")
        charge(5L)
        discardFrom(depth)
        active.add(Frame(lower, upper, depth, stamp, scope, spent()))
        val history = samples[lower.variable] ?: return false.also { trace("COMPLETION_NO_SAMPLE") }
        val previous = history.previous ?: return false.also { trace("COMPLETION_ONE_SAMPLE") }
        val latest = history.latest
        charge(8L)
        if (latest.split != lower.upper || previous.split != lower.upper ||
            !scope.matches(latest.scope, charge) || !scope.matches(previous.scope, charge)
        ) return false.also { trace("COMPLETION_HISTORY_MISMATCH") }
        val upperSeparated = maxOf(latest.upperWork, previous.upperWork) < minOf(latest.lowerWork, previous.lowerWork)
        trace(when {
            upperSeparated -> "COMPLETION_UPPER_SEPARATED"
            maxOf(latest.lowerWork, previous.lowerWork) < minOf(latest.upperWork, previous.upperWork) ->
                "COMPLETION_LOWER_SEPARATED"
            else -> "COMPLETION_WORK_OVERLAP"
        })
        return upperSeparated
    }

    fun commit(decision: SearchDecision, depth: Int) {
        val shadow = censoredLower.lastOrNull()?.takeIf { it.depth == depth }
        if (shadow != null && decision === shadow.upper) {
            shadow.upperTrail = decisionAt(depth)
            if (shadow.upperTrail != null) trace("COMPLETION_CENSORED_UPPER_COMMITTED")
        }
        val frame = active.lastOrNull()?.takeIf { it.depth == depth && it.visit == null } ?: return
        val upper = when {
            decision === frame.lower -> false
            decision === frame.upper -> true
            else -> return
        }
        charge(4L)
        if ((if (upper) frame.upperWork else frame.lowerWork) >= 0L) {
            discardFrom(depth)
            return
        }
        val trail = decisionAt(depth) ?: return
        frame.visit = Visit(upper, trail, spent())
        trace(if (upper) "COMPLETION_UPPER_COMMITTED" else "COMPLETION_LOWER_COMMITTED")
    }

    fun beginNode(depth: Int, cutoff: Double) {
        if (active.lastOrNull()?.let { it.scope.cutoff != cutoff } == true) {
            trace("COMPLETION_CUTOFF_CENSORED")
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
                trace("COMPLETION_CHILD_SCOPE_CONFIRMED")
            } else {
                trace("COMPLETION_CHILD_SCOPE_DECLINED")
                discardFrom(frame.depth)
            }
        }
    }

    fun retract(level: Int, chronological: Boolean) {
        querying = null
        if (!chronological) {
            discardCensoredFrom(level + 1)
            if ((active.lastOrNull()?.depth ?: -1) > level) trace("COMPLETION_NONCHRONOLOGICAL_CENSORED")
            discardFrom(level + 1)
            return
        }
        discardCensoredFrom(level + 2)
        val shadow = censoredLower.lastOrNull()?.takeIf { it.depth == level + 1 }
        val shadowTrail = shadow?.upperTrail
        if (shadow != null && shadowTrail != null) {
            if (decisionAt(shadow.depth) === shadowTrail) trace("COMPLETION_CENSORED_UPPER_FINISHED")
            censoredLower.removeAt(censoredLower.lastIndex)
        }
        discardFrom(level + 2)
        val frame = active.lastOrNull()?.takeIf { it.depth == level + 1 } ?: return
        val visit = frame.visit ?: return
        charge(6L)
        val work = spent() - visit.startWork
        if (!visit.compatible || work <= 0L || decisionAt(frame.depth) !== visit.decision) {
            trace(if (!visit.compatible) "COMPLETION_CHILD_POINT_MISSING" else "COMPLETION_CHILD_TRAIL_DECLINED")
            if (!visit.upper && !visit.compatible && work > 0L && decisionAt(frame.depth) === visit.decision) {
                discardCensoredFrom(frame.depth)
                censoredLower.add(CensoredLower(frame.depth, frame.upper))
            }
            discardFrom(frame.depth)
            return
        }
        trace(if (visit.upper) "COMPLETION_UPPER_FINISHED" else "COMPLETION_LOWER_FINISHED")
        if (visit.upper) frame.upperWork = work else frame.lowerWork = work
        frame.visit = null
        if (frame.lowerWork >= 0L && frame.upperWork >= 0L) {
            save(frame)
            discardFrom(frame.depth)
        }
    }

    fun newSlice() {
        if (active.isNotEmpty()) trace("COMPLETION_SLICE_CENSORED")
        censoredLower.clear()
        discardFrom(0)
    }

    fun reset() {
        if (active.isNotEmpty()) trace("COMPLETION_RESET_CENSORED")
        censoredLower.clear()
        discardFrom(0)
        if (samples.size > 0) charge(samples.size.toLong())
        samples.clear()
        expiry.fill(null)
    }

    private fun save(frame: Frame) {
        charge(5L)
        if (currentStamp - frame.stamp !in 0..MAX_AGE) {
            samples.remove(frame.lower.variable)
            return
        }
        val slot = frame.stamp.mod(expiry.size)
        evict(slot)
        trace("COMPLETION_COMPLETED_PAIR")
        val history = samples[frame.lower.variable]
        val current = Sample(frame, spent())
        expiry[slot] = current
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

    private fun discardCensoredFrom(depth: Int) {
        while ((censoredLower.lastOrNull()?.depth ?: -1) >= depth) {
            censoredLower.removeAt(censoredLower.lastIndex)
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
