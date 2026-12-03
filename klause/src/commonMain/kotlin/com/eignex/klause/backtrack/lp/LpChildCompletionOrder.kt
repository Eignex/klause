package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.collections.MutableIntObjectMap

internal class LpChildCompletionOrder(
    private val charge: (Long) -> Unit,
    private val spent: () -> Long,
    private val decisionAt: (Int) -> SearchDecision?,
) {
    class Scope(
        private val relaxation: LpRelaxation,
        private val state: LpExactState,
        val cutoff: Double,
    ) {
        fun matches(other: Scope, charge: (Long) -> Unit): Boolean {
            if (cutoff != other.cutoff || state.baseModel !== other.state.baseModel || state.rows !== other.state.rows ||
                relaxation.objectiveConstant != other.relaxation.objectiveConstant
            ) return false
            if (relaxation.colVarId !== other.relaxation.colVarId) {
                charge(relaxation.colVarId.size.toLong())
                if (!relaxation.colVarId.contentEquals(other.relaxation.colVarId)) return false
            }
            if (relaxation.colIsBool !== other.relaxation.colIsBool) {
                charge(relaxation.colIsBool.size.toLong())
                if (!relaxation.colIsBool.contentEquals(other.relaxation.colIsBool)) return false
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

    private class Sample(val frame: Frame, val endWork: Long)

    private class History(var latest: Sample, var previous: Sample? = null)

    private val active = ArrayList<Frame>()
    private val samples = MutableIntObjectMap<History>()
    private var querying: Frame? = null

    fun observe(
        lower: SearchDecision.IntAtMost,
        upper: SearchDecision.IntAtLeast,
        depth: Int,
        stamp: Int,
        scope: Scope,
    ): Boolean {
        charge(5L)
        discardFrom(depth)
        active.add(Frame(lower, upper, depth, stamp, scope, spent()))
        val history = samples[lower.variable] ?: return false
        val previous = history.previous ?: return false
        val latest = history.latest
        charge(8L)
        if (stamp - previous.frame.stamp !in 0..MAX_AGE || stamp - latest.frame.stamp !in 0..MAX_AGE ||
            latest.frame.lower.upper != lower.upper || previous.frame.lower.upper != lower.upper ||
            !scope.matches(latest.frame.scope, charge) || !scope.matches(previous.frame.scope, charge)
        ) return false
        return maxOf(latest.frame.upperWork, previous.frame.upperWork) <
            minOf(latest.frame.lowerWork, previous.frame.lowerWork)
    }

    fun commit(decision: SearchDecision, depth: Int) {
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
    }

    fun beginNode(depth: Int, cutoff: Double) {
        if (active.lastOrNull()?.let { it.scope.cutoff != cutoff } == true) discardFrom(0)
        querying = active.lastOrNull()?.takeIf { it.depth == depth && it.visit != null }
    }

    fun recordObjective(scope: Scope) {
        val frame = querying ?: return
        val visit = frame.visit ?: return
        if (!visit.compatible) {
            charge(3L)
            if (decisionAt(frame.depth) === visit.decision && frame.scope.matches(scope, charge)) {
                visit.compatible = true
            } else {
                discardFrom(frame.depth)
            }
        }
    }

    fun retract(level: Int, chronological: Boolean) {
        querying = null
        if (!chronological) {
            discardFrom(level + 1)
            return
        }
        discardFrom(level + 2)
        val frame = active.lastOrNull()?.takeIf { it.depth == level + 1 } ?: return
        val visit = frame.visit ?: return
        charge(6L)
        val work = spent() - visit.startWork
        if (!visit.compatible || work <= 0L || decisionAt(frame.depth) !== visit.decision) {
            discardFrom(frame.depth)
            return
        }
        if (visit.upper) frame.upperWork = work else frame.lowerWork = work
        frame.visit = null
        if (frame.lowerWork >= 0L && frame.upperWork >= 0L) {
            save(frame)
            discardFrom(frame.depth)
        }
    }

    fun newSlice() {
        discardFrom(0)
    }

    fun reset() {
        newSlice()
        if (samples.size > 0) charge(samples.size.toLong())
        samples.clear()
    }

    private fun save(frame: Frame) {
        charge(5L)
        val history = samples[frame.lower.variable]
        val current = Sample(frame, spent())
        if (history == null) {
            samples.put(frame.lower.variable, History(current))
            return
        }
        val latest = history.latest
        history.previous = latest.takeIf {
            it.endWork <= frame.startWork && it.frame.stamp < frame.stamp && it.frame.lower.upper == frame.lower.upper &&
                frame.scope.matches(it.frame.scope, charge)
        }
        history.latest = current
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
