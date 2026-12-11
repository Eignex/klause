package com.eignex.klause.backtrack.lp

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import kotlin.math.abs
import kotlin.math.floor

internal class OrdinaryClauseCensus {
    class Rival(val variable: VarRef, val split: Long)
    class Reading(
        val reasons: Int,
        val binary: Int,
        val ordinaryEligible: Boolean,
        val lowerConflict: Boolean,
        val upperConflict: Boolean,
        val rival: Rival?,
    )

    private class Observation(val stamp: Long, val clause: IntArray)

    private var cutoff = Double.NaN
    private var stamp = 0L
    private var owner: PropagationSession? = null
    private val recent = ArrayList<Observation>(REASON_LIMIT)

    fun beginNode(bound: Double) {
        stamp++
        if (bound != cutoff) clear()
        cutoff = bound
        recent.removeAll { stamp - it.stamp > MAX_AGE }
    }

    fun clear() {
        owner = null
        recent.clear()
    }

    fun record(session: PropagationSession, clause: IntArray) {
        if (cutoff.isNaN() || clause.size < 2) return
        if (owner !== session) clear()
        owner = session
        val key = clause.sortedArray()
        recent.removeAll { it.clause.contentEquals(key) }
        if (recent.size == REASON_LIMIT) recent.removeAt(0)
        recent.add(Observation(stamp, key))
    }

    fun inspect(
        ordinary: VarRef,
        session: PropagationSession,
        value: (VarRef) -> Double,
        cancelled: () -> Boolean,
    ): Reading {
        if (owner != null && owner !== session) clear()
        val graph = ClauseSplitImplications()
        for (observation in recent) {
            if (cancelled()) break
            val pair = residualPair(observation.clause, session, cancelled) ?: continue
            graph.add(pair.first, pair.second)
        }
        val boolCount = session.problem.numBoolVars
        if (liveSplit(ordinary, session, value(ordinary)) == null || cancelled()) {
            return Reading(recent.size, graph.size, false, false, false, null)
        }
        val ordinaryId = if (ordinary is VarRef.Bool) ordinary.varId else boolCount + ordinary.varId
        val lower = graph.conflicts(Lit.make(ordinaryId, false), cancelled)
        val upper = graph.conflicts(Lit.make(ordinaryId, true), cancelled)
        if (!lower || !upper) {
            for (id in graph.variables()) {
                if (cancelled()) break
                if (id == ordinaryId) continue
                val candidate = if (id < boolCount) VarRef.Bool(id) else VarRef.IntVar(id - boolCount)
                val split = liveSplit(candidate, session, value(candidate)) ?: continue
                if (graph.conflicts(Lit.make(id, false), cancelled) && graph.conflicts(Lit.make(id, true), cancelled)) {
                    return Reading(recent.size, graph.size, true, lower, upper, Rival(candidate, split))
                }
            }
        }
        return Reading(recent.size, graph.size, true, lower, upper, null)
    }

    private fun residualPair(
        clause: IntArray,
        session: PropagationSession,
        cancelled: () -> Boolean,
    ): Pair<Int, Int>? {
        var first = Lit.NONE
        var second = Lit.NONE
        for (literal in clause) {
            if (cancelled()) return null
            when (session.litTruth(literal)) {
                true -> return null
                false -> continue
                null -> Unit
            }
            val endpoint = session.twoEndpointLiteral(literal) ?: return null
            if (endpoint == first || endpoint == second) continue
            if (first == Lit.NONE) first = endpoint
            else if (second == Lit.NONE) second = endpoint
            else return null
        }
        if (first == Lit.NONE || second == Lit.NONE || first == Lit.negate(second)) return null
        return minOf(first, second) to maxOf(first, second)
    }

    private fun liveSplit(variable: VarRef, session: PropagationSession, point: Double): Long? {
        if (!point.isFinite() || abs(point) >= DOUBLE_INTEGER_LIMIT) return null
        val low = floor(point)
        val fraction = point - low
        if (fraction <= FRACTION_TOLERANCE || fraction >= 1.0 - FRACTION_TOLERANCE) return null
        val split = low.toLong()
        return when (variable) {
            is VarRef.Bool -> split.takeIf { it == 0L && session.needsBoolDecision(variable.varId) }
            is VarRef.IntVar -> {
                if (!session.needsIntDecision(variable.varId)) return null
                val domain = session.intDomain(variable.varId)
                split.takeIf { domain.min == it && domain.max == it + 1L }
            }
        }
    }

    private companion object {
        const val REASON_LIMIT = 16
        const val MAX_AGE = 64L
        const val FRACTION_TOLERANCE = 1e-6
        const val DOUBLE_INTEGER_LIMIT = 9_007_199_254_740_992.0
    }
}

internal class ClauseSplitImplications {
    private val pairs = ArrayList<Pair<Int, Int>>()
    val size: Int get() = pairs.size

    fun add(first: Int, second: Int) {
        val pair = first to second
        if (pair !in pairs) pairs.add(pair)
    }

    fun variables(): IntArray {
        val candidates = IntHashSet()
        val ordered = IntArrayList()
        for ((first, second) in pairs) {
            val a = Lit.variable(first)
            val b = Lit.variable(second)
            if (candidates.add(a)) ordered.add(a)
            if (candidates.add(b)) ordered.add(b)
        }
        return ordered.toIntArray()
    }

    fun conflicts(seed: Int, cancelled: () -> Boolean): Boolean {
        val seen = IntHashSet()
        val queue = IntArrayList()
        seen.add(seed)
        queue.add(seed)
        var next = 0
        while (next < queue.size) {
            if (cancelled()) return false
            val falseLiteral = Lit.negate(queue[next++])
            for ((first, second) in pairs) {
                val forced = when (falseLiteral) {
                    first -> second
                    second -> first
                    else -> continue
                }
                if (seen.contains(Lit.negate(forced))) return true
                if (seen.add(forced)) queue.add(forced)
            }
        }
        return false
    }
}
