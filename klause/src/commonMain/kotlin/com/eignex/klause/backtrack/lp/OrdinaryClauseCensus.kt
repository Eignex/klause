package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.splitIntAlternatives
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationSession.BranchThreshold
import com.eignex.klause.propagation.PropagationSession.BranchThresholdLiteral
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import kotlin.math.abs
import kotlin.math.floor

internal class OrdinaryClauseCensus {
    class Rival(val variable: VarRef, val split: Long)
    class Reading(
        val reasons: Int,
        val residualBinary: Int,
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
        var residualBinary = 0
        for (observation in recent) {
            if (cancelled()) break
            val pair = residualPair(observation.clause, session, cancelled) ?: continue
            residualBinary++
            val first = session.branchThresholdLiteral(pair.first) ?: continue
            val second = session.branchThresholdLiteral(pair.second) ?: continue
            graph.add(first, second)
        }
        val boolCount = session.problem.numBoolVars
        val ordinarySplit = liveSplit(ordinary, session, value(ordinary))
        if (ordinarySplit == null || cancelled()) {
            return Reading(recent.size, residualBinary, graph.size, false, false, false, null)
        }
        val ordinaryId = if (ordinary is VarRef.Bool) ordinary.varId else boolCount + ordinary.varId
        val ordinaryThreshold = BranchThreshold(ordinaryId, ordinarySplit)
        val lower = graph.conflicts(ordinaryThreshold, false, cancelled)
        val upper = graph.conflicts(ordinaryThreshold, true, cancelled)
        if (!lower || !upper) {
            for (id in graph.variables()) {
                if (cancelled()) break
                if (id == ordinaryId) continue
                val candidate = if (id < boolCount) VarRef.Bool(id) else VarRef.IntVar(id - boolCount)
                val split = liveSplit(candidate, session, value(candidate)) ?: continue
                val threshold = BranchThreshold(id, split)
                if (graph.conflicts(threshold, false, cancelled) && graph.conflicts(threshold, true, cancelled)) {
                    return Reading(recent.size, residualBinary, graph.size, true, lower, upper, Rival(candidate, split))
                }
            }
        }
        return Reading(recent.size, residualBinary, graph.size, true, lower, upper, null)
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
            when (session.peekLiteralTruth(literal)) {
                true -> return null
                false -> continue
                null -> Unit
            }
            if (literal == first || literal == second) continue
            if (first == Lit.NONE) first = literal
            else if (second == Lit.NONE) second = literal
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
                if (split < domain.min || split >= domain.max) return null
                split.takeIf {
                    splitIntAlternatives(session, variable, it).first() == SearchDecision.IntAtMost(variable.varId, it)
                }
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

private class ClauseSplitImplications {
    private val thresholds = ArrayList<BranchThreshold>()
    private val pairs = ArrayList<Pair<Int, Int>>()
    val size: Int get() = pairs.size

    fun add(first: BranchThresholdLiteral, second: BranchThresholdLiteral) {
        val a = Lit.make(indexOf(first.threshold), first.upper)
        val b = Lit.make(indexOf(second.threshold), second.upper)
        if (a == b || a == Lit.negate(b)) return
        val pair = minOf(a, b) to maxOf(a, b)
        if (pair !in pairs) pairs.add(pair)
    }

    fun variables(): IntArray {
        val candidates = IntHashSet()
        val ordered = IntArrayList()
        for (threshold in thresholds) {
            if (candidates.add(threshold.coordinate)) ordered.add(threshold.coordinate)
        }
        return ordered.toIntArray()
    }

    fun conflicts(threshold: BranchThreshold, upper: Boolean, cancelled: () -> Boolean): Boolean {
        if (pairs.isEmpty()) return false
        val seed = Lit.make(indexOf(threshold), upper)
        val seen = IntHashSet()
        val queue = IntArrayList()
        fun push(literal: Int): Boolean {
            if (seen.contains(Lit.negate(literal))) return true
            if (seen.add(literal)) queue.add(literal)
            return false
        }
        push(seed)
        var next = 0
        while (next < queue.size) {
            if (cancelled()) return false
            val known = queue[next++]
            val falseLiteral = Lit.negate(known)
            val knownThreshold = thresholds[Lit.variable(known)]
            val knownUpper = Lit.isPositive(known)
            for ((id, other) in thresholds.withIndex()) {
                if (other.coordinate != knownThreshold.coordinate) continue
                val implies = if (knownUpper) other.split <= knownThreshold.split
                else other.split >= knownThreshold.split
                if (implies && push(Lit.make(id, knownUpper))) return true
            }
            for ((first, second) in pairs) {
                val forced = when (falseLiteral) {
                    first -> second
                    second -> first
                    else -> continue
                }
                if (push(forced)) return true
            }
        }
        return false
    }

    private fun indexOf(threshold: BranchThreshold): Int {
        val existing = thresholds.indexOf(threshold)
        if (existing >= 0) return existing
        thresholds.add(threshold)
        return thresholds.lastIndex
    }
}
