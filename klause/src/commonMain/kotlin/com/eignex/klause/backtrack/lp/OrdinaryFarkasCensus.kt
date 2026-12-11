package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.FloatRaySplitForecast
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.floor

internal class OrdinaryFarkasCensus {
    class Rival(val variable: VarRef, val split: Long)
    class Reading(val rays: Int, val lowerVotes: Int, val upperVotes: Int, val rival: Rival?)

    private class Observation(val stamp: Long, val multipliers: DoubleArray)

    private var reference: LpRelaxation? = null
    private var cutoff = Double.NaN
    private var stamp = 0L
    private val recent = ArrayList<Observation>(RAY_LIMIT)

    fun beginNode(bound: Double) {
        stamp++
        if (cutoff != bound) clear()
        cutoff = bound
        recent.removeAll { stamp - it.stamp > MAX_AGE }
    }

    fun clear() {
        reference = null
        recent.clear()
    }

    fun observeScope(relaxation: LpRelaxation) {
        if (reference?.let { !sameScope(it, relaxation) } == true) clear()
    }

    fun record(relaxation: LpRelaxation, ray: LongArray) {
        if (cutoff != Double.POSITIVE_INFINITY || relaxation.model.exactState == null || ray.size != relaxation.model.m) {
            return
        }
        val magnitude = ray.maxOfOrNull { abs(it.toDouble()) } ?: return
        if (magnitude == 0.0) return
        observeScope(relaxation)
        reference = relaxation
        val normalized = DoubleArray(ray.size) { ray[it].toDouble() / magnitude }
        recent.removeAll { it.multipliers.contentEquals(normalized) }
        if (recent.size == RAY_LIMIT) recent.removeAt(0)
        recent.add(Observation(stamp, normalized))
    }

    fun inspect(
        variable: VarRef,
        point: Double,
        relaxation: LpRelaxation,
        session: PropagationSession,
        value: (VarRef) -> Double,
        cancelled: () -> Boolean,
    ): Reading {
        val owner = reference ?: return Reading(0, 0, 0, null)
        if (!sameScope(owner, relaxation)) return Reading(0, 0, 0, null)
        val forecast = FloatRaySplitForecast(relaxation.model)
        val ordinaryColumn = when (variable) {
            is VarRef.Bool -> relaxation.boolColOf[variable.varId]
            is VarRef.IntVar -> relaxation.intColOf[variable.varId]
        }
        if (ordinaryColumn < 0 || cancelled()) return Reading(recent.size, 0, 0, null)
        val ordinary = votes(forecast, ordinaryColumn, floor(point).toLong(), cancelled)
        val lower = ordinary.first.countOneBits()
        val upper = ordinary.second.countOneBits()
        if (recent.size < 2 || (lower > 0 && upper > 0)) return Reading(recent.size, lower, upper, null)
        for (column in 0 until relaxation.model.n) {
            if (cancelled()) break
            val id = relaxation.colVarId[column]
            if (id < 0 || column == ordinaryColumn) continue
            val candidate = if (relaxation.colIsBool[column] && relaxation.boolColOf.getOrNull(id) == column) {
                VarRef.Bool(id)
            } else if (!relaxation.colIsBool[column] && relaxation.intColOf.getOrNull(id) == column) {
                VarRef.IntVar(id)
            } else continue
            if (candidate == variable) continue
            val current = value(candidate)
            val split = liveSplit(session, candidate, current) ?: continue
            val sides = votes(forecast, column, split, cancelled)
            if (sides.first != 0 && sides.second != 0 && (sides.first or sides.second).countOneBits() >= 2 &&
                !cancelled()
            ) {
                return Reading(recent.size, lower, upper, Rival(candidate, split))
            }
        }
        return Reading(recent.size, lower, upper, null)
    }

    private fun votes(
        forecast: FloatRaySplitForecast, column: Int, split: Long, cancelled: () -> Boolean,
    ): Pair<Int, Int> {
        var lower = 0
        var upper = 0
        for ((index, observation) in recent.withIndex()) {
            if (cancelled()) break
            val ray = observation.multipliers
            if (forecast.refutes(ray, column, upper = true, split)) lower = lower or (1 shl index)
            if (cancelled()) break
            if (forecast.refutes(ray, column, upper = false, split + 1L)) upper = upper or (1 shl index)
        }
        return lower to upper
    }

    private fun liveSplit(session: PropagationSession, variable: VarRef, point: Double): Long? {
        if (!point.isFinite() || abs(point) >= DOUBLE_INTEGER_LIMIT) return null
        val below = floor(point)
        val fraction = point - below
        if (fraction <= FRACTION_TOLERANCE || fraction >= 1.0 - FRACTION_TOLERANCE) return null
        val split = below.toLong()
        return when (variable) {
            is VarRef.Bool -> split.takeIf { it == 0L && session.needsBoolDecision(variable.varId) }
            is VarRef.IntVar -> {
                if (!session.needsIntDecision(variable.varId)) return null
                val domain = session.intDomain(variable.varId)
                split.takeIf { it >= domain.min && it < domain.max }
            }
        }
    }

    private fun sameScope(old: LpRelaxation, next: LpRelaxation): Boolean {
        val a = old.model.exactState ?: return false
        val b = next.model.exactState ?: return false
        return a.baseModel === b.baseModel && a.rows === b.rows && a.objectiveRevision == b.objectiveRevision &&
            old.objectiveConstant == next.objectiveConstant && old.colVarId.contentEquals(next.colVarId) &&
            old.colIsBool.contentEquals(next.colIsBool)
    }

    private companion object {
        const val RAY_LIMIT = 4
        const val MAX_AGE = 32L
        const val FRACTION_TOLERANCE = 1e-6
        const val DOUBLE_INTEGER_LIMIT = 9_007_199_254_740_992.0
    }
}
