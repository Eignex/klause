package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.math.abs
import kotlin.math.floor

internal class LpUpwardPriceCensus(private val report: (String) -> Unit) {
    class Price(val lower: Long, val visit: Long, val box: Long, val rate: Double)

    class Band(private var latest: Price) {
        private var previous: Price? = null

        fun record(price: Price): Boolean {
            if (price.visit == latest.visit || price.box == latest.box || price.box == previous?.box) return false
            previous = latest.takeIf { it.lower == price.lower }
            latest = price
            return true
        }

        fun projected(lower: Long, visit: Long, movement: Double): ClosedFloatingPointRange<Double>? {
            val older = previous ?: return null
            if (latest.lower != lower || visit - older.visit > MAX_AGE) return null
            val low = minOf(older.rate, latest.rate)
            val high = maxOf(older.rate, latest.rate)
            if (high > 2 * low || !(high * movement).isFinite()) return null
            return (low * movement)..(high * movement)
        }
    }

    private class Nomination(val first: SearchDecision, val signature: String)

    private val prices = MutableIntObjectMap<Band>()
    private var reference: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var cutoff = Double.NaN
    private var visit = 0L
    private var nomination: Nomination? = null

    fun beginNode(bound: Double) {
        if (bound != cutoff) clearHistory()
        cutoff = bound
        visit++
        forgetPoint()
    }

    fun forgetPoint() {
        point = null
        nomination = null
    }

    fun clearHistory() {
        prices.clear()
        reference = null
        forgetPoint()
    }

    fun record(
        relaxation: LpRelaxation,
        primal: DoubleArray,
        duals: DoubleArray,
        status: Array<VarStatus>,
    ) {
        val state = relaxation.model.exactState ?: return
        if (!cutoff.isFinite()) return
        val previous = reference
        if (previous != null && !compatible(previous, relaxation, state)) clearHistory()
        reference = relaxation
        point = relaxation
        val model = relaxation.model
        val box = boxFingerprint(state.model)
        report("UPWARD_CENSUS_BASIS")
        for (column in relaxation.colVarId.indices) {
            if (status.getOrNull(column) != VarStatus.AT_LOWER || variable(relaxation, column) == null) continue
            val lower = endpointLower(model, column) ?: continue
            val at = primal.getOrNull(column) ?: continue
            if (!at.isFinite() || abs(at - lower.toDouble()) > TOLERANCE) continue
            var dot = 0.0
            model.forEachInColumnD(column) { row, value -> dot += duals[row] * value }
            val price = model.costD(column) - dot
            if (!price.isFinite() || price <= TOLERANCE) continue
            val sample = Price(lower, visit, box, price)
            val band = prices[column]
            if (band == null) prices.put(column, Band(sample))
            if (band == null || band.record(sample)) report("UPWARD_CENSUS_SAMPLE")
        }
    }

    fun observe(
        ordinary: VarRef,
        alternatives: List<SearchDecision>,
        value: (VarRef) -> Double,
        available: (VarRef, Long) -> Boolean,
        owns: (LpModel) -> Boolean,
    ) {
        nomination = null
        val current = point?.takeIf { owns(it.model) } ?: return
        val indices = if (ordinary is VarRef.Bool) current.boolColOf else current.intColOf
        val column = indices.getOrElse(ordinary.varId) { -1 }
        val lower = endpointLower(current.model, column) ?: return
        val first = alternatives.firstOrNull() ?: return
        if (!isUnitSplit(ordinary, lower, alternatives) || !available(ordinary, lower)) return
        val movement = upwardDistance(value(ordinary), lower) ?: return
        report("UPWARD_CENSUS_ORDINARY_SPLIT")
        val ordinaryBand = prices[column]?.projected(lower, visit, movement) ?: return
        report("UPWARD_CENSUS_STABLE_ORDINARY")
        var best = ordinaryBand.endInclusive
        for (rivalColumn in current.colVarId.indices) {
            if (rivalColumn == column) continue
            val rival = variable(current, rivalColumn) ?: continue
            val rivalLower = endpointLower(current.model, rivalColumn) ?: continue
            if (!available(rival, rivalLower)) continue
            val rivalMovement = upwardDistance(value(rival), rivalLower) ?: continue
            val band = prices[rivalColumn]?.projected(rivalLower, visit, rivalMovement) ?: continue
            if (band.start <= best) continue
            best = band.start
            nomination = Nomination(first, "${key(ordinary)}_${lower}_${key(rival)}_$rivalLower")
        }
    }

    fun commit(decision: SearchDecision, cancelled: ExecutionControl, owns: (LpModel) -> Boolean) {
        val current = point
        val candidate = nomination
        nomination = null
        if (candidate == null || candidate.first !== decision || current == null ||
            cancelled() || !owns(current.model)
        ) return
        report("UPWARD_CENSUS_DISTINCT_COMMIT")
        report("UPWARD_CENSUS_PAIR_${candidate.signature}")
    }

    private fun compatible(previous: LpRelaxation, next: LpRelaxation, state: LpExactState): Boolean {
        val old = previous.model.exactState ?: return false
        return old.baseModel === state.baseModel && old.rows === state.rows &&
            old.objectiveRevision == state.objectiveRevision && previous.objectiveConstant == next.objectiveConstant &&
            previous.colVarId.contentEquals(next.colVarId) && previous.colIsBool.contentEquals(next.colIsBool)
    }

    private fun variable(relaxation: LpRelaxation, column: Int): VarRef? {
        val id = relaxation.colVarId[column]
        if (id < 0 || column >= relaxation.model.n) return null
        if (relaxation.colIsBool[column]) {
            return VarRef.Bool(id).takeIf { relaxation.boolColOf.getOrElse(id) { -1 } == column }
        }
        return VarRef.IntVar(id).takeIf { relaxation.intColOf.getOrElse(id) { -1 } == column }
    }

    private fun isUnitSplit(variable: VarRef, lower: Long, alternatives: List<SearchDecision>): Boolean {
        if (alternatives.size != 2) return false
        val (down, up) = when (variable) {
            is VarRef.IntVar -> SearchDecision.IntAtMost(variable.varId, lower) to
                SearchDecision.IntAtLeast(variable.varId, lower + 1)
            is VarRef.Bool -> SearchDecision.Bool((variable.varId shl 1) or 1) to
                SearchDecision.Bool(variable.varId shl 1)
        }
        return (alternatives[0] == down && alternatives[1] == up) ||
            (alternatives[0] == up && alternatives[1] == down)
    }

    private fun endpointLower(model: LpModel, column: Int): Long? {
        if (column !in 0 until model.n || !model.hasFiniteLower(column) || !model.hasFiniteUpper(column) ||
            model.probeClampedLo[column] || model.probeClampedHi[column]
        ) return null
        val shift = model.loShiftD(column)
        val lower = shift + model.lowerD(column)
        val upper = shift + model.upperD(column)
        if (abs(lower) >= EXACT_UNIT_LIMIT || lower != floor(lower) || upper != lower + 1.0) return null
        return lower.toLong()
    }

    private fun upwardDistance(value: Double, lower: Long): Double? {
        val fraction = value - lower.toDouble()
        return (1.0 - fraction).takeIf { value.isFinite() && fraction > TOLERANCE && fraction < 1.0 - TOLERANCE }
    }

    // Equal numerical boxes withhold a sample. A fingerprint collision only withholds more evidence.
    private fun boxFingerprint(model: ExactLpModel): Long {
        var hash = 0L
        for (index in 0 until model.numVars) {
            val bounds = model.column(index).bounds
            hash = (hash.rotateLeft(21) xor projectedBits(bounds.lower)) * BOX_HASH_PRIME
            hash = (hash.rotateLeft(21) xor projectedBits(bounds.upper)) * BOX_HASH_PRIME
        }
        return hash
    }

    private fun projectedBits(side: ExactLpSide?): Long {
        val value = side?.number?.approximation ?: return MISSING_BOUND_BITS
        return if (value == 0.0) 0L else value.toBits()
    }

    private fun key(variable: VarRef): String = when (variable) {
        is VarRef.Bool -> "B${variable.varId}"
        is VarRef.IntVar -> "I${variable.varId}"
    }

    private companion object {
        const val MAX_AGE = 256L
        const val TOLERANCE = 1e-6
        const val EXACT_UNIT_LIMIT = 4_503_599_627_370_496.0
        const val BOX_HASH_PRIME = 1099511628211L
        const val MISSING_BOUND_BITS = -1L
    }
}
