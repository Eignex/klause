package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.floor

internal class LpEndpointPrices(
    intCount: Int,
    boolCount: Int,
    private val observe: (String) -> Unit,
    private val applyAdvice: Boolean = false,
    private val charge: (Long) -> Unit = {},
) {
    class ProjectedGain(val lower: Double, val upper: Double)

    private class Side(size: Int) {
        val lower = LongArray(size)
        val latest = DoubleArray(size)
        val preceding = DoubleArray(size)
        val latestVisit = LongArray(size) { -1 }
        val precedingVisit = LongArray(size) { -1 }
        val latestBox = LongArray(size)
        val precedingBox = LongArray(size)

        fun clear() {
            latestVisit.fill(-1)
            precedingVisit.fill(-1)
        }

        fun record(index: Int, endpoint: Long, rate: Double, visit: Long, box: Long): Boolean {
            if (latestVisit[index] == visit ||
                (latestVisit[index] >= 0L && latestBox[index] == box) ||
                (precedingVisit[index] >= 0L && precedingBox[index] == box)
            ) {
                return false
            }
            if (lower[index] == endpoint) {
                preceding[index] = latest[index]
                precedingVisit[index] = latestVisit[index]
                precedingBox[index] = latestBox[index]
            } else {
                precedingVisit[index] = -1
            }
            lower[index] = endpoint
            latest[index] = rate
            latestVisit[index] = visit
            latestBox[index] = box
            return true
        }

        fun ready(index: Int, endpoint: Long): Boolean = lower[index] == endpoint && precedingVisit[index] >= 0

        fun recent(index: Int, visit: Long): Boolean = visit - precedingVisit[index] <= MAX_AGE

        fun low(index: Int): Double = minOf(latest[index], preceding[index])

        fun high(index: Int): Double = maxOf(latest[index], preceding[index])
    }

    private val intOffset = intCount
    private val size = intCount + boolCount
    private val admitted = BooleanArray(size)
    private val up = Side(size)
    private val down = Side(size)
    private val stagedIndex = IntArray(size)
    private val stagedLower = LongArray(size)
    private val stagedRate = DoubleArray(size)
    private val stagedUp = BooleanArray(size)
    private var stagedCount = 0
    private var expected: SearchDecision? = null
    private var ordinarySplit: SearchDecision? = null
    private var expectedVariableShadow: SearchDecision? = null
    private var fingerprintedModel: ExactLpModel? = null
    private var fingerprint = 0L

    fun clearHistory() {
        charge(CLEAR_WORK_PER_VARIABLE * size)
        up.clear()
        down.clear()
        expected = null
        ordinarySplit = null
        expectedVariableShadow = null
        fingerprintedModel = null
    }

    fun forgetPoint() {
        stagedCount = 0
        expected = null
        ordinarySplit = null
        expectedVariableShadow = null
    }

    fun sampleIndex(id: Int, isBool: Boolean): Int {
        val index = id + if (isBool) intOffset else 0
        return if (admitted[index]) index else -1
    }

    fun stage(index: Int, lower: Long, upward: Boolean, rate: Double) {
        if (index < 0 || stagedCount == size) return
        stagedIndex[stagedCount] = index
        stagedLower[stagedCount] = lower
        stagedRate[stagedCount] = rate
        stagedUp[stagedCount] = upward
        stagedCount++
    }

    fun acceptPoint(state: LpExactState, visit: Long) {
        if (stagedCount == 0) return
        val box = boxFingerprint(state.model)
        charge(SAMPLE_WORK * stagedCount)
        for (i in 0 until stagedCount) {
            val upward = stagedUp[i]
            val side = if (upward) up else down
            if (side.record(stagedIndex[i], stagedLower[i], stagedRate[i], visit, box)) {
                observe(if (upward) "ENDPOINT_PRICE_UP_SAMPLE" else "ENDPOINT_PRICE_DOWN_SAMPLE")
            }
        }
        stagedCount = 0
    }

    // Equal fingerprints withhold a sample. A collision can only make the filter more conservative.
    private fun boxFingerprint(model: ExactLpModel): Long {
        if (fingerprintedModel === model) return fingerprint
        charge(BOX_WORK_PER_VARIABLE * model.numVars)
        var hash = 0L
        for (index in 0 until model.numVars) {
            val bounds = model.column(index).bounds
            hash = (hash.rotateLeft(21) xor projectedBits(bounds.lower)) * BOX_HASH_PRIME
            hash = (hash.rotateLeft(21) xor projectedBits(bounds.upper)) * BOX_HASH_PRIME
        }
        fingerprintedModel = model
        fingerprint = hash
        return hash
    }

    private fun projectedBits(side: ExactLpSide?): Long {
        val value = side?.number?.approximation ?: return MISSING_BOUND_BITS
        return if (value == 0.0) 0L else value.toBits()
    }

    fun select(
        variable: VarRef,
        point: Double,
        alternatives: List<SearchDecision>,
        visit: Long,
        fresh: () -> Boolean,
    ): List<SearchDecision> {
        expected = null
        ordinarySplit = null
        expectedVariableShadow = null
        if (!fresh()) return alternatives
        val prefer = preferred(variable, point, alternatives, visit) ?: return alternatives
        val original = alternatives[0]
        if (prefer == original || !fresh()) return alternatives
        expected = if (applyAdvice) prefer else original
        observe("ENDPOINT_PRICE_PROPOSAL_CHANGED")
        return if (applyAdvice) alternatives.reversed() else alternatives
    }

    private fun preferred(
        variable: VarRef,
        point: Double,
        alternatives: List<SearchDecision>,
        visit: Long,
    ): SearchDecision? {
        if (alternatives.size != 2 || !point.isFinite()) return null
        val floor = floor(point)
        val fraction = point - floor
        if (fraction <= POINT_TOL || fraction >= 1.0 - POINT_TOL) return null
        val lower = floor.toLong()
        val lowerDecision: SearchDecision
        val upperDecision: SearchDecision
        val index: Int
        when (variable) {
            is VarRef.Bool -> {
                if (lower != 0L) return null
                lowerDecision = SearchDecision.Bool((variable.varId shl 1) or 1)
                upperDecision = SearchDecision.Bool(variable.varId shl 1)
                index = intOffset + variable.varId
            }
            is VarRef.IntVar -> {
                lowerDecision = SearchDecision.IntAtMost(variable.varId, lower)
                upperDecision = SearchDecision.IntAtLeast(variable.varId, lower + 1)
                index = variable.varId
            }
        }
        val original = alternatives[0]
        val sibling = when (original) {
            lowerDecision -> upperDecision
            upperDecision -> lowerDecision
            else -> return null
        }
        if (alternatives[1] != sibling) return null
        ordinarySplit = original
        charge(ORDER_WORK)
        observe("ENDPOINT_PRICE_ELIGIBLE_ORDER")
        if (!admitted[index]) {
            admitted[index] = true
            observe("ENDPOINT_PRICE_VARIABLE_ADMITTED")
            return null
        }
        val upReady = up.ready(index, lower)
        val downReady = down.ready(index, lower)
        if (upReady) observe("ENDPOINT_PRICE_UP_PAIR")
        if (downReady) observe("ENDPOINT_PRICE_DOWN_PAIR")
        if (!upReady || !downReady) {
            observe("ENDPOINT_PRICE_INSUFFICIENT")
            return null
        }
        if (!up.recent(index, visit) || !down.recent(index, visit)) {
            observe("ENDPOINT_PRICE_AGED")
            return null
        }
        if (up.high(index) > 2 * up.low(index) || down.high(index) > 2 * down.low(index)) {
            observe("ENDPOINT_PRICE_UNSTABLE")
            return null
        }
        observe("ENDPOINT_PRICE_BOTH_STABLE")
        return when {
            down.high(index) * fraction < up.low(index) * (1.0 - fraction) -> lowerDecision
            up.high(index) * (1.0 - fraction) < down.low(index) * fraction -> upperDecision
            else -> null
        }
    }

    fun projectedGain(variable: VarRef, point: Double, visit: Long, upward: Boolean): ProjectedGain? {
        val floor = floor(point)
        val fraction = point - floor
        if (!point.isFinite() || fraction <= POINT_TOL || fraction >= 1.0 - POINT_TOL) return null
        val lower = floor.toLong()
        val index = when (variable) {
            is VarRef.Bool -> intOffset + variable.varId
            is VarRef.IntVar -> variable.varId
        }
        val side = if (upward) up else down
        if (!side.ready(index, lower) || !side.recent(index, visit)) return null
        val low = side.low(index)
        val high = side.high(index)
        if (high > 2 * low) return null
        val movement = if (upward) 1.0 - fraction else fraction
        return ProjectedGain(low * movement, high * movement)
    }

    fun observeVariableShadow(strongerRival: () -> Boolean) {
        val baseline = ordinarySplit ?: return
        if (strongerRival()) {
            expectedVariableShadow = baseline
            observe("ENDPOINT_VARIABLE_SHADOW_PROPOSAL")
        }
    }

    fun commit(decision: SearchDecision, fresh: () -> Boolean) {
        val shadow = expectedVariableShadow
        expectedVariableShadow = null
        if (shadow == decision && fresh()) observe("ENDPOINT_VARIABLE_SHADOW_WOULD_CHANGE_COMMIT")
        val nomination = expected ?: return
        expected = null
        charge(COMMIT_WORK)
        if (nomination == decision && fresh()) {
            observe(if (applyAdvice) "ENDPOINT_PRICE_COMMIT_CHANGED" else "ENDPOINT_PRICE_COMMIT_WITHHELD_CHANGED")
        }
    }

    private companion object {
        const val MAX_AGE = 256L
        const val POINT_TOL = 1e-6
        const val CLEAR_WORK_PER_VARIABLE = 4L
        const val BOX_WORK_PER_VARIABLE = 4L
        const val BOX_HASH_PRIME = 1099511628211L
        const val MISSING_BOUND_BITS = -1L
        const val SAMPLE_WORK = 6L
        const val ORDER_WORK = 4L
        const val COMMIT_WORK = 3L
    }
}
