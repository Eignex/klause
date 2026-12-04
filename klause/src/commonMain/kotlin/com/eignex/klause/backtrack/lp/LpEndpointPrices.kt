package com.eignex.klause.backtrack.lp

import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.floor

internal class LpEndpointPrices(intCount: Int, boolCount: Int, private val observe: (String) -> Unit) {
    private class Side(size: Int) {
        val lower = LongArray(size)
        val latest = DoubleArray(size)
        val preceding = DoubleArray(size)
        val latestVisit = LongArray(size) { -1 }
        val precedingVisit = LongArray(size) { -1 }
        val latestState = arrayOfNulls<Any>(size)
        val precedingState = arrayOfNulls<Any>(size)

        fun clear() {
            latestVisit.fill(-1)
            precedingVisit.fill(-1)
            latestState.fill(null)
            precedingState.fill(null)
        }

        fun record(index: Int, endpoint: Long, rate: Double, visit: Long, state: Any): Boolean {
            if (latestVisit[index] == visit || latestState[index] === state || precedingState[index] === state) {
                return false
            }
            if (lower[index] == endpoint) {
                preceding[index] = latest[index]
                precedingVisit[index] = latestVisit[index]
                precedingState[index] = latestState[index]
            } else {
                precedingVisit[index] = -1
                precedingState[index] = null
            }
            lower[index] = endpoint
            latest[index] = rate
            latestVisit[index] = visit
            latestState[index] = state
            return true
        }

        fun ready(index: Int, endpoint: Long): Boolean = lower[index] == endpoint && precedingVisit[index] >= 0

        fun recent(index: Int, visit: Long): Boolean = visit - precedingVisit[index] <= MAX_AGE

        fun low(index: Int): Double = minOf(latest[index], preceding[index])

        fun high(index: Int): Double = maxOf(latest[index], preceding[index])
    }

    private val intOffset = intCount
    private val size = intCount + boolCount
    private val up = Side(size)
    private val down = Side(size)
    private val stagedIndex = IntArray(size)
    private val stagedLower = LongArray(size)
    private val stagedRate = DoubleArray(size)
    private val stagedUp = BooleanArray(size)
    private var stagedCount = 0
    private var expected: SearchDecision? = null

    fun clearHistory() {
        up.clear()
        down.clear()
        expected = null
    }

    fun forgetPoint() {
        stagedCount = 0
        expected = null
    }

    fun stage(id: Int, isBool: Boolean, lower: Long, upward: Boolean, rate: Double) {
        if (stagedCount == size) return
        stagedIndex[stagedCount] = id + if (isBool) intOffset else 0
        stagedLower[stagedCount] = lower
        stagedRate[stagedCount] = rate
        stagedUp[stagedCount] = upward
        stagedCount++
    }

    fun acceptPoint(state: Any, visit: Long) {
        for (i in 0 until stagedCount) {
            val upward = stagedUp[i]
            val side = if (upward) up else down
            if (side.record(stagedIndex[i], stagedLower[i], stagedRate[i], visit, state)) {
                observe(if (upward) "ENDPOINT_PRICE_UP_SAMPLE" else "ENDPOINT_PRICE_DOWN_SAMPLE")
            }
        }
        stagedCount = 0
    }

    fun consider(variable: VarRef, point: Double, alternatives: List<SearchDecision>, visit: Long) {
        expected = null
        if (alternatives.size != 2 || !point.isFinite()) return
        val floor = floor(point)
        val fraction = point - floor
        if (fraction <= POINT_TOL || fraction >= 1.0 - POINT_TOL) return
        val lower = floor.toLong()
        val lowerDecision: SearchDecision
        val upperDecision: SearchDecision
        val index: Int
        when (variable) {
            is VarRef.Bool -> {
                if (lower != 0L) return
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
            else -> return
        }
        if (alternatives[1] != sibling) return
        observe("ENDPOINT_PRICE_ELIGIBLE_ORDER")
        val upReady = up.ready(index, lower)
        val downReady = down.ready(index, lower)
        if (upReady) observe("ENDPOINT_PRICE_UP_PAIR")
        if (downReady) observe("ENDPOINT_PRICE_DOWN_PAIR")
        if (!upReady || !downReady) {
            observe("ENDPOINT_PRICE_INSUFFICIENT")
            return
        }
        if (!up.recent(index, visit) || !down.recent(index, visit)) {
            observe("ENDPOINT_PRICE_AGED")
            return
        }
        if (up.high(index) > 2 * up.low(index) || down.high(index) > 2 * down.low(index)) {
            observe("ENDPOINT_PRICE_UNSTABLE")
            return
        }
        observe("ENDPOINT_PRICE_BOTH_STABLE")
        val prefer = when {
            down.high(index) * fraction < up.low(index) * (1.0 - fraction) -> lowerDecision
            up.high(index) * (1.0 - fraction) < down.low(index) * fraction -> upperDecision
            else -> return
        }
        if (prefer == original) return
        expected = original
        observe("ENDPOINT_PRICE_WOULD_REORDER")
    }

    fun commit(decision: SearchDecision, current: Boolean) {
        if (current && expected == decision) observe("ENDPOINT_PRICE_WOULD_CHANGE_COMMIT")
        expected = null
    }

    private companion object {
        const val MAX_AGE = 256L
        const val POINT_TOL = 1e-6
    }
}
