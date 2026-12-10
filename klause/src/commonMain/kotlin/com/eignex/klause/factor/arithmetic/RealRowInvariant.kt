package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntIntMap
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.roundToLong

// The running sum is floating point, so the row is decided within a tolerance scaled to its constants and zero
// violation is a proposal, not a proof: the candidate completion decides exactly. The engine re-sums these rows
// periodically so incremental rounding cannot accumulate past the tolerance.
internal class RealRowInvariant(
    private val intVars: IntArray,
    private val intCoeffs: DoubleArray,
    private val realVars: IntArray,
    private val realCoeffs: DoubleArray,
    private val op: LinearOp,
    private val bound: Double,
    private val strict: Boolean,
    // -1 for a plain row.
    private val auxBoolVar: Int = -1,
    private val interval: LinearRowSet.Interval<Double>? = null,
) : Invariant {
    private val intIndex = IntIntMap.build(intVars, IntArray(intVars.size) { it }, absent = -1)
    private val realIndex = IntIntMap.build(realVars, IntArray(realVars.size) { it }, absent = -1)

    private val scale: Double = maxOf(
        1.0,
        abs(bound),
        interval?.lower?.let(::abs) ?: 0.0,
        interval?.upper?.let(::abs) ?: 0.0,
        intCoeffs.maxOfOrNull(::abs) ?: 0.0,
        realCoeffs.maxOfOrNull(::abs) ?: 0.0,
    )

    // How far the row may miss its bound and still hold, and how far a strict side must clear it.
    private val tolerance: Double = TOLERANCE_PER_SCALE * scale

    // Residuals are counted in units of this size before compression.
    private val unit: Double = UNIT_PER_SCALE * scale

    private fun intCoeff(v: Int): Double = intIndex[v].let { if (it < 0) 0.0 else intCoeffs[it] }

    private fun realCoeff(r: Int): Double = realIndex[r].let { if (it < 0) 0.0 else realCoeffs[it] }

    private fun shortfall(sum: Double): Double {
        if (interval != null) {
            val lower = interval.lower?.let { it - sum }
            val upper = interval.upper?.let { sum - it }
            val missingLower = lower?.let { sideShortfall(it, interval.lowerStrict) } ?: 0.0
            val missingUpper = upper?.let { sideShortfall(it, interval.upperStrict) } ?: 0.0
            return maxOf(missingLower, missingUpper)
        }
        val r = sum - bound
        return when (op) {
            LinearOp.LE -> if (strict) {
                maxOf(0.0, r + tolerance)
            } else if (r <= tolerance) {
                0.0
            } else {
                r
            }

            LinearOp.GE -> if (strict) {
                maxOf(0.0, tolerance - r)
            } else if (-r <= tolerance) {
                0.0
            } else {
                -r
            }

            LinearOp.EQ -> if (abs(r) <= tolerance) 0.0 else abs(r)

            LinearOp.NE -> if (abs(r) > tolerance) 0.0 else tolerance
        }
    }

    private fun sideShortfall(residual: Double, strict: Boolean): Double =
        if (strict) maxOf(0.0, residual + tolerance) else if (residual <= tolerance) 0.0 else residual

    private fun bodyDegree(sum: Double, softCap: Int): Int {
        val miss = shortfall(sum)
        if (miss == 0.0) return 0
        val units = ceil(miss / unit)
        return compressViolation(
            if (units >= Long.MAX_VALUE.toDouble()) Long.MAX_VALUE else maxOf(1L, units.toLong()),
            softCap,
        )
    }

    private fun degree(sum: Double, aux: Boolean, softCap: Int): Int = if (auxBoolVar < 0) {
        bodyDegree(sum, softCap)
    } else {
        reifiedDegree(aux, shortfall(sum) == 0.0) { bodyDegree(sum, softCap) }
    }

    private fun aux(state: LocalSearchState): Boolean = auxBoolVar >= 0 && state.assignment.boolValue(auxBoolVar)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        var sum = 0.0
        for (i in intVars.indices) sum += intCoeffs[i] * state.assignment.intValue(intVars[i]).toDouble()
        for (i in realVars.indices) sum += realCoeffs[i] * state.assignment.realValue(realVars[i])
        state.doublePayload[factorId] = sum
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = violationDegree(state, factorId) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        degree(state.doublePayload[factorId], aux(state), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val step = newValue.toDouble() - state.assignment.intValue(intVar).toDouble()
        val newSum = state.doublePayload[factorId] + intCoeff(intVar) * step
        return degree(newSum, aux(state), state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val oldSum = state.doublePayload[factorId]
        val newSum = oldSum + intCoeff(intVar) * (state.assignment.intValue(intVar).toDouble() - oldValue.toDouble())
        return commit(state, factorId, oldSum, newSum)
    }

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        val newSum = state.doublePayload[factorId] + realCoeff(
            realVar,
        ) * (newValue - state.assignment.realValue(realVar))
        return degree(newSum, aux(state), state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        val oldSum = state.doublePayload[factorId]
        val newSum = oldSum + realCoeff(realVar) * (state.assignment.realValue(realVar) - oldValue)
        return commit(state, factorId, oldSum, newSum)
    }

    private fun commit(state: LocalSearchState, factorId: Int, oldSum: Double, newSum: Double): Int {
        state.doublePayload[factorId] = newSum
        val aux = aux(state)
        return degree(newSum, aux, state.violationSoftCap) - degree(oldSum, aux, state.violationSoftCap)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (boolVar != auxBoolVar) return 0
        return degree(state.doublePayload[factorId], !aux(state), state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (boolVar != auxBoolVar) return 0
        val sum = state.doublePayload[factorId]
        val aux = aux(state)
        return degree(sum, aux, state.violationSoftCap) - degree(sum, !aux, state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val sum = state.doublePayload[factorId]
        val want = auxBoolVar < 0 || aux(state)
        if ((shortfall(sum) == 0.0) == want) return
        if (auxBoolVar >= 0) sink.addBoolFlip(auxBoolVar)
        val goal = goalSum(want, sum) ?: return
        for (i in realVars.indices) {
            val c = realCoeffs[i]
            if (c == 0.0) continue
            val r = realVars[i]
            val cur = state.assignment.realValue(r)
            val target = (cur + (goal - sum) / c).coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
            if (target.isFinite() && target != cur) sink.addRealSet(r, target)
        }
        for (i in intVars.indices) {
            val c = intCoeffs[i]
            if (c == 0.0) continue
            val v = intVars[i]
            val cur = state.assignment.intValue(v)
            val exact = cur + (goal - sum) / c
            if (!exact.isFinite()) continue
            // Round so the term overshoots the goal rather than stopping short of it.
            val rounded = if ((goal >= sum) == (c > 0)) ceil(exact) else floor(exact)
            if (abs(rounded) >= Long.MAX_VALUE.toDouble()) continue
            val clamped = state.rootDomains[v].clamp(rounded.toLong())
            if (clamped != cur) sink.addChannelingIntSet(state, v, clamped)
        }
    }

    // Twice the tolerance to spare, so the proposed sum is not lost to rounding.
    private fun goalSum(want: Boolean, sum: Double): Double? {
        val margin = 2 * tolerance
        if (interval != null) {
            val lower = interval.lower
            val upper = interval.upper
            return when {
                lower != null && sideShortfall(lower - sum, interval.lowerStrict) > 0.0 ->
                    lower + if (interval.lowerStrict) margin else 0.0
                upper != null && sideShortfall(sum - upper, interval.upperStrict) > 0.0 ->
                    upper - if (interval.upperStrict) margin else 0.0
                else -> null
            }
        }
        return when (op) {
            LinearOp.LE -> if (want) bound - margin else bound + margin
            LinearOp.GE -> if (want) bound + margin else bound - margin
            LinearOp.EQ -> if (want) bound else bound + margin
            LinearOp.NE -> if (want) bound + margin else bound
        }
    }

    private companion object {
        const val TOLERANCE_PER_SCALE: Double = 1e-9

        const val UNIT_PER_SCALE: Double = 1e-6
    }
}

internal class RealProductInvariant(
    private val intOperand: Int,
    private val realOperand: Int,
    private val result: Int,
) : Invariant {

    private fun degree(k: Long, x: Double, y: Double, softCap: Int): Int =
        numericalEqualityDegree(k.toDouble() * x, y, softCap)

    private fun current(state: LocalSearchState, k: Long = state.assignment.intValue(intOperand)): Int = degree(
        k,
        state.assignment.realValue(realOperand),
        state.assignment.realValue(result),
        state.violationSoftCap,
    )

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = current(state) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = current(state)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        if (intVar == intOperand) current(state, newValue) - state.factorDegree[factorId] else 0

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        if (intVar == intOperand) current(state) - current(state, oldValue) else 0

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        val k = state.assignment.intValue(intOperand)
        val x = if (realVar == realOperand) newValue else state.assignment.realValue(realOperand)
        val y = if (realVar == result) newValue else state.assignment.realValue(result)
        return degree(k, x, y, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        val k = state.assignment.intValue(intOperand)
        val x = state.assignment.realValue(realOperand)
        val y = state.assignment.realValue(result)
        val oldX = if (realVar == realOperand) oldValue else x
        val oldY = if (realVar == result) oldValue else y
        return degree(k, x, y, state.violationSoftCap) - degree(k, oldX, oldY, state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (current(state) == 0) return
        val k = state.assignment.intValue(intOperand)
        val x = state.assignment.realValue(realOperand)
        val y = state.assignment.realValue(result)
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        val product = (k.toDouble() * x).coerceIn(lower[result], upper[result])
        if (product.isFinite()) sink.addRealSet(result, product)
        if (k != 0L) {
            val operand = (y / k.toDouble()).coerceIn(lower[realOperand], upper[realOperand])
            if (operand.isFinite()) sink.addRealSet(realOperand, operand)
        }
        if (x != 0.0) {
            val ratio = (y / x).let {
                if (it.isFinite() && abs(
                        it,
                    ) < Long.MAX_VALUE.toDouble()
                ) {
                    it.roundToLong()
                } else {
                    null
                }
            }
            if (ratio != null) {
                val clamped = state.rootDomains[intOperand].clamp(ratio)
                if (clamped != k) sink.addChannelingIntSet(state, intOperand, clamped)
            }
        }
    }
}
