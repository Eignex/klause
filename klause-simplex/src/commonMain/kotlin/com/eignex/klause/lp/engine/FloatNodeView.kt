package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.work.PollStride
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.times
import kotlin.math.abs
import kotlin.math.round

// Shared by the certificates priced against one node model.
@InternalKlauseApi
class FloatNodeView(
    model: LpModel,
    val cancellation: ExecutionControl = ExecutionControl.Never,
    val retainCitations: Boolean = true,
    knownIntegralObjective: Boolean? = null,
) {
    val finite: Boolean by lazy { model.finiteExactInput() }
    val evidence = FloatEvidenceModel(model)
    val rows = lazy { RowView(evidence, keepMembers = retainCitations) }
    val integralObjectiveRows: Lazy<IntArray?> = when (knownIntegralObjective) {
        true -> lazyOf(EMPTY_INTEGRAL_ROWS)
        false -> lazyOf(null)
        null -> lazy { floatIntegralObjectiveRows(evidence, cancellation) }
    }
}

private val EMPTY_INTEGRAL_ROWS = IntArray(0)

private fun exactFloatInteger(value: Double): Boolean =
    value.isFinite() && abs(value) < INTEGRAL_DOUBLE_LIMIT && value == round(value)

// Certifies that `value / scale` equals an exact integer with zero binary64 rounding error, or returns NaN.
private fun exactScaledInteger(value: Double, scale: Double, arith: ExactDoubleArithmetic): Double {
    if (!value.isFinite() || !(scale > 0.0) || !scale.isFinite()) return Double.NaN
    if (scale == 1.0) return if (exactFloatInteger(value)) value else Double.NaN
    val q = round(value / scale)
    if (!exactFloatInteger(q)) return Double.NaN
    arith.reset()
    val prod = arith.product(q, scale)
    return if (!arith.rounded && prod == value) q else Double.NaN
}

// Certifies that `(c - (objCost / aObj) * a) / scale` equals an exact integer with zero binary64 rounding error.
@Suppress("ReturnCount")
private fun exactEqualityScaledInteger(
    c: Double,
    a: Double,
    objCost: Double,
    aObj: Double,
    scale: Double,
    arith: ExactDoubleArithmetic,
): Double {
    if (a == 0.0) return exactScaledInteger(c, scale, arith)
    val scaled = (c - (objCost / aObj) * a) / scale
    val intCost = round(scaled)
    if (!exactFloatInteger(intCost)) return Double.NaN
    return if (equalityQuotientIsExact(intCost, c, a, objCost, aObj, scale, arith)) intCost else Double.NaN
}

// Whether `quotient * scale` equals `c - (objCost / aObj) * a` with zero binary64 rounding error, multiplied out by
// `aObj` when the division itself rounds.
@Suppress("LongParameterList")
private fun equalityQuotientIsExact(
    quotient: Double,
    c: Double,
    a: Double,
    objCost: Double,
    aObj: Double,
    scale: Double,
    arith: ExactDoubleArithmetic,
): Boolean {
    val m = objCost / aObj
    arith.reset()
    val unit = aObj == 1.0 || aObj == -1.0
    if (unit || (arith.product(m, aObj) == objCost && !arith.rounded)) {
        val lhs = arith.sum(c, -arith.product(m, a))
        val rhs = arith.product(quotient, scale)
        if (!arith.rounded && lhs == rhs) return true
        if (unit) return false
    }
    arith.reset()
    val lhs = arith.sum(arith.product(c, aObj), -arith.product(objCost, a))
    val rhs = arith.product(arith.product(quotient, scale), aObj)
    return !arith.rounded && lhs == rhs
}

// Certifies that `(constant + (objCost / aObj) * (rhs - fixed)) / scale` is exact in binary64, or returns NaN.
@Suppress("LongParameterList", "ReturnCount")
private fun exactEqualityBase(
    constant: Double,
    objCost: Double,
    aObj: Double,
    rhs: Double,
    fixed: Double,
    scale: Double,
    arith: ExactDoubleArithmetic,
): Double {
    arith.reset()
    val rhsDiff = arith.sum(rhs, -fixed)
    if (arith.rounded) return Double.NaN
    val base = (constant + (objCost / aObj) * rhsDiff) / scale
    if (!base.isFinite() || abs(base) >= INTEGRAL_DOUBLE_LIMIT) return Double.NaN
    return if (equalityQuotientIsExact(base, constant, -rhsDiff, objCost, aObj, scale, arith)) base else Double.NaN
}

// Empty array when the objective is directly integer-valued, the defining equality row when a single continuous
// objective column eliminates into an integral expression, or null otherwise.
@Suppress("ReturnCount")
private fun floatIntegralObjectiveRows(
    view: FloatEvidenceModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
): IntArray? {
    if (view.hasLongOnlyData()) {
        val model = view.model
        for (j in 0 until view.numVars) {
            if (model.cost[j] != 0L && (j >= view.n || model.colContinuous[j])) return null
        }
        return EMPTY_INTEGRAL_ROWS
    }
    val scale = view.scale
    val constant = view.constant
    val external = view.externalConstant
    if (!(scale > 0.0) || !scale.isFinite() || !constant.isFinite() || !external.isFinite()) return null
    if (abs(external) >= INTEGRAL_DOUBLE_LIMIT) return null
    for (j in view.n until view.numVars) if (view.cost(j) != 0.0) return null
    var continuous = -1
    for (j in 0 until view.n) {
        if (view.cost(j) == 0.0 || view.integral(j)) continue
        if (continuous >= 0) return null
        continuous = j
    }
    val extFrac = external - round(external)
    if (continuous < 0) return directIntegralObjective(view, scale, constant, extFrac)
    return equalityIntegralObjective(view, continuous, scale, constant, extFrac, cancellation)
}

@Suppress("ReturnCount")
private fun directIntegralObjective(
    view: FloatEvidenceModel,
    scale: Double,
    constant: Double,
    extFrac: Double,
): IntArray? {
    val arith = ExactDoubleArithmetic()
    val base = constant / scale
    if (!base.isFinite() || abs(base) >= INTEGRAL_DOUBLE_LIMIT) return null
    if (scale != 1.0 && (arith.product(base, scale) != constant || arith.rounded)) return null
    val baseFrac = base - round(base)
    val constArith = ExactDoubleArithmetic()
    var constSum = constArith.sum(baseFrac, extFrac)
    for (j in 0 until view.n) {
        val c = view.cost(j)
        if (c == 0.0) continue
        val intCost = exactScaledInteger(c, scale, arith)
        if (intCost.isNaN()) return null
        val origin = view.origin(j)
        if (origin == 0.0) continue
        if (!origin.isFinite() || abs(origin) >= INTEGRAL_DOUBLE_LIMIT) return null
        val originFrac = origin - round(origin)
        if (originFrac != 0.0) {
            constSum = constArith.sum(constSum, -constArith.product(intCost, originFrac))
        }
    }
    return if (!constArith.rounded && exactFloatInteger(constSum)) EMPTY_INTEGRAL_ROWS else null
}

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private fun equalityIntegralObjective(
    view: FloatEvidenceModel,
    objective: Int,
    scale: Double,
    constant: Double,
    extFrac: Double,
    cancellation: ExecutionControl,
): IntArray? {
    val stride = PollStride()
    val objCost = view.cost(objective)
    var count = 0
    view.forEachInColumn(objective) { row, a ->
        if (a != 0.0) {
            val fixed = view.globalEqualitySlack(row)
            if (fixed != null && fixed.isFinite()) count++
        }
    }
    if (count == 0) return null
    val rows = IntArray(count)
    val aObjs = DoubleArray(count)
    val fixedSlacks = DoubleArray(count)
    val rowToCandidate = IntArray(view.m) { -1 }
    var filled = 0
    view.forEachInColumn(objective) { row, a ->
        if (a != 0.0) {
            val fixed = view.globalEqualitySlack(row)
            if (fixed != null && fixed.isFinite()) {
                rows[filled] = row
                aObjs[filled] = a
                fixedSlacks[filled] = fixed
                rowToCandidate[row] = filled
                filled++
            }
        }
    }
    val arith = ExactDoubleArithmetic()
    val valid = BooleanArray(count) { true }
    val constSum = DoubleArray(count)
    val constRounded = BooleanArray(count)
    var active = 0
    for (k in 0 until count) {
        if (stride.due(1L) && cancellation()) return null
        val rhs = view.rhs(rows[k])
        val fixed = fixedSlacks[k]
        val mExact = exactFloatInteger(objCost) && (aObjs[k] == 1.0 || aObjs[k] == -1.0)
        if (!rhs.isFinite()) {
            valid[k] = false
            continue
        }
        if (scale == 1.0 && mExact && exactFloatInteger(constant) &&
            exactFloatInteger(rhs) && exactFloatInteger(fixed)
        ) {
            constSum[k] = extFrac
            constRounded[k] = false
        } else {
            val base = exactEqualityBase(constant, objCost, aObjs[k], rhs, fixed, scale, arith)
            if (base.isNaN()) {
                valid[k] = false
                continue
            }
            val baseFrac = base - round(base)
            arith.reset()
            constSum[k] = arith.sum(baseFrac, extFrac)
            constRounded[k] = arith.rounded
        }
        active++
    }
    if (active == 0) return null
    val coeffs = DoubleArray(count)
    val coeffsRounded = BooleanArray(count)
    val touchedStamp = IntArray(count)
    val touched = IntArrayList()
    var stamp = 0
    fun checkCandidate(k: Int, c: Double, integral: Boolean, origin: Double) {
        if (!valid[k]) return
        if (coeffsRounded[k]) {
            valid[k] = false
            active--
            return
        }
        val a = coeffs[k]
        if (a == 0.0 && c == 0.0) return
        if (!integral) {
            valid[k] = false
            active--
            return
        }
        val intCost = exactEqualityScaledInteger(c, a, objCost, aObjs[k], scale, arith)
        if (intCost.isNaN()) {
            valid[k] = false
            active--
            return
        }
        if (intCost != 0.0 && origin != 0.0) {
            if (!origin.isFinite() || abs(origin) >= INTEGRAL_DOUBLE_LIMIT) {
                valid[k] = false
                active--
                return
            }
            val originFrac = origin - round(origin)
            if (originFrac != 0.0 && !constRounded[k]) {
                arith.reset()
                constSum[k] = arith.sum(constSum[k], -arith.product(intCost, originFrac))
                if (arith.rounded) constRounded[k] = true
            }
        }
    }
    for (j in 0 until view.n) {
        if (j == objective) continue
        if (stride.due(1L) && cancellation()) return null
        stamp++
        touched.clear()
        view.forEachInColumn(j) { row, a ->
            val k = rowToCandidate[row]
            if (k >= 0 && valid[k]) {
                if (touchedStamp[k] != stamp) {
                    touchedStamp[k] = stamp
                    touched.add(k)
                    coeffs[k] = a
                    coeffsRounded[k] = !a.isFinite()
                } else if (!coeffsRounded[k]) {
                    arith.reset()
                    coeffs[k] = arith.sum(coeffs[k], a)
                    if (arith.rounded) coeffsRounded[k] = true
                }
            }
        }
        val c = view.cost(j)
        val integral = view.integral(j)
        val origin = view.origin(j)
        if (c == 0.0) {
            for (idx in 0 until touched.size) {
                if (stride.due(1L) && cancellation()) return null
                checkCandidate(touched[idx], 0.0, integral, origin)
            }
        } else {
            for (k in 0 until count) {
                if (stride.due(1L) && cancellation()) return null
                checkCandidate(k, c, integral, origin)
            }
        }
        for (idx in 0 until touched.size) {
            val k = touched[idx]
            coeffs[k] = 0.0
            coeffsRounded[k] = false
        }
        if (active == 0) return null
    }
    for (k in 0 until count) {
        if (valid[k] && !constRounded[k] && exactFloatInteger(constSum[k])) return intArrayOf(rows[k])
    }
    return null
}
