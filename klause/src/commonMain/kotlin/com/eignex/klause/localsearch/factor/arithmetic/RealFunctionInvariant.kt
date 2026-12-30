package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.REAL_EXACT_ROUNDING_TOLERANCE
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.arithmetic.realResidualUnit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.compressViolation
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.acos
import kotlin.math.acosh
import kotlin.math.asin
import kotlin.math.asinh
import kotlin.math.atan
import kotlin.math.atanh
import kotlin.math.cos
import kotlin.math.cosh
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.ln
import kotlin.math.log10
import kotlin.math.log2
import kotlin.math.pow
import kotlin.math.round
import kotlin.math.sin
import kotlin.math.sinh
import kotlin.math.sqrt
import kotlin.math.tan
import kotlin.math.tanh

@Suppress("CyclomaticComplexMethod")
internal fun evaluateRealFunction(kind: RealFunction.Kind, arg0: Double, arg1: Double = 0.0): Double {
    if (!arg0.isFinite()) return Double.NaN
    return when (kind) {
        RealFunction.Kind.SQRT -> if (arg0 >= 0.0) sqrt(arg0) else Double.NaN
        RealFunction.Kind.EXP -> exp(arg0)
        RealFunction.Kind.LN -> if (arg0 > 0.0) ln(arg0) else Double.NaN
        RealFunction.Kind.LOG2 -> if (arg0 > 0.0) log2(arg0) else Double.NaN
        RealFunction.Kind.LOG10 -> if (arg0 > 0.0) log10(arg0) else Double.NaN
        RealFunction.Kind.SIN -> sin(arg0)
        RealFunction.Kind.COS -> cos(arg0)
        RealFunction.Kind.TAN -> tan(arg0)
        RealFunction.Kind.ASIN -> if (arg0 in -1.0..1.0) asin(arg0) else Double.NaN
        RealFunction.Kind.ACOS -> if (arg0 in -1.0..1.0) acos(arg0) else Double.NaN
        RealFunction.Kind.ATAN -> atan(arg0)
        RealFunction.Kind.SINH -> sinh(arg0)
        RealFunction.Kind.COSH -> cosh(arg0)
        RealFunction.Kind.TANH -> tanh(arg0)
        RealFunction.Kind.ASINH -> asinh(arg0)
        RealFunction.Kind.ACOSH -> if (arg0 >= 1.0) acosh(arg0) else Double.NaN
        RealFunction.Kind.ATANH -> if (arg0 > -1.0 && arg0 < 1.0) atanh(arg0) else Double.NaN
        RealFunction.Kind.LOGISTIC -> evaluateLogistic(arg0)
        RealFunction.Kind.POW -> evaluateBinaryPow(arg0, arg1)
    }
}

@Suppress("CyclomaticComplexMethod")
internal fun derivativeRealFunction(
    kind: RealFunction.Kind,
    operandIndex: Int,
    arg0: Double,
    arg1: Double = 0.0,
): Double {
    if (!arg0.isFinite()) return Double.NaN
    return when (kind) {
        RealFunction.Kind.SQRT -> if (arg0 > 0.0) 0.5 / sqrt(arg0) else Double.NaN
        RealFunction.Kind.EXP -> exp(arg0)
        RealFunction.Kind.LN -> if (arg0 > 0.0) 1.0 / arg0 else Double.NaN
        RealFunction.Kind.LOG2 -> if (arg0 > 0.0) 1.0 / (arg0 * LN_2) else Double.NaN
        RealFunction.Kind.LOG10 -> if (arg0 > 0.0) 1.0 / (arg0 * LN_10) else Double.NaN
        RealFunction.Kind.SIN -> cos(arg0)
        RealFunction.Kind.COS -> -sin(arg0)
        RealFunction.Kind.TAN -> {
            val c = cos(arg0)
            if (c == 0.0) Double.NaN else 1.0 / (c * c)
        }
        RealFunction.Kind.ASIN -> if (abs(arg0) < 1.0) 1.0 / sqrt(1.0 - arg0 * arg0) else Double.NaN
        RealFunction.Kind.ACOS -> if (abs(arg0) < 1.0) -1.0 / sqrt(1.0 - arg0 * arg0) else Double.NaN
        RealFunction.Kind.ATAN -> 1.0 / (1.0 + arg0 * arg0)
        RealFunction.Kind.SINH -> cosh(arg0)
        RealFunction.Kind.COSH -> sinh(arg0)
        RealFunction.Kind.TANH -> {
            val t = tanh(arg0)
            1.0 - t * t
        }
        RealFunction.Kind.ASINH -> 1.0 / sqrt(1.0 + arg0 * arg0)
        RealFunction.Kind.ACOSH -> if (arg0 > 1.0) 1.0 / sqrt(arg0 * arg0 - 1.0) else Double.NaN
        RealFunction.Kind.ATANH -> if (abs(arg0) < 1.0) 1.0 / (1.0 - arg0 * arg0) else Double.NaN
        RealFunction.Kind.LOGISTIC -> {
            val s = evaluateLogistic(arg0)
            s * (1.0 - s)
        }
        RealFunction.Kind.POW -> derivativeBinaryPow(operandIndex, arg0, arg1)
    }
}

@Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList")
internal fun proposeRealFunctionInverseTargets(
    kind: RealFunction.Kind,
    arg0: Double,
    arg1: Double,
    targetResult: Double,
    solveTolerance: Double,
    offer: (operandIndex: Int, targetValue: Double) -> Unit,
) {
    if (!targetResult.isFinite()) return
    when (kind) {
        RealFunction.Kind.SQRT -> {
            if (targetResult >= 0.0) offer(0, targetResult * targetResult)
            if (arg0 < 0.0) offer(0, 0.0)
        }
        RealFunction.Kind.EXP -> if (targetResult > 0.0) offer(0, ln(targetResult))
        RealFunction.Kind.LN -> {
            offer(0, exp(targetResult))
            if (arg0 <= 0.0) offer(0, domainInteriorStep(solveTolerance))
        }
        RealFunction.Kind.LOG2 -> {
            offer(0, 2.0.pow(targetResult))
            if (arg0 <= 0.0) offer(0, domainInteriorStep(solveTolerance))
        }
        RealFunction.Kind.LOG10 -> {
            offer(0, 10.0.pow(targetResult))
            if (arg0 <= 0.0) offer(0, domainInteriorStep(solveTolerance))
        }
        RealFunction.Kind.SIN -> proposeSinInverse(arg0, targetResult, offer)
        RealFunction.Kind.COS -> proposeCosInverse(arg0, targetResult, offer)
        RealFunction.Kind.TAN -> proposeTanInverse(arg0, targetResult, offer)
        RealFunction.Kind.ASIN -> {
            if (abs(targetResult) <= HALF_PI) offer(0, sin(targetResult))
            if (abs(arg0) > 1.0) offer(0, arg0.coerceIn(-1.0, 1.0))
        }
        RealFunction.Kind.ACOS -> {
            if (targetResult in 0.0..PI) offer(0, cos(targetResult))
            if (abs(arg0) > 1.0) offer(0, arg0.coerceIn(-1.0, 1.0))
        }
        RealFunction.Kind.ATAN -> if (abs(targetResult) < HALF_PI) offer(0, tan(targetResult))
        RealFunction.Kind.SINH -> offer(0, asinh(targetResult))
        RealFunction.Kind.COSH -> if (targetResult >= 1.0) {
            val root = acosh(targetResult)
            offer(0, root)
            if (root > 0.0) offer(0, -root)
        }
        RealFunction.Kind.TANH -> if (targetResult > -1.0 && targetResult < 1.0) offer(0, atanh(targetResult))
        RealFunction.Kind.ASINH -> offer(0, sinh(targetResult))
        RealFunction.Kind.ACOSH -> {
            if (targetResult >= 0.0) offer(0, cosh(targetResult))
            if (arg0 < 1.0) offer(0, 1.0)
        }
        RealFunction.Kind.ATANH -> {
            offer(0, tanh(targetResult))
            if (abs(arg0) >= 1.0) {
                val boundary = 1.0 - domainInteriorStep(solveTolerance)
                offer(0, if (arg0 >= 0.0) boundary else -boundary)
            }
        }
        RealFunction.Kind.LOGISTIC -> if (targetResult > 0.0 && targetResult < 1.0) {
            offer(0, ln(targetResult / (1.0 - targetResult)))
        }
        RealFunction.Kind.POW -> proposeBinaryPowInverse(arg0, arg1, targetResult, solveTolerance, offer)
    }
}

internal class RealFunctionInvariant(
    private val factor: RealFunction,
) : RealScoreInvariant() {
    private val kind = factor.kind
    private val arg0 = factor.arguments[0]
    private val arg1 = if (factor.arguments.size > 1) factor.arguments[1] else -1
    private val result = factor.result

    override fun score(state: LocalSearchState, changed: Int, value: Double): Int {
        fun read(id: Int): Double = if (id == changed) value else state.assignment.realValue(id)
        val a0 = read(arg0)
        val a1 = if (arg1 >= 0) read(arg1) else 0.0
        val out = read(result)
        val expected = evaluateRealFunction(kind, a0, a1)
        if (!expected.isFinite()) {
            val shortfall = domainShortfall(kind, a0, a1, state.realSolveTolerance)
            return if (shortfall > 0.0 && shortfall.isFinite()) {
                // Keep out-of-domain states above any in-domain violation while preserving slope toward the domain.
                val base = numericalEqualityDegree(0.0, shortfall, state.violationSoftCap, state.realSolveTolerance)
                compressViolation(base.toLong() + state.violationSoftCap.toLong() + 1L, state.violationSoftCap)
            } else {
                compressViolation(Long.MAX_VALUE, state.violationSoftCap)
            }
        }
        return numericalEqualityDegree(expected, out, state.violationSoftCap, state.realSolveTolerance)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val a0 = state.assignment.realValue(arg0)
        val a1 = if (arg1 >= 0) state.assignment.realValue(arg1) else 0.0
        val out = state.assignment.realValue(result)
        val before = score(state)
        if (before == 0) return
        fun propose(variable: Int, value: Double) = sink.propose(state, variable, value, maximumScore = before - 1)
        val expected = evaluateRealFunction(kind, a0, a1)
        if (expected.isFinite()) propose(result, expected)
        proposeRealFunctionInverseTargets(kind, a0, a1, out, state.realSolveTolerance) { idx, target ->
            val variable = if (idx == 0) arg0 else arg1
            if (variable >= 0) propose(variable, target)
        }
    }
}

private fun evaluateLogistic(x: Double): Double = if (x >= 0.0) {
    1.0 / (1.0 + exp(-x))
} else {
    val e = exp(x)
    e / (1.0 + e)
}

private fun evaluateBinaryPow(a: Double, b: Double): Double {
    if (!b.isFinite()) return Double.NaN
    if (a == 0.0 && b < 0.0) return Double.NaN
    if (a < 0.0 && b != floor(b)) return Double.NaN
    return a.pow(b)
}

private fun derivativeBinaryPow(operandIndex: Int, a: Double, b: Double): Double {
    if (!b.isFinite()) return Double.NaN
    return if (operandIndex == 0) {
        when {
            b == 0.0 -> 0.0
            a == 0.0 && b < 1.0 -> Double.NaN
            a < 0.0 && b != floor(b) -> Double.NaN
            else -> b * a.pow(b - 1.0)
        }
    } else {
        if (a > 0.0) a.pow(b) * ln(a) else Double.NaN
    }
}

private fun domainShortfall(kind: RealFunction.Kind, arg0: Double, arg1: Double, solveTolerance: Double): Double {
    if (!arg0.isFinite()) return Double.POSITIVE_INFINITY
    val step = domainInteriorStep(solveTolerance)
    return when (kind) {
        RealFunction.Kind.SQRT -> if (arg0 < 0.0) -arg0 else 0.0
        RealFunction.Kind.LN, RealFunction.Kind.LOG2, RealFunction.Kind.LOG10 ->
            if (arg0 <= 0.0) step - arg0 else 0.0
        RealFunction.Kind.ASIN, RealFunction.Kind.ACOS ->
            if (abs(arg0) > 1.0) abs(arg0) - 1.0 else 0.0
        RealFunction.Kind.ACOSH -> if (arg0 < 1.0) 1.0 - arg0 else 0.0
        RealFunction.Kind.ATANH -> if (abs(arg0) >= 1.0) abs(arg0) - (1.0 - step) else 0.0
        RealFunction.Kind.POW -> when {
            !arg1.isFinite() -> Double.POSITIVE_INFINITY
            arg0 == 0.0 && arg1 < 0.0 -> step
            arg0 < 0.0 && arg1 != floor(arg1) -> minOf(-arg0 + step, abs(arg1 - round(arg1)))
            else -> 0.0
        }
        else -> 0.0
    }
}

private fun domainInteriorStep(solveTolerance: Double): Double =
    maxOf(REAL_EXACT_ROUNDING_TOLERANCE, realResidualUnit(solveTolerance))

private fun proposeSinInverse(currentX: Double, targetY: Double, offer: (Int, Double) -> Unit) {
    if (targetY !in -1.0..1.0) return
    val principal = asin(targetY)
    val mirror = PI - principal
    val k1 = if (currentX.isFinite()) round((currentX - principal) / TWO_PI) else 0.0
    val k2 = if (currentX.isFinite()) round((currentX - mirror) / TWO_PI) else 0.0
    offer(0, principal + k1 * TWO_PI)
    offer(0, mirror + k2 * TWO_PI)
    if (k1 != 0.0) offer(0, principal)
}

private fun proposeCosInverse(currentX: Double, targetY: Double, offer: (Int, Double) -> Unit) {
    if (targetY !in -1.0..1.0) return
    val principal = acos(targetY)
    val k1 = if (currentX.isFinite()) round((currentX - principal) / TWO_PI) else 0.0
    val k2 = if (currentX.isFinite()) round((currentX + principal) / TWO_PI) else 0.0
    offer(0, principal + k1 * TWO_PI)
    if (principal > 0.0) offer(0, -principal + k2 * TWO_PI)
    if (k1 != 0.0) offer(0, principal)
}

private fun proposeTanInverse(currentX: Double, targetY: Double, offer: (Int, Double) -> Unit) {
    val principal = atan(targetY)
    val k = if (currentX.isFinite()) round((currentX - principal) / PI) else 0.0
    offer(0, principal + k * PI)
    if (k != 0.0) offer(0, principal)
}

private fun proposeBinaryPowInverse(
    a: Double,
    b: Double,
    targetY: Double,
    solveTolerance: Double,
    offer: (Int, Double) -> Unit,
) {
    if (b.isFinite() && b != 0.0) {
        val integralB = b == floor(b) && abs(b) < Long.MAX_VALUE.toDouble()
        val evenB = integralB && (b.toLong() and 1L) == 0L
        if (targetY >= 0.0) {
            val root = targetY.pow(1.0 / b)
            offer(0, root)
            if (evenB && root > 0.0) offer(0, -root)
        } else if (integralB && !evenB) {
            offer(0, -(-targetY).pow(1.0 / b))
        }
    }
    if (a > 0.0 && a != 1.0 && targetY > 0.0) {
        offer(1, ln(targetY) / ln(a))
    }
    if (a < 0.0 && b.isFinite() && b != floor(b)) {
        offer(1, round(b))
        offer(0, abs(a))
    } else if (a == 0.0 && b < 0.0) {
        offer(0, domainInteriorStep(solveTolerance))
        offer(1, 0.0)
    }
}

private const val TWO_PI: Double = 2.0 * PI
private const val HALF_PI: Double = 0.5 * PI
private val LN_2: Double = ln(2.0)
private val LN_10: Double = ln(10.0)
