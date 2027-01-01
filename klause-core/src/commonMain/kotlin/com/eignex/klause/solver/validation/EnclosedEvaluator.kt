package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.outwardAddLower
import com.eignex.klause.util.outwardAddUpper
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.powerBySquaring
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// A value enclosed in an outward binary64 box, with an optional exact rational companion and IEEE signed-zero state.
@InternalKlauseApi
data class EnclosedValue(
    val box: RealBox,
    val exact: BigFraction? = null,
    val negativeZero: Boolean? = false,
) {
    fun isCertainZero(): Boolean = exact?.isZero ?: (box.isPoint && box.lower == 0.0)
    fun mayBeZero(): Boolean = exact?.isZero ?: (0.0 in box)
    fun zeroSign(): Boolean? = if (isCertainZero()) negativeZero else if (mayBeZero()) null else false
    fun negatedZeroSign(): Boolean? = if (isCertainZero()) negativeZero?.not() else if (mayBeZero()) null else false

    fun signNegative(): Boolean? = when {
        exact != null -> if (exact.signum() < 0) true else if (exact.signum() > 0) false else negativeZero
        box.upper < 0.0 -> true
        box.lower > 0.0 -> false
        box.isPoint && box.lower == 0.0 -> negativeZero
        else -> null
    }

    @InternalKlauseApi
    companion object {
        val ZERO = EnclosedValue(RealBox.ZERO, BigFraction.ZERO, false)
    }
}

@InternalKlauseApi
sealed interface EnclosedEvalResult {
    @InternalKlauseApi
    data class Value(val value: EnclosedValue) : EnclosedEvalResult

    @InternalKlauseApi
    data object Indeterminate : EnclosedEvalResult

    @InternalKlauseApi
    data object Undefined : EnclosedEvalResult
}

@InternalKlauseApi
enum class KleeneTruth { TRUE, FALSE, INDETERMINATE, UNDEFINED }

internal fun kleeneOr(a: KleeneTruth, b: KleeneTruth): KleeneTruth = when {
    a == KleeneTruth.UNDEFINED || b == KleeneTruth.UNDEFINED -> KleeneTruth.UNDEFINED
    a == KleeneTruth.TRUE || b == KleeneTruth.TRUE -> KleeneTruth.TRUE
    a == KleeneTruth.INDETERMINATE || b == KleeneTruth.INDETERMINATE -> KleeneTruth.INDETERMINATE
    else -> KleeneTruth.FALSE
}

internal fun kleeneAnd(a: KleeneTruth, b: KleeneTruth): KleeneTruth = when {
    a == KleeneTruth.UNDEFINED || b == KleeneTruth.UNDEFINED -> KleeneTruth.UNDEFINED
    a == KleeneTruth.FALSE || b == KleeneTruth.FALSE -> KleeneTruth.FALSE
    a == KleeneTruth.INDETERMINATE || b == KleeneTruth.INDETERMINATE -> KleeneTruth.INDETERMINATE
    else -> KleeneTruth.TRUE
}

@InternalKlauseApi
fun kleeneNot(a: KleeneTruth): KleeneTruth = when (a) {
    KleeneTruth.TRUE -> KleeneTruth.FALSE
    KleeneTruth.FALSE -> KleeneTruth.TRUE
    else -> a
}

// A point only for a binary64 value, and never across zero. A decimal can lie outside the binary64 range.
internal fun rationalBoxEnclosure(value: BigFraction): RealBox {
    val near = value.toDouble()
    return when {
        BigFraction.ofDouble(near) == value -> RealBox.point(near)
        value.signum() > 0 -> RealBox(near.nextDown().coerceAtLeast(0.0), near.nextUp())
        else -> RealBox(near.nextDown(), near.nextUp().coerceAtMost(0.0))
    }
}

@InternalKlauseApi
fun BigFraction.boundedExact(): BigFraction? = takeIf { maxBitLength() <= ENCLOSED_EXACT_MAX_BITS }

// Evaluates algebraic, piecewise, power, and transcendental expressions over outward boxes paired with exact rationals.
@InternalKlauseApi
@Suppress("TooManyFunctions")
class EnclosedArithmetic(
    val exactLiterals: Boolean,
    val checkpoint: (Long) -> Unit,
) {
    fun retainExact(value: BigFraction): BigFraction? = if (exactLiterals) value else value.boundedExact()

    fun constant(value: BigFraction, negativeZero: Boolean = false): EnclosedValue =
        EnclosedValue(rationalBoxEnclosure(value), retainExact(value), negativeZero)

    fun sumValue(box: RealBox, exact: BigFraction?): EnclosedValue =
        EnclosedValue(box, exact, if (mayBeZero(box, exact)) null else false)

    fun exactAdd(a: BigFraction?, b: BigFraction?): BigFraction? = combined(a, b) { x, y -> x + y }
    fun exactSub(a: BigFraction?, b: BigFraction?): BigFraction? = combined(a, b) { x, y -> x - y }
    fun exactMul(a: BigFraction?, b: BigFraction?): BigFraction? = combined(a, b) { x, y ->
        if (exactLiterals && operandBits(x, y) > Int.MAX_VALUE) null else x * y
    }

    fun exactDiv(a: BigFraction?, b: BigFraction?): BigFraction? =
        if (a == null || b == null || b.isZero) null else exactMul(a, b.reciprocal())

    fun exactIntPower(base: BigFraction?, exp: Int): BigFraction? {
        if (base == null) return null
        if (!exactLiterals && (exp < -ENCLOSED_EXACT_MAX_POWER_EXPONENT || exp > ENCLOSED_EXACT_MAX_POWER_EXPONENT)) {
            return null
        }
        if (exp == 0) return BigFraction.ONE
        if (exp < 0) return if (base.isZero || exp == Int.MIN_VALUE) null else exactIntPower(base.reciprocal(), -exp)
        return powerBySquaring(base, BigFraction.ONE, exp, step = { checkpoint(1L) }) { a, b ->
            exactMul(a, b) ?: return null
        }
    }

    fun addScaledBox(acc: RealBox, coefficient: BigFraction, term: RealBox): RealBox =
        acc.plusOutward(rationalBoxEnclosure(coefficient).timesOutward(term))

    fun addScaledExact(acc: BigFraction?, coefficient: BigFraction, term: BigFraction?): BigFraction? =
        exactAdd(acc, exactMul(coefficient, term))

    fun sum(values: List<EnclosedValue>): EnclosedEvalResult {
        var acc = RealBox.ZERO
        var exact: BigFraction? = BigFraction.ZERO
        val signs = ArrayList<Boolean?>(values.size)
        for (v in values) {
            acc = acc.plusOutward(v.box)
            exact = exactAdd(exact, v.exact)
            signs.add(v.zeroSign())
        }
        return EnclosedEvalResult.Value(EnclosedValue(acc, exact, allNegativeZero(signs, mayBeZero(acc, exact))))
    }

    fun subtract(a: EnclosedValue, b: EnclosedValue): EnclosedEvalResult {
        val diff = a.box.minusOutward(b.box)
        val ex = exactSub(a.exact, b.exact)
        val nz = allNegativeZero(listOf(a.zeroSign(), b.negatedZeroSign()), mayBeZero(diff, ex))
        return EnclosedEvalResult.Value(EnclosedValue(diff, ex, nz))
    }

    fun multiply(a: EnclosedValue, b: EnclosedValue): EnclosedEvalResult {
        val prod = a.box.timesOutward(b.box)
        val ex = exactMul(a.exact, b.exact)
        return EnclosedEvalResult.Value(EnclosedValue(prod, ex, productZeroSign(a, b, mayBeZero(prod, ex))))
    }

    fun divide(a: EnclosedValue, b: EnclosedValue): EnclosedEvalResult {
        if (b.exact != null) {
            if (b.exact.isZero) return EnclosedEvalResult.Undefined
        } else if (0.0 in b.box) {
            return if (b.box.isPoint) EnclosedEvalResult.Undefined else EnclosedEvalResult.Indeterminate
        }
        val ex = exactDiv(a.exact, b.exact)
        if (ex != null) {
            val value = EnclosedValue(rationalBoxEnclosure(ex), ex, productZeroSign(a, b, ex.isZero))
            return EnclosedEvalResult.Value(value)
        }
        val q = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Quotient, listOf(a.box, b.box))
        return imageResult(q) { productZeroSign(a, b, 0.0 in q) }
    }

    fun positiveDifference(a: EnclosedValue, b: EnclosedValue): EnclosedEvalResult {
        val diff = a.box.minusOutward(b.box)
        val exDiff = exactSub(a.exact, b.exact)?.let { if (it.signum() > 0) it else BigFraction.ZERO }
        val resBox = RealBox(maxOf(0.0, diff.lower), maxOf(0.0, diff.upper))
        val nz = allNegativeZero(listOf(a.zeroSign(), b.negatedZeroSign()), mayBeZero(resBox, exDiff))
        return EnclosedEvalResult.Value(EnclosedValue(resBox, exDiff, nz))
    }

    fun floorOf(a: EnclosedValue): EnclosedEvalResult = EnclosedEvalResult.Value(
        EnclosedValue(RealBox(floor(a.box.lower), floor(a.box.upper)), a.exact?.floor()),
    )

    fun absOf(a: EnclosedValue): EnclosedEvalResult = EnclosedEvalResult.Value(
        EnclosedValue(NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Abs, listOf(a.box)),
            a.exact?.abs(), a.zeroSign()),
    )

    fun negate(a: EnclosedValue): EnclosedEvalResult =
        EnclosedEvalResult.Value(EnclosedValue(a.box.negate(), a.exact?.negated(), a.negatedZeroSign()))

    fun square(a: EnclosedValue): EnclosedEvalResult {
        val ex = exactMul(a.exact, a.exact)
        if (ex != null) return EnclosedEvalResult.Value(EnclosedValue(rationalBoxEnclosure(ex), ex))
        return imageResult(NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Square, listOf(a.box))) { false }
    }

    fun atan2(y: EnclosedValue, x: EnclosedValue): EnclosedEvalResult {
        val op = NonlinearOperator.Atan2(y.negativeZero, x.negativeZero)
        val img = NonlinearFunctionTable.forwardNumerical(op, listOf(y.box, x.box))
        if (img.isEmpty) return EnclosedEvalResult.Undefined
        return EnclosedEvalResult.Value(
            EnclosedValue(img, null, allNegativeZero(listOf(y.zeroSign(), x.signNegative()?.not()), 0.0 in img)),
        )
    }

    fun applyExtremum(items: List<EnclosedValue>, maximum: Boolean): EnclosedEvalResult {
        var extreme: BigFraction? = null
        var allExact = true
        for (v in items) {
            if (allExact && v.exact != null) {
                extreme = when {
                    extreme == null -> v.exact
                    maximum -> maxOf(extreme, v.exact)
                    else -> minOf(extreme, v.exact)
                }
            } else allExact = false
        }
        val op = if (maximum) NonlinearOperator.Maximum(items.size) else NonlinearOperator.Minimum(items.size)
        val resBox = NonlinearFunctionTable.forwardNumerical(op, items.map { it.box })
        val ex = if (allExact) extreme else null
        return EnclosedEvalResult.Value(EnclosedValue(resBox, ex, extremumZeroSign(items, resBox, ex)))
    }

    fun applyUnary(op: NonlinearOperator, v: EnclosedValue): EnclosedEvalResult {
        // Certify domain membership before calling the propagation-oriented table, which clips undefined tails.
        checkUnaryDomain(op, v)?.let { return it }
        val img = NonlinearFunctionTable.forwardNumerical(op, listOf(v.box))
        val preservesZeroSign = op in ZERO_SIGN_PRESERVING_OPS
        return imageResult(img) {
            if (!preservesZeroSign || 0.0 !in img) false else if (v.isCertainZero()) v.negativeZero else null
        }
    }

    fun evalPiecewise(slopes: List<BigFraction>, breaks: List<BigFraction>, xVal: EnclosedValue): EnclosedEvalResult {
        var boxAcc = rationalBoxEnclosure(slopes[0]).timesOutward(xVal.box)
        val xv = xVal.exact
        var exactAcc: BigFraction? = exactMul(slopes[0], xv)
        for (i in breaks.indices) {
            val bp = breaks[i]
            val dsBox = rationalBoxEnclosure(slopes[i + 1]).minusOutward(rationalBoxEnclosure(slopes[i]))
            val xMinusBp = xVal.box.minusOutward(rationalBoxEnclosure(bp))
            val hingeBox = RealBox(maxOf(xMinusBp.lower, 0.0), maxOf(xMinusBp.upper, 0.0))
                .minusOutward(rationalBoxEnclosure(maxOf(bp.negated(), BigFraction.ZERO)))
            boxAcc = boxAcc.plusOutward(dsBox.timesOutward(hingeBox))
            if (exactAcc != null && xv != null) {
                val ds = exactSub(slopes[i + 1], slopes[i])
                val diff = exactSub(xv, bp)
                val leftHinge = diff?.let { if (it.signum() > 0) it else BigFraction.ZERO }
                val rightHinge = maxOf(bp.negated(), BigFraction.ZERO)
                exactAcc = exactAdd(exactAcc, exactMul(ds, exactSub(leftHinge, rightHinge)))
            }
        }
        return EnclosedEvalResult.Value(sumValue(boxAcc, exactAcc))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun evalPower(a: EnclosedValue, b: EnclosedValue): EnclosedEvalResult {
        val isIntegerExp = when {
            b.exact != null -> b.exact.isInteger
            b.box.isPoint && b.box.lower.isFinite() && abs(b.box.lower) <= MAX_EXACT_INTEGER_DOUBLE ->
                floor(b.box.lower) == b.box.lower
            else -> false
        }
        if (isIntegerExp) {
            val intExp = when {
                b.exact != null -> b.exact.toLongExactOrNull()?.takeIf { it in Int.MIN_VALUE..Int.MAX_VALUE }?.toInt()
                b.box.lower in Int.MIN_VALUE.toDouble()..Int.MAX_VALUE.toDouble() -> b.box.lower.toInt()
                else -> null
            }
            val expNegative = b.exact?.let { it.signum() < 0 } ?: (b.box.lower < 0.0)
            if (expNegative) {
                if (a.exact != null && a.exact.isZero) return EnclosedEvalResult.Undefined
                if (a.exact == null && 0.0 in a.box) {
                    return if (a.box.isPoint) EnclosedEvalResult.Undefined else EnclosedEvalResult.Indeterminate
                }
            }
            if (intExp != null) {
                val nz = if (intExp > 0 && (intExp and 1) == 1 && a.mayBeZero()) a.negativeZero else false
                val ex = exactIntPower(a.exact, intExp)
                if (ex != null) return EnclosedEvalResult.Value(EnclosedValue(rationalBoxEnclosure(ex), ex, nz))
                return imageResult(
                    NonlinearFunctionTable.forwardNumerical(NonlinearOperator.IntPower(intExp), listOf(a.box)),
                ) { nz }
            }
            // Large integer exponent outside Int range: preserve negative-base integer semantics.
            val exactLarge = if (a.exact != null && b.exact != null) {
                val even = (b.exact.num.toString().last().digitToInt() and 1) == 0
                when (a.exact) {
                    BigFraction.ZERO -> BigFraction.ZERO
                    BigFraction.ONE -> BigFraction.ONE
                    BigFraction.MINUS_ONE -> if (even) BigFraction.ONE else BigFraction.MINUS_ONE
                    else -> null
                }
            } else null
            val nz = if (!expNegative && a.mayBeZero()) {
                val odd = b.exact?.let { (it.num.toString().last().digitToInt() and 1) == 1 }
                    ?: (abs(b.box.lower) <= 1e15 && b.box.lower % 2.0 != 0.0)
                if (odd) a.negativeZero else false
            } else false
            if (exactLarge != null) {
                return EnclosedEvalResult.Value(EnclosedValue(rationalBoxEnclosure(exactLarge), exactLarge, nz))
            }
            // An exponent known only to an interval leaves the parity, and with it the sign, open.
            if (a.box.lower < 0.0 && !b.box.isPoint) return EnclosedEvalResult.Indeterminate
            return imageResult(
                NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(a.box, b.box)),
            ) { nz }
        }
        // Non-integer or non-point exponent: certify base >= 0 (and base > 0 when exponent < 0).
        val expMayBeInteger = b.exact == null && ceil(b.box.lower) <= floor(b.box.upper)
        if (a.exact != null) {
            if (a.exact.signum() < 0) {
                return if (expMayBeInteger) EnclosedEvalResult.Indeterminate else EnclosedEvalResult.Undefined
            }
            if (a.exact.isZero) {
                if (b.exact != null && b.exact.signum() < 0) return EnclosedEvalResult.Undefined
                if (b.exact == null && b.box.upper < 0.0) return EnclosedEvalResult.Undefined
                if (b.exact == null && b.box.lower < 0.0) return EnclosedEvalResult.Indeterminate
            }
        } else {
            if (a.box.upper < 0.0) {
                return if (expMayBeInteger) EnclosedEvalResult.Indeterminate else EnclosedEvalResult.Undefined
            }
            if (a.box.lower < 0.0 || (a.box.lower == 0.0 && b.box.lower < 0.0)) {
                return EnclosedEvalResult.Indeterminate
            }
        }
        val p = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.VariablePower, listOf(a.box, b.box))
        return imageResult(p) { if (a.negativeZero != false && 0.0 in p) null else false }
    }

    private fun operandBits(a: BigFraction, b: BigFraction): Long =
        a.maxBitLength().toLong() + b.maxBitLength().toLong()

    private inline fun combined(
        a: BigFraction?,
        b: BigFraction?,
        combine: (BigFraction, BigFraction) -> BigFraction?,
    ): BigFraction? {
        if (a == null || b == null) return null
        if (exactLiterals) checkpoint(maxOf(1L, operandBits(a, b) / Long.SIZE_BITS))
        return combine(a, b)?.let { retainExact(it) }
    }
}

@InternalKlauseApi
fun truthOfEnclosed(v: EnclosedValue): KleeneTruth = when {
    v.exact != null -> if (v.exact.isZero) KleeneTruth.FALSE else KleeneTruth.TRUE
    v.box.lower > 0.0 || v.box.upper < 0.0 -> KleeneTruth.TRUE
    v.box.isPoint && v.box.lower == 0.0 -> KleeneTruth.FALSE
    else -> KleeneTruth.INDETERMINATE
}

@InternalKlauseApi
fun compareEnclosedLe(a: EnclosedValue, b: EnclosedValue, tol: Double = 0.0): KleeneTruth {
    if (a.exact != null && b.exact != null) {
        val tf = BigFraction.ofDouble(tol) ?: BigFraction.ZERO
        return if (a.exact <= b.exact + tf) KleeneTruth.TRUE else KleeneTruth.FALSE
    }
    return when {
        a.box.upper <= outwardAddLower(b.box.lower, tol) -> KleeneTruth.TRUE
        a.box.lower > outwardAddUpper(b.box.upper, tol) -> KleeneTruth.FALSE
        else -> KleeneTruth.INDETERMINATE
    }
}

@InternalKlauseApi
fun compareEnclosedEq(a: EnclosedValue, b: EnclosedValue): KleeneTruth = when {
    a.exact != null && b.exact != null -> if (a.exact == b.exact) KleeneTruth.TRUE else KleeneTruth.FALSE
    a.box.isPoint && b.box.isPoint && a.box.lower == b.box.lower -> KleeneTruth.TRUE
    a.box.upper < b.box.lower || a.box.lower > b.box.upper -> KleeneTruth.FALSE
    else -> KleeneTruth.INDETERMINATE
}

@InternalKlauseApi
fun compareEnclosedNe(a: EnclosedValue, b: EnclosedValue): KleeneTruth = kleeneNot(compareEnclosedEq(a, b))

// Kleene complementarity check over a bounded coordinate and enclosed body activity.
@InternalKlauseApi
fun checkKleeneComplementarity(
    point: BigFraction,
    lower: BigFraction?,
    upper: BigFraction?,
    activity: EnclosedValue,
    tolerance: RationalTolerance,
    absTol: Double,
): KleeneTruth {
    val actNonneg = compareEnclosedLe(EnclosedValue.ZERO, activity, absTol)
    val actNonpos = compareEnclosedLe(activity, EnclosedValue.ZERO, absTol)
    val atEnd = kleeneOr(
        if (tolerance.atBound(point, lower)) actNonneg else KleeneTruth.FALSE,
        if (tolerance.atBound(point, upper)) actNonpos else KleeneTruth.FALSE,
    )
    return kleeneOr(atEnd, kleeneAnd(actNonneg, actNonpos))
}

@InternalKlauseApi
@Suppress("CyclomaticComplexMethod", "ReturnCount")
fun checkEnclosedAllDifferent(vals: MutableList<EnclosedValue>, checkpoint: (Long) -> Unit): KleeneTruth {
    if (vals.size < 2) return KleeneTruth.TRUE
    val exactSeen = HashSet<BigFraction>(vals.size)
    var allExact = true
    for (v in vals) {
        checkpoint(1L)
        val ex = v.exact
        if (ex != null) {
            if (!exactSeen.add(ex)) return KleeneTruth.FALSE
        } else allExact = false
    }
    if (allExact) return KleeneTruth.TRUE
    val inexactPoints = HashSet<Double>()
    val exactPoints = HashSet<Double>()
    for (v in vals) {
        checkpoint(1L)
        if (!v.box.isPoint) continue
        val value = if (v.box.lower == 0.0) 0.0 else v.box.lower
        if (v.exact == null) {
            if (value in exactPoints || !inexactPoints.add(value)) return KleeneTruth.FALSE
        } else {
            if (value in inexactPoints) return KleeneTruth.FALSE
            exactPoints.add(value)
        }
    }
    vals.sortWith { a, b ->
        (if (a.box.lower == 0.0) 0.0 else a.box.lower).compareTo(if (b.box.lower == 0.0) 0.0 else b.box.lower)
    }
    var hasAny = false
    var hasInexact = false
    var maxUpperAny = Double.NEGATIVE_INFINITY
    var maxUpperInexact = Double.NEGATIVE_INFINITY
    for (v in vals) {
        checkpoint(1L)
        if (v.exact == null) {
            if (hasAny && maxUpperAny >= v.box.lower) return KleeneTruth.INDETERMINATE
            if (!hasInexact || v.box.upper > maxUpperInexact) {
                maxUpperInexact = v.box.upper
                hasInexact = true
            }
        } else if (hasInexact && maxUpperInexact >= v.box.lower) {
            return KleeneTruth.INDETERMINATE
        }
        if (!hasAny || v.box.upper > maxUpperAny) {
            maxUpperAny = v.box.upper
            hasAny = true
        }
    }
    return KleeneTruth.TRUE
}

private fun mayBeZero(box: RealBox, exact: BigFraction?): Boolean = exact?.isZero ?: (0.0 in box)

private inline fun imageResult(box: RealBox, negativeZero: () -> Boolean?): EnclosedEvalResult = when {
    box.isEmpty -> EnclosedEvalResult.Undefined
    !box.isBounded -> EnclosedEvalResult.Indeterminate
    else -> EnclosedEvalResult.Value(EnclosedValue(box, null, negativeZero()))
}

private fun allNegativeZero(signs: List<Boolean?>, resultMayBeZero: Boolean): Boolean? {
    if (!resultMayBeZero || signs.isEmpty()) return false
    var allTrue = true
    for (s in signs) {
        if (s == false) return false
        if (s == null) allTrue = false
    }
    return if (allTrue) true else null
}

private fun productZeroSign(a: EnclosedValue, b: EnclosedValue, resultMayBeZero: Boolean): Boolean? {
    if (!resultMayBeZero) return false
    val sa = a.signNegative()
    val sb = b.signNegative()
    return if (sa != null && sb != null) sa != sb else null
}

private fun extremumZeroSign(items: List<EnclosedValue>, resBox: RealBox, resExact: BigFraction?): Boolean? {
    if (!mayBeZero(resBox, resExact)) return false
    var sawTrue = false
    var sawFalse = false
    for (item in items) {
        if (!item.mayBeZero()) continue
        when (item.negativeZero) {
            true -> sawTrue = true
            false -> sawFalse = true
            null -> return null
        }
    }
    return if (sawTrue && !sawFalse) true else if (sawFalse && !sawTrue) false else null
}

private fun checkUnaryDomain(op: NonlinearOperator, v: EnclosedValue): EnclosedEvalResult? = when (op) {
    NonlinearOperator.Sqrt -> domainError(v, BigFraction.ZERO, null, open = false)
    NonlinearOperator.Log, is NonlinearOperator.LogBase -> domainError(v, BigFraction.ZERO, null, open = true)
    NonlinearOperator.Asin, NonlinearOperator.Acos ->
        domainError(v, BigFraction.MINUS_ONE, BigFraction.ONE, open = false)
    NonlinearOperator.Acosh -> domainError(v, BigFraction.ONE, null, open = false)
    NonlinearOperator.Atanh -> domainError(v, BigFraction.MINUS_ONE, BigFraction.ONE, open = true)
    else -> null
}

// How [v] leaves the domain between the ends, which an [open] domain excludes. Null when it stays inside.
private fun domainError(
    v: EnclosedValue,
    least: BigFraction,
    greatest: BigFraction?,
    open: Boolean,
): EnclosedEvalResult? {
    val exact = v.exact
    if (exact != null) {
        val outside = exact < least || (greatest != null && exact > greatest) ||
            (open && (exact == least || exact == greatest))
        return if (outside) EnclosedEvalResult.Undefined else null
    }
    val low = least.toDouble()
    val high = greatest?.toDouble()
    fun below(end: Double) = end < low || (open && end == low)
    fun above(end: Double) = high != null && (end > high || (open && end == high))
    return when {
        below(v.box.upper) || above(v.box.lower) -> EnclosedEvalResult.Undefined
        below(v.box.lower) || above(v.box.upper) -> EnclosedEvalResult.Indeterminate
        else -> null
    }
}

private val ZERO_SIGN_PRESERVING_OPS = setOf(
    NonlinearOperator.Tanh, NonlinearOperator.Tan, NonlinearOperator.Sqrt, NonlinearOperator.Sinh,
    NonlinearOperator.Sin, NonlinearOperator.Atanh, NonlinearOperator.Atan, NonlinearOperator.Asinh,
    NonlinearOperator.Asin,
)
