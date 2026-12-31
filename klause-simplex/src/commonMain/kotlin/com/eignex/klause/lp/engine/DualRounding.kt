package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.log2
import kotlin.math.roundToLong

private const val MULTIPLIER_BITS: Int = 52

@InternalKlauseApi
class RoundedDuals(val scaleBits: Int, val scale: Long, val mult: LongArray)

// Null when a dual is non-finite or its scaled value escapes the range where `roundToLong` is exact.
@InternalKlauseApi
fun roundDuals(
    model: LpModel,
    y: DoubleArray,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
    inspect: (() -> Unit)? = null,
): RoundedDuals? {
    val m = model.m
    if (y.size != m) return null
    val k = dualRoundingScaleBits(y, scaleBits, inspect) ?: return null
    val scale = 1L shl k
    val scaleD = scale.toDouble()
    val mult = LongArray(m)
    for (i in 0 until m) {
        inspect?.invoke()
        val s = y[i] * scaleD
        if (!s.isFinite() || abs(s) >= MAX_EXACT_INTEGER_DOUBLE) return null
        mult[i] = s.roundToLong()
    }
    return RoundedDuals(k, scale, mult)
}

@InternalKlauseApi
fun dualRoundingScaleBits(
    y: DoubleArray,
    scaleBits: Int = LpEngineTuning.DEFAULT.defaultDualScaleBits,
    inspect: (() -> Unit)? = null,
): Int? {
    var maxY = 0.0
    for (yi in y) {
        inspect?.invoke()
        if (!yi.isFinite()) return null
        val a = abs(yi)
        if (a > maxY) maxY = a
    }
    val k = chooseScale(maxY, scaleBits)
    val scaled = maxY * (1L shl k).toDouble()
    return k.takeIf { scaled.isFinite() && scaled < MAX_EXACT_INTEGER_DOUBLE }
}

// Caps `scaleBits` so maxY·2ᵏ stays exactly representable and within `Int128.ceilDivPow2`'s shift range.
private fun chooseScale(maxY: Double, scaleBits: Int): Int {
    if (maxY <= 0.0) return scaleBits.coerceIn(0, MAX_DUAL_SCALE_BITS)
    val headroom = MULTIPLIER_BITS - ceil(log2(maxY)).toInt()
    return scaleBits.coerceAtMost(headroom).coerceIn(0, MAX_DUAL_SCALE_BITS)
}

@InternalKlauseApi
class IntegerLpView private constructor(@PublishedApi internal val model: LpModel) {
    @PublishedApi
    internal val source = model.exactState?.model
    val n: Int get() = model.n
    val m: Int get() = model.m

    fun integralColumn(column: Int): Boolean = source == null || column >= n || source.column(column).integral
    fun rhs(row: Int): Long? = if (source == null) model.rhs[row] else source.rhs(row).exactLong()
    fun cost(column: Int): Long? = if (source == null) model.cost[column] else source.objective.cost(column).exactLong()
    fun constant(): Long? = if (source == null) model.objConstant else source.objective.constant.exactLong()
    fun origin(column: Int): Long? = if (source == null) {
        model.loShift[column]
    } else {
        source.column(column).origin.exactLong()
    }

    fun hasLower(column: Int): Boolean = if (source == null) {
        model.hasLower[column]
    } else {
        source.column(column).bounds.lower != null
    }

    fun hasUpper(column: Int): Boolean = if (source == null) {
        model.hasUpper[column]
    } else {
        source.column(column).bounds.upper != null
    }

    // The Lagrangian uses each interval's infimum/supremum; strictness affects attainability only.
    fun lower(column: Int): Long? = if (source == null) {
        if (hasLower(column)) model.lower[column] else null
    } else {
        source.column(column).bounds.lower?.number?.exactLong()
    }

    fun upper(column: Int): Long? = if (source == null) {
        if (hasUpper(column)) model.upper[column] else null
    } else {
        source.column(column).bounds.upper?.number?.exactLong()
    }

    inline fun forEachCoefficient(column: Int, action: (Int, Long) -> Unit): Boolean {
        val exact = source
        if (exact == null) {
            model.forEachInColumn(column, action)
        } else {
            for (entry in exact.columnEntries(column)) {
                val integer = entry.number.exactLong() ?: return false
                action(entry.row, integer)
            }
        }
        return true
    }

    @InternalKlauseApi
    companion object {
        fun create(model: LpModel, requireObjectiveUnits: Boolean = true): IntegerLpView? {
            if (!model.finiteExactInput()) return null
            val source = model.exactState?.model
            if (source == null && model.hasContinuous) return null
            if (requireObjectiveUnits && source != null && (source.objective.scale.value != BigFraction.ONE ||
                    !source.objective.externalConstant.value.isZero)
            ) {
                return null
            }
            return IntegerLpView(model)
        }
    }
}
