package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.internals.predecessorOrNull
import com.eignex.klause.factor.arithmetic.internals.successorOrNull
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal fun LinearRow.emitImpliedIntegerLpRelaxation(builder: RelaxationBuilder, activatorLit: Int) {
    val row = constants as? IntegerConstants ?: return
    if (relation == LinearOp.NE || strict) return
    try {
        emitImpliedBigMRows(builder, row, activatorLit)
    } catch (_: CheckedLongOverflowException) {
        return
    }
}

private fun LinearRow.emitImpliedBigMRows(
    builder: RelaxationBuilder,
    row: IntegerConstants,
    activatorLit: Int,
) {
    val variables = intVars
    val needUpper = relation == LinearOp.LE || relation == LinearOp.EQ
    val needLower = relation == LinearOp.GE || relation == LinearOp.EQ
    var maxStated = needUpper
    var minStated = needLower
    for (k in variables.indices) {
        val c = row.coeff(k)
        if (c == 0L) continue
        val v = variables[k]
        if (maxStated) maxStated = if (c > 0L) builder.statesUpperBound(v) else builder.statesLowerBound(v)
        if (minStated) minStated = if (c > 0L) builder.statesLowerBound(v) else builder.statesUpperBound(v)
    }
    if (!maxStated && !minStated) return
    var lMin = 0L
    var lMax = 0L
    var lMinD = 0L
    var lMaxD = 0L
    for (k in variables.indices) {
        val c = row.coeff(k)
        val v = variables[k]
        val dom = builder.liveDomain(v)
        val dec = builder.rootDomain(v)
        if (maxStated) {
            lMax = addExact(lMax, mulExact(c, if (c >= 0L) dom.max else dom.min))
            lMaxD = addExact(lMaxD, mulExact(c, if (c >= 0L) dec.max else dec.min))
        }
        if (minStated) {
            lMin = addExact(lMin, mulExact(c, if (c >= 0L) dom.min else dom.max))
            lMinD = addExact(lMinD, mulExact(c, if (c >= 0L) dec.min else dec.max))
        }
    }
    val a = builder.boolColumn(Lit.variable(activatorLit))
    val positive = Lit.isPositive(activatorLit)
    val b = row.bound

    fun emit(auxCoeff: Long, rowOp: LinearOp, rhs: Long, global: Boolean, maxSide: Boolean) {
        val cols = IntArray(variables.size + 1)
        val vals = LongArray(variables.size + 1)
        for (k in variables.indices) {
            cols[k] = builder.intColumn(variables[k])
            vals[k] = row.coeff(k)
        }
        cols[variables.size] = a
        vals[variables.size] = auxCoeff
        builder.bigMRow(cols, vals, rowOp, rhs, global, maxSide)
    }

    if (maxStated) {
        val mHi = maxOf(0L, subExact(lMax, b))
        val global = mHi == maxOf(0L, subExact(lMaxD, b))
        if (positive) {
            emit(mHi, LinearOp.LE, addExact(b, mHi), global, maxSide = true)
        } else {
            emit(subExact(0L, mHi), LinearOp.LE, b, global, maxSide = true)
        }
    }
    if (minStated) {
        val mLo = maxOf(0L, subExact(b, lMin))
        val global = mLo == maxOf(0L, subExact(b, lMinD))
        if (positive) {
            emit(subExact(0L, mLo), LinearOp.GE, subExact(b, mLo), global, maxSide = false)
        } else {
            emit(mLo, LinearOp.GE, b, global, maxSide = false)
        }
    }
}

internal fun LinearRow.emitReifiedIntegerLpRelaxation(builder: RelaxationBuilder) {
    val row = constants as? IntegerConstants ?: return
    if (builder is ExactRelaxationBuilder && builder.assertedRowsOnly) {
        val pinned = builder.liveBool(activator) ?: return
        emitPinnedReifiedIntegerRow(builder, row, pinned)
        return
    }
    try {
        if (emitExactBinaryEquality(builder, row)) return
        emitBigMRows(builder, row)
    } catch (_: CheckedLongOverflowException) {
        return
    }
}

private fun LinearRow.emitPinnedReifiedIntegerRow(
    builder: ExactRelaxationBuilder,
    row: IntegerConstants,
    pinned: Boolean,
) {
    val activeOp: LinearOp
    val activeBound: Long
    if (pinned) {
        if (relation == LinearOp.NE) return
        activeOp = relation
        activeBound = row.bound
    } else {
        when (relation) {
            LinearOp.LE -> {
                activeOp = LinearOp.GE
                activeBound = successorOrNull(row.bound) ?: return
            }
            LinearOp.GE -> {
                activeOp = LinearOp.LE
                activeBound = predecessorOrNull(row.bound) ?: return
            }
            LinearOp.NE -> {
                activeOp = LinearOp.EQ
                activeBound = row.bound
            }
            LinearOp.EQ -> return
        }
    }
    val variables = intVars
    val premiseLit = Lit.make(activator, pinned)
    val columns = IntArray(variables.size) { builder.intColumn(variables[it]) }
    if (activeBound in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER &&
        row.maxAbsCoeff <= MAX_EXACT_INTEGER
    ) {
        val coeffs = LongArray(variables.size) { row.coeff(it) }
        builder.conditionedRow(columns, coeffs, activeOp, activeBound, premiseLit)
        return
    }
    var scale = bigIntOf(activeBound).abs()
    val coeffs = Array(variables.size) { index ->
        bigIntOf(row.coeff(index)).also { c ->
            val mag = c.abs()
            if (mag > scale) scale = mag
        }
    }
    if (scale < BIG_ONE) scale = BIG_ONE
    val scaled = List(variables.size) { BigFraction.of(coeffs[it], scale) }
    val rhs = BigFraction.of(bigIntOf(activeBound), scale)
    if (!rhs.projectsToDouble() || scaled.any { !it.projectsToDouble() }) return
    builder.exactRow(columns, NumericalLinearRow(scaled, rhs), activeOp, premiseLit)
}

// Exact hull of `aux ⇔ (c·v == bound)` over a two-value root box. The box must be the model's own: over
// an invented endpoint the linearized equality would hold only inside the search box.
private fun LinearRow.emitExactBinaryEquality(builder: RelaxationBuilder, row: IntegerConstants): Boolean {
    val variables = intVars
    if (relation != LinearOp.EQ || variables.size != 1) return false
    val c = row.coeff(0)
    if (c == 0L) return false
    if (!builder.statesBothBounds(variables[0])) return false
    val dec = builder.rootDomain(variables[0])
    if (dec.valueCount != 2L) return false
    val loValue = mulExact(c, dec.min)
    val hiValue = mulExact(c, dec.max)
    val vCol = builder.intColumn(variables[0])
    val auxCol = builder.boolColumn(activator)
    when (row.bound) {
        hiValue -> builder.row(
            intArrayOf(vCol, auxCol),
            longArrayOf(c, -subExact(hiValue, loValue)),
            LinearOp.EQ,
            loValue,
        )

        loValue -> builder.row(
            intArrayOf(vCol, auxCol),
            longArrayOf(c, -subExact(loValue, hiValue)),
            LinearOp.EQ,
            hiValue,
        )

        else -> builder.row(intArrayOf(auxCol), longArrayOf(1L), LinearOp.EQ, 0L)
    }
    return true
}

// Big-M indicator rows. `lMin`/`lMax` are the big-M, so each side is emitted only when the activity bound it
// reads is stated by the model; an invented endpoint makes the slack hold inside the search box only.
// Dropping one side only weakens the relaxation.
private fun LinearRow.emitBigMRows(builder: RelaxationBuilder, row: IntegerConstants) {
    val variables = intVars
    var maxStated = true
    var minStated = true
    for (k in variables.indices) {
        val c = row.coeff(k)
        if (c == 0L) continue
        val v = variables[k]
        maxStated = maxStated && if (c > 0L) builder.statesUpperBound(v) else builder.statesLowerBound(v)
        minStated = minStated && if (c > 0L) builder.statesLowerBound(v) else builder.statesUpperBound(v)
    }
    if (!maxStated && !minStated) return
    // An unstated side is never summed: the product at its clamped endpoint could overflow and take the
    // stated side's row down with it.
    var lMin = 0L
    var lMax = 0L
    var lMinD = 0L
    var lMaxD = 0L
    for (k in variables.indices) {
        val c = row.coeff(k)
        val v = variables[k]
        val dom = builder.liveDomain(v)
        val dec = builder.rootDomain(v)
        if (maxStated) {
            lMax = addExact(lMax, mulExact(c, if (c >= 0L) dom.max else dom.min))
            lMaxD = addExact(lMaxD, mulExact(c, if (c >= 0L) dec.max else dec.min))
        }
        if (minStated) {
            lMin = addExact(lMin, mulExact(c, if (c >= 0L) dom.min else dom.max))
            lMinD = addExact(lMinD, mulExact(c, if (c >= 0L) dec.min else dec.max))
        }
    }
    val a = builder.boolColumn(activator)
    val b = row.bound

    fun emit(auxCoeff: Long, rowOp: LinearOp, rhs: Long, global: Boolean, maxSide: Boolean) {
        val cols = IntArray(variables.size + 1)
        val vals = LongArray(variables.size + 1)
        for (k in variables.indices) {
            cols[k] = builder.intColumn(variables[k])
            vals[k] = row.coeff(k)
        }
        cols[variables.size] = a
        vals[variables.size] = auxCoeff
        builder.bigMRow(cols, vals, rowOp, rhs, global, maxSide)
    }

    when (relation) {
        LinearOp.LE -> {
            if (maxStated) {
                val m1 = maxOf(0L, subExact(lMax, b))
                emit(m1, LinearOp.LE, addExact(b, m1), m1 == maxOf(0L, subExact(lMaxD, b)), maxSide = true)
            }
            if (minStated) {
                successorOrNull(b)?.let { boundUp ->
                    val m2 = maxOf(0L, subExact(boundUp, lMin))
                    emit(m2, LinearOp.GE, boundUp, m2 == maxOf(0L, subExact(boundUp, lMinD)), maxSide = false)
                }
            }
        }

        LinearOp.GE -> {
            if (minStated) {
                val m1 = maxOf(0L, subExact(b, lMin))
                emit(-m1, LinearOp.GE, subExact(b, m1), m1 == maxOf(0L, subExact(b, lMinD)), maxSide = false)
            }
            if (maxStated) {
                predecessorOrNull(b)?.let { boundDown ->
                    val m2 = maxOf(0L, subExact(lMax, boundDown))
                    emit(-m2, LinearOp.LE, boundDown, m2 == maxOf(0L, subExact(lMaxD, boundDown)), maxSide = true)
                }
            }
        }

        LinearOp.EQ -> {
            if (maxStated) {
                val mHi = maxOf(0L, subExact(lMax, b))
                emit(mHi, LinearOp.LE, addExact(b, mHi), mHi == maxOf(0L, subExact(lMaxD, b)), maxSide = true)
            }
            if (minStated) {
                val mLo = maxOf(0L, subExact(b, lMin))
                emit(-mLo, LinearOp.GE, subExact(b, mLo), mLo == maxOf(0L, subExact(b, lMinD)), maxSide = false)
            }
        }

        LinearOp.NE -> {
            if (maxStated) {
                val mHi = maxOf(0L, subExact(lMax, b))
                emit(-mHi, LinearOp.LE, b, mHi == maxOf(0L, subExact(lMaxD, b)), maxSide = true)
            }
            if (minStated) {
                val mLo = maxOf(0L, subExact(b, lMin))
                emit(mLo, LinearOp.GE, b, mLo == maxOf(0L, subExact(b, lMinD)), maxSide = false)
            }
        }
    }
}
