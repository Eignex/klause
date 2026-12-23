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
        val rows = BigMRows.of(
            builder, this, row, Lit.variable(activatorLit),
            needUpper = relation != LinearOp.GE, needLower = relation != LinearOp.LE,
        ) ?: return
        val positive = Lit.isPositive(activatorLit)
        rows.upper(row.bound, positive)
        rows.lower(row.bound, positive)
    } catch (_: CheckedLongOverflowException) {
        return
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

private fun LinearRow.emitBigMRows(builder: RelaxationBuilder, row: IntegerConstants) {
    val rows = BigMRows.of(builder, this, row, activator, needUpper = true, needLower = true) ?: return
    val b = row.bound
    when (relation) {
        LinearOp.LE -> {
            rows.upper(b, active = true)
            successorOrNull(b)?.let { rows.lower(it, active = false) }
        }

        LinearOp.GE -> {
            rows.lower(b, active = true)
            predecessorOrNull(b)?.let { rows.upper(it, active = false) }
        }

        LinearOp.EQ, LinearOp.NE -> {
            rows.upper(b, active = relation == LinearOp.EQ)
            rows.lower(b, active = relation == LinearOp.EQ)
        }
    }
}

// Big-M indicator rows for the sum of [row]. The live activity bounds are the big-M, so each side is emitted only when
// the activity bound it reads is stated by the model; an invented endpoint makes the slack hold inside the search box
// only. Dropping one side only weakens the relaxation.
private class BigMRows private constructor(
    private val builder: RelaxationBuilder,
    private val variables: IntArray,
    private val row: IntegerConstants,
    activator: Int,
    private val hasUpper: Boolean,
    private val hasLower: Boolean,
) {
    private var liveMin = 0L
    private var liveMax = 0L
    private var rootMin = 0L
    private var rootMax = 0L
    private val activatorColumn: Int

    init {
        for (k in variables.indices) {
            val c = row.coeff(k)
            val live = builder.liveDomain(variables[k])
            val root = builder.rootDomain(variables[k])
            // An unstated side is never summed: the product at its clamped endpoint could overflow and take the
            // stated side's row down with it.
            if (hasUpper) {
                liveMax = addExact(liveMax, mulExact(c, if (c >= 0L) live.max else live.min))
                rootMax = addExact(rootMax, mulExact(c, if (c >= 0L) root.max else root.min))
            }
            if (hasLower) {
                liveMin = addExact(liveMin, mulExact(c, if (c >= 0L) live.min else live.max))
                rootMin = addExact(rootMin, mulExact(c, if (c >= 0L) root.min else root.max))
            }
        }
        activatorColumn = builder.boolColumn(activator)
    }

    // The sum is at most [bound] when the activator is [active].
    fun upper(bound: Long, active: Boolean) {
        if (!hasUpper) return
        val m = maxOf(0L, subExact(liveMax, bound))
        val global = m == maxOf(0L, subExact(rootMax, bound))
        emit(if (active) m else -m, LinearOp.LE, if (active) addExact(bound, m) else bound, global, maxSide = true)
    }

    // The sum is at least [bound] when the activator is [active].
    fun lower(bound: Long, active: Boolean) {
        if (!hasLower) return
        val m = maxOf(0L, subExact(bound, liveMin))
        val global = m == maxOf(0L, subExact(bound, rootMin))
        emit(if (active) -m else m, LinearOp.GE, if (active) subExact(bound, m) else bound, global, maxSide = false)
    }

    private fun emit(activatorCoeff: Long, op: LinearOp, rhs: Long, global: Boolean, maxSide: Boolean) {
        val n = variables.size
        val cols = IntArray(n + 1) { if (it < n) builder.intColumn(variables[it]) else activatorColumn }
        val vals = LongArray(n + 1) { if (it < n) row.coeff(it) else activatorCoeff }
        builder.bigMRow(cols, vals, op, rhs, global, maxSide)
    }

    companion object {
        // Null when the model states neither needed activity bound.
        fun of(
            builder: RelaxationBuilder,
            source: LinearRow,
            row: IntegerConstants,
            activator: Int,
            needUpper: Boolean,
            needLower: Boolean,
        ): BigMRows? {
            var upper = needUpper
            var lower = needLower
            val variables = source.intVars
            for (k in variables.indices) {
                val c = row.coeff(k)
                if (c == 0L) continue
                val v = variables[k]
                upper = upper && if (c > 0L) builder.statesUpperBound(v) else builder.statesLowerBound(v)
                lower = lower && if (c > 0L) builder.statesLowerBound(v) else builder.statesUpperBound(v)
            }
            return if (upper || lower) BigMRows(builder, variables, row, activator, upper, lower) else null
        }
    }
}
