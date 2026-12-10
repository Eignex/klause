package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal fun ExactLinearInterval.finiteRelaxationSupported(): Boolean =
    linearForm.rows.all { it.finiteRelaxationSupported() }

internal fun LinearRow.finiteRelaxationSupported(): Boolean = relation != LinearOp.NE &&
    ((compactRelaxationSupported() && (activator == LinearRow.ALWAYS || relation != LinearOp.EQ)) ||
        (!strict && activator == LinearRow.ALWAYS && numericalRow() != null))

internal fun LinearRow.compactRelaxationSupported(): Boolean {
    val constants = constants as? IntegralConstants ?: return false
    return constants.exactBound.fitsLong() &&
        constants.exactBound.toLongExact() in -9007199254740992L..9007199254740992L &&
        (0 until size).all {
            constants.exactCoeff(it).fitsLong() &&
                constants.exactCoeff(it).toLongExact() in -9007199254740992L..9007199254740992L
        }
}

internal fun LinearRow.emitExactLpRelaxation(builder: RelaxationBuilder, indicator: Int = -1, value: Long = 0L) {
    if (relation == LinearOp.NE) return
    val constants = constants as? IntegralConstants ?: return
    if (strict || activator != LinearRow.ALWAYS) {
        if (compactRelaxationSupported() && indicator < 0) emitLpRelaxation(builder)
        return
    }
    if (!compactRelaxationSupported()) {
        if (builder is ExactRelaxationBuilder) {
            val row = numericalRow() ?: return
            val columns = IntArray(size) { index ->
                val reference = ref(index)
                if (Term.isInt(reference)) builder.intColumn(Term.intVar(reference))
                else builder.realColumn(Term.realVar(reference)).also { if (it < 0) return }
            }
            builder.exactRow(columns, row, relation, indicator, value)
            return
        }
        if (indicator < 0 && isIntegerOnly) emitWideLpRelaxation(builder)
        return
    }
    val columns = IntArray(size) { index ->
        val reference = ref(index)
        if (Term.isInt(reference)) builder.intColumn(Term.intVar(reference))
        else builder.realColumn(Term.realVar(reference)).also { if (it < 0) return }
    }
    val coefficients = LongArray(size) { constants.exactCoeff(it).toLongExact() }
    val bound = constants.exactBound.toLongExact()
    if (indicator < 0) builder.row(columns, coefficients, relation, bound)
    else builder.conditionedRow(columns, coefficients, relation, bound, indicator, value)
}

internal fun LinearIndicator.emitExactLpRelaxation(builder: RelaxationBuilder) {
    val trigger = if (whenOne) 1L else 0L
    val domain = builder.liveDomain(indicator)
    if (domain.min != trigger || domain.max != trigger) return
    row.emitExactLpRelaxation(builder, indicator, trigger)
}
