package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.IndicatedLinearForm
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

private const val EXACT_INTEGER_DOUBLE_MAX: Long = 9_007_199_254_740_992L

internal fun Linear.finiteRelaxationSupported(): Boolean =
    hasRealStorage || linearRows.all { it.finiteRelaxationSupported() }

internal fun LinearRow.finiteRelaxationSupported(): Boolean = relation != LinearOp.NE &&
    ((compactRelaxationSupported() && (activator == LinearRow.ALWAYS || relation != LinearOp.EQ)) ||
        (!strict && activator == LinearRow.ALWAYS && numericalRow() != null))

internal fun LinearRow.compactRelaxationSupported(): Boolean = when (val c = constants) {
    is IntegerConstants -> c.bound in -EXACT_INTEGER_DOUBLE_MAX..EXACT_INTEGER_DOUBLE_MAX &&
        c.maxAbsCoeff <= EXACT_INTEGER_DOUBLE_MAX
    is IntegralConstants -> c.exactBound.fitsLong() &&
        c.exactBound.toLongExact() in -EXACT_INTEGER_DOUBLE_MAX..EXACT_INTEGER_DOUBLE_MAX &&
        (0 until size).all {
            c.exactCoeff(it).fitsLong() &&
                c.exactCoeff(it).toLongExact() in -EXACT_INTEGER_DOUBLE_MAX..EXACT_INTEGER_DOUBLE_MAX
        }
    else -> false
}

internal fun LinearRow.emitNormalizedExactRow(
    builder: ExactRelaxationBuilder,
    indicator: Int = -1,
    value: Long = 0L,
) {
    val row = numericalRow() ?: return
    val columns = IntArray(size) { index ->
        val reference = ref(index)
        if (Term.isInt(reference)) builder.intColumn(Term.intVar(reference))
        else builder.realColumn(Term.realVar(reference)).also { if (it < 0) return }
    }
    builder.exactRow(columns, row, relation, indicator, value)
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
            emitNormalizedExactRow(builder, indicator, value)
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

internal fun IndicatedLinearForm.emitExactLpRelaxation(builder: RelaxationBuilder) {
    val domain = builder.liveDomain(indicator)
    if (domain.min != trigger || domain.max != trigger) return
    for (row in form.rows) row.emitExactLpRelaxation(builder, indicator, trigger)
}
