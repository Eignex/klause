package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.toLongExact

internal fun Linear.finiteRelaxationSupported(): Boolean = hasRealStorage ||
    (if (isImplied) checkNotNull(guardedForm).rows else linearRows).all { it.finiteRelaxationSupported() }

internal fun LinearRow.finiteRelaxationSupported(): Boolean = relation != LinearOp.NE &&
    ((compactRelaxationSupported() && (activator == LinearRow.ALWAYS || relation != LinearOp.EQ)) ||
        (!strict && activator == LinearRow.ALWAYS && numericalRow() != null))

internal fun LinearRow.compactRelaxationSupported(): Boolean = when (val c = constants) {
    is IntegerConstants -> c.bound in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER &&
        c.maxAbsCoeff <= MAX_EXACT_INTEGER
    is IntegralConstants -> c.exactBound.fitsLong() &&
        c.exactBound.toLongExact() in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER &&
        (0 until size).all {
            c.exactCoeff(it).fitsLong() &&
                c.exactCoeff(it).toLongExact() in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER
        }
    else -> false
}

internal fun LinearRow.emitNormalizedExactRow(
    builder: ExactRelaxationBuilder,
    activatorLit: Int = Lit.NONE,
) {
    val row = numericalRow() ?: return
    val columns = IntArray(size) { index ->
        val reference = ref(index)
        when {
            Term.isBool(reference) -> builder.boolColumn(Lit.variable(Term.lit(reference)))
            Term.isInt(reference) -> builder.intColumn(Term.intVar(reference))
            else -> builder.realColumn(Term.realVar(reference)).also { if (it < 0) return }
        }
    }
    builder.exactRow(columns, row, relation, activatorLit)
}

internal fun LinearRow.emitExactLpRelaxation(builder: RelaxationBuilder, activatorLit: Int = Lit.NONE) {
    if (relation == LinearOp.NE) return
    val constants = constants as? IntegralConstants ?: return
    if (strict || activator != LinearRow.ALWAYS) {
        if (compactRelaxationSupported()) {
            if (activatorLit == Lit.NONE) emitLpRelaxation(builder)
            else if (activator == LinearRow.ALWAYS) emitPinnedLpRelaxation(builder, activatorLit)
        }
        return
    }
    if (!compactRelaxationSupported()) {
        if (builder is ExactRelaxationBuilder) {
            emitNormalizedExactRow(builder, activatorLit)
            return
        }
        if (activatorLit == Lit.NONE && isIntegerOnly) emitWideLpRelaxation(builder)
        return
    }
    try {
        val columns = IntArray(size)
        val coefficients = LongArray(size)
        var bound = constants.exactBound.toLongExact()
        for (index in 0 until size) {
            val reference = ref(index)
            val coeff = constants.exactCoeff(index).toLongExact()
            when {
                Term.isBool(reference) -> {
                    val literal = Term.lit(reference)
                    columns[index] = builder.boolColumn(Lit.variable(literal))
                    if (Lit.isPositive(literal)) {
                        coefficients[index] = coeff
                    } else {
                        coefficients[index] = subExact(0L, coeff)
                        bound = subExact(bound, coeff)
                    }
                }
                Term.isInt(reference) -> {
                    columns[index] = builder.intColumn(Term.intVar(reference))
                    coefficients[index] = coeff
                }
                else -> {
                    columns[index] = builder.realColumn(Term.realVar(reference)).also { if (it < 0) return }
                    coefficients[index] = coeff
                }
            }
        }
        if (activatorLit == Lit.NONE) builder.row(columns, coefficients, relation, bound)
        else builder.conditionedRow(columns, coefficients, relation, bound, activatorLit)
    } catch (_: CheckedLongOverflowException) {
        return
    }
}
