package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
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

@InternalKlauseApi
fun Linear.finiteRelaxationSupported(): Boolean = hasRealStorage ||
    (if (isImplied) checkNotNull(guardedForm).rows else linearRows).all { it.finiteRelaxationSupported() }

@InternalKlauseApi
fun LinearRow.finiteRelaxationSupported(): Boolean = relation != LinearOp.NE &&
    ((compactRelaxationSupported() && (activator == LinearRow.ALWAYS || relation != LinearOp.EQ)) ||
        (!strict && activator == LinearRow.ALWAYS && numericalRow() != null))

@InternalKlauseApi
fun LinearRow.compactRelaxationSupported(): Boolean = when (val c = constants) {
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
    val columns = IntArray(size) { index -> builder.termColumn(ref(index)) { return } }
    builder.exactRow(columns, row, relation, activatorLit)
}

@InternalKlauseApi
fun LinearRow.emitExactLpRelaxation(builder: RelaxationBuilder, activatorLit: Int = Lit.NONE) {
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
    emitCompactRow(builder, constants, activatorLit)
}

@InternalKlauseApi
fun LinearRow.emitCompactRow(
    builder: RelaxationBuilder,
    constants: IntegralConstants,
    activatorLit: Int = Lit.NONE,
) {
    try {
        val columns = IntArray(size)
        val coefficients = LongArray(size)
        var bound = if (constants is IntegerConstants) constants.bound else constants.exactBound.toLongExact()
        for (index in 0 until size) {
            val reference = ref(index)
            val coeff = if (constants is IntegerConstants) {
                constants.coeff(index)
            } else {
                constants.exactCoeff(index).toLongExact()
            }
            columns[index] = builder.termColumn(reference) { return }
            if (Term.isBool(reference) && !Lit.isPositive(Term.lit(reference))) {
                coefficients[index] = subExact(0L, coeff)
                bound = subExact(bound, coeff)
            } else {
                coefficients[index] = coeff
            }
        }
        if (activatorLit == Lit.NONE) builder.row(columns, coefficients, relation, bound)
        else builder.conditionedRow(columns, coefficients, relation, bound, activatorLit)
    } catch (_: CheckedLongOverflowException) {
        // Omitting an unrepresentable row weakens the relaxation.
        return
    }
}
