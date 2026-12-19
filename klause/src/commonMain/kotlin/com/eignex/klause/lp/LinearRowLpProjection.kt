package com.eignex.klause.lp

import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.complemented
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.subExact

internal fun LinearRow.emitLpRelaxation(builder: RelaxationBuilder, projection: LinearLpProjection? = null) {
    when (constants) {
        is WideConstants -> {
            if (activator != LinearRow.ALWAYS) return
            if (relation != LinearOp.NE && builder is ExactRelaxationBuilder) {
                emitNormalizedExactRow(builder)
                return
            }
            if (!isIntegerOnly) return
            if (projection == null) {
                if (relation == LinearOp.LE || relation == LinearOp.EQ) emitWideLpRelaxation(builder)
            } else {
                projection.emitWide(this, builder)
            }
        }

        is IntegerConstants -> when {
            activator == LinearRow.ALWAYS && !strict -> emitIntegerLpRelaxation(builder, projection)
            isIntegerOnly && !strict -> emitReifiedIntegerLpRelaxation(builder)
            else -> emitPinnedLpRelaxation(builder)
        }

        is RealConstants -> emitPinnedLpRelaxation(builder)
    }
}

private fun LinearRow.emitIntegerLpRelaxation(builder: RelaxationBuilder, projection: LinearLpProjection?) {
    if (isIntegerOnly) {
        if (!compactRelaxationSupported()) {
            if (relation == LinearOp.NE) return
            if (builder is ExactRelaxationBuilder) {
                emitNormalizedExactRow(builder)
            } else if (projection == null) {
                if (relation == LinearOp.LE || relation == LinearOp.EQ) emitWideLpRelaxation(builder)
            } else {
                projection.emitWide(this, builder)
            }
            return
        }
        builder.linearRow(relation, intVars, requireNotNull(integerCoeffs), bound)
        return
    }
    if ((0 until size).all { Term.isBool(ref(it)) }) {
        if (!permitsLongPseudoBoolean(constants as IntegerConstants)) return
        val weights = if ((constants as IntegerConstants).coefficients is UnitConsts) null else integerCoeffs
        builder.boolRow(IntArray(size) { Term.lit(ref(it)) }, weights, relation, bound)
        return
    }
    if (!compactRelaxationSupported()) {
        if (relation != LinearOp.NE && builder is ExactRelaxationBuilder) {
            emitNormalizedExactRow(builder)
        }
        return
    }
    try {
        val columns = IntArray(size)
        val coefficients = LongArray(size)
        var rhs = bound
        for (k in 0 until size) {
            val ref = ref(k)
            val coefficient = coeff(k)
            if (Term.isBool(ref)) {
                val literal = Term.lit(ref)
                columns[k] = builder.boolColumn(Lit.variable(literal))
                coefficients[k] = if (Lit.isPositive(literal)) coefficient else subExact(0L, coefficient)
                if (!Lit.isPositive(literal)) rhs = subExact(rhs, coefficient)
            } else {
                columns[k] = if (Term.isReal(ref)) {
                    builder.realColumn(Term.realVar(ref)).also { if (it < 0) return }
                } else {
                    builder.intColumn(Term.intVar(ref))
                }
                coefficients[k] = coefficient
            }
        }
        builder.row(columns, coefficients, relation, rhs)
    } catch (_: CheckedLongOverflowException) {
        // Omitting an unrepresentable row weakens the relaxation.
        return
    }
}

internal fun LinearRow.emitImpliedLpRelaxation(builder: RelaxationBuilder, activatorLit: Int) {
    when (constants) {
        is RealConstants -> emitPinnedLpRelaxation(builder, activatorLit)
        else -> emitExactLpRelaxation(builder, activatorLit)
    }
}

internal fun LinearRow.emitPinnedLpRelaxation(builder: RelaxationBuilder, premiseLit: Int = Lit.NONE) {
    // A reified row can use a live Boolean pin without inventing a bound for an open column.
    val truth = if (activator == LinearRow.ALWAYS) true else builder.liveBool(activator) ?: return
    val c = constants
    val real = c as? RealConstants
    val sourceSize = real?.sourceSize ?: size
    val columns = IntArray(sourceSize)
    val coefficients = DoubleArray(sourceSize)
    var exactRhs = when (c) {
        is IntegerConstants -> BigFraction.ofLong(c.bound)
        is RealConstants -> BigFraction.ofDouble(c.bound) ?: return
        is WideConstants -> return
    }
    var next = 0
    for (k in 0 until size) {
        val reference = ref(k)
        val integerCoefficient = if (c is IntegerConstants) {
            val value = c.coeff(k).toDouble()
            if (BigFraction.ofDouble(value) != BigFraction.ofLong(c.coeff(k))) return
            value
        } else 0.0
        val column = when {
            Term.isBool(reference) -> builder.boolColumn(Lit.variable(Term.lit(reference)))
            Term.isInt(reference) -> builder.intColumn(Term.intVar(reference))
            else -> builder.realColumn(Term.realVar(reference)).also { if (it < 0) return }
        }
        val complemented = Term.isBool(reference) && !Lit.isPositive(Term.lit(reference))
        val source = real?.coefficientsAt(k)
        val term = real?.localIndex(k) ?: k
        val start = source?.sourceStart(term) ?: k
        val end = source?.sourceStart(term + 1) ?: k + 1
        for (position in start until end) {
            val coefficient = source?.sourceAt(position) ?: integerCoefficient
            columns[next] = column
            coefficients[next++] = if (complemented) -coefficient else coefficient
            if (complemented) exactRhs -= BigFraction.ofDouble(coefficient) ?: return
        }
    }
    val rhs = exactRhs.toDouble()
    if (BigFraction.ofDouble(rhs) != exactRhs) return
    val premise = when {
        activator != LinearRow.ALWAYS -> intArrayOf(Lit.make(activator, truth))
        premiseLit != Lit.NONE -> intArrayOf(premiseLit)
        else -> intArrayOf()
    }
    if (truth) {
        builder.realRow(columns, coefficients, relation, rhs, strict, premise)
    } else {
        builder.realRow(columns, coefficients, relation.complemented(), rhs, !strict, premise)
    }
}
