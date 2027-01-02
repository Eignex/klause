package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.factor.arithmetic.internals.predecessorOrNull
import com.eignex.klause.factor.arithmetic.internals.successorOrNull
import com.eignex.klause.factor.bool.internals.permitsLongPseudoBoolean
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact

internal fun ReifiedCardinality.emitLpRelaxation(builder: RelaxationBuilder) {
    val sum = BoolReifiedSum.fold(builder, distinctLiterals, literalWeights)
    val a = builder.boolColumn(auxBoolVar)
    val lo = subExact(min.toLong(), sum.constant)
    sum.upper(builder, a, subExact(max.toLong(), sum.constant), active = true)
    sum.lower(builder, a, lo, active = true)
}

internal fun ReifiedPseudoBoolean.emitLpRelaxation(builder: RelaxationBuilder) {
    val words = integerConstants?.takeIf(::permitsLongPseudoBoolean) ?: return
    val sum = BoolReifiedSum.fold(builder, literals, words.coefficients)
    val a = builder.boolColumn(auxBoolVar)
    val b = subExact(bound, sum.constant)
    when (op) {
        PbOp.LE -> {
            sum.upper(builder, a, b, active = true)
            successorOrNull(b)?.let { sum.lower(builder, a, it, active = false) }
        }

        PbOp.GE -> {
            sum.lower(builder, a, b, active = true)
            predecessorOrNull(b)?.let { sum.upper(builder, a, it, active = false) }
        }

        PbOp.EQ -> {
            sum.upper(builder, a, b, active = true)
            sum.lower(builder, a, b, active = true)
        }
    }
}

private class BoolReifiedSum private constructor(
    private val cols: IntArray,
    private val coeffs: LongArray,
    val constant: Long,
    private val lMin: Long,
    private val lMax: Long,
) {
    // `Σ ≤ bound` while the auxiliary column agrees with [active].
    fun upper(builder: RelaxationBuilder, auxCol: Int, bound: Long, active: Boolean) {
        val m = maxOf(0L, subExact(lMax, bound))
        reifiedRow(builder, auxCol, if (active) m else -m, LinearOp.LE, if (active) addExact(bound, m) else bound)
    }

    // `Σ ≥ bound` while the auxiliary column agrees with [active].
    fun lower(builder: RelaxationBuilder, auxCol: Int, bound: Long, active: Boolean) {
        val m = maxOf(0L, subExact(bound, lMin))
        reifiedRow(builder, auxCol, if (active) -m else m, LinearOp.GE, if (active) subExact(bound, m) else bound)
    }

    private fun reifiedRow(builder: RelaxationBuilder, auxCol: Int, auxCoeff: Long, op: LinearOp, rhs: Long) {
        val existing = cols.indexOf(auxCol)
        if (existing >= 0) {
            val rowVals = coeffs.copyOf()
            rowVals[existing] = addExact(rowVals[existing], auxCoeff)
            builder.row(cols, rowVals, op, rhs)
            return
        }
        val rowCols = cols.copyOf(cols.size + 1)
        val rowVals = coeffs.copyOf(coeffs.size + 1)
        rowCols[cols.size] = auxCol
        rowVals[coeffs.size] = auxCoeff
        builder.row(rowCols, rowVals, op, rhs)
    }

    companion object {
        fun fold(builder: RelaxationBuilder, literals: IntArray, weights: LongConstList): BoolReifiedSum {
            val coeffByCol = LinkedHashMap<Int, Long>()
            var constant = 0L
            for (k in literals.indices) {
                val lit = literals[k]
                val w = weights.at(k)
                val col = builder.boolColumn(Lit.variable(lit))
                val c = if (Lit.isPositive(lit)) w else -w
                if (!Lit.isPositive(lit)) constant = addExact(constant, w)
                coeffByCol[col] = addExact(coeffByCol.getOrElse(col) { 0L }, c)
            }
            val cols = IntArray(coeffByCol.size)
            val coeffs = LongArray(coeffByCol.size)
            var lMin = 0L
            var lMax = 0L
            var i = 0
            for ((col, c) in coeffByCol) {
                cols[i] = col
                coeffs[i] = c
                i++
                if (c >= 0L) lMax = addExact(lMax, c) else lMin = addExact(lMin, c)
            }
            return BoolReifiedSum(cols, coeffs, constant, lMin, lMax)
        }
    }
}
