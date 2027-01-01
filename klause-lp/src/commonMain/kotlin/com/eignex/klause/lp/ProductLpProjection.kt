package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.toDoubleExactOrNull
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact

// McCormick envelopes for integer and mixed products, and exact value-choice rows for continuous products with
// declared finite operand choices.
//
// McCormick, "Computability of global solutions to factorable nonconvex programs: Part I — Convex
// underestimating problems", Mathematical Programming 10 (1976), https://doi.org/10.1007/BF01580665.
@InternalKlauseApi
fun Product.emitLpRelaxation(builder: RelaxationBuilder) = when (kind) {
    Product.Kind.INTEGER -> emitIntegerLpRelaxation(builder)
    Product.Kind.MIXED -> emitMixedLpRelaxation(builder)
    Product.Kind.REAL -> emitContinuousLpRelaxation(builder)
}

// The four McCormick envelope rows over the root boxes. Each leans on one endpoint per operand, and an
// unstated endpoint was invented to close the search box, so each row is emitted only over two stated
// sides; a square with one open side keeps the single tangent envelope.
private fun Product.emitIntegerLpRelaxation(builder: RelaxationBuilder) {
    if (!builder.hullEnabled()) return
    val aLow = builder.statesLowerBound(a)
    val aHigh = builder.statesUpperBound(a)
    val bLow = builder.statesLowerBound(b)
    val bHigh = builder.statesUpperBound(b)
    if (!(aLow || aHigh) || !(bLow || bHigh)) return
    val aDom = builder.rootDomain(a)
    val bDom = builder.rootDomain(b)
    val aL = aDom.min
    val aH = aDom.max
    val bL = bDom.min
    val bH = bDom.max
    val resCol = builder.intColumn(result)
    val aCol = builder.intColumn(a)
    val bCol = builder.intColumn(b)

    // `(a − ea)(b − eb) ⟨op⟩ 0` as `result − eb·a − ea·b ⟨op⟩ −ea·eb`. An envelope whose constants pass
    // 64 bits is declined: a wrapped constant would cut off feasible points.
    fun mcCormick(ea: Long, eb: Long, op: LinearOp) {
        val coeffs: LongArray
        val rhs: Long
        try {
            coeffs = longArrayOf(1L, mulExact(-1L, eb), mulExact(-1L, ea))
            rhs = mulExact(-1L, mulExact(ea, eb))
        } catch (_: CheckedLongOverflowException) {
            return
        }
        builder.row(intArrayOf(resCol, aCol, bCol), coeffs, op, rhs, Contribution.HULL)
    }

    if (aLow && bLow) mcCormick(aL, bL, LinearOp.GE)
    if (aHigh && bHigh) mcCormick(aH, bH, LinearOp.GE)
    if (aHigh && bLow) mcCormick(aH, bL, LinearOp.LE)
    if (aLow && bHigh) mcCormick(aL, bH, LinearOp.LE)
}

// McCormick envelope over the integer operand's live bounds and the real operand's declared ones. Every row
// bakes an integer-operand endpoint, so both sides must be stated by the model: an invented live box would
// cut off products the model admits.
private fun Product.emitMixedLpRelaxation(builder: RelaxationBuilder) {
    if (!builder.statesBothBounds(intOperand)) return
    val resCol = builder.realColumn(result)
    val opCol = builder.realColumn(realOperand)
    if (resCol < 0 || opCol < 0) return // builder has no real-column backing (e.g. a presolve fake)
    val dom = builder.liveDomain(intOperand)
    val lo = dom.min
    val hi = dom.max
    if (lo == hi) {
        builder.realRow(intArrayOf(resCol, opCol), doubleArrayOf(1.0, -lo.toDouble()), LinearOp.EQ, 0.0)
        return
    }
    val yL = builder.realLower(realOperand)
    val yH = builder.realUpper(realOperand)
    if (!yL.isFinite() || !yH.isFinite()) return

    // `w = x·y` with `x = intOperand`, `y = realOperand`, `w = result`.
    val nCol = builder.intColumn(intOperand)
    val cols = intArrayOf(resCol, opCol, nCol)
    val xL = lo.toDouble()
    val xH = hi.toDouble()
    // w ≥ xL·y + yL·x − xL·yL  and  w ≥ xH·y + yH·x − xH·yH
    builder.realRow(cols, doubleArrayOf(1.0, -xL, -yL), LinearOp.GE, -xL * yL)
    builder.realRow(cols, doubleArrayOf(1.0, -xH, -yH), LinearOp.GE, -xH * yH)
    // w ≤ xH·y + yL·x − xH·yL  and  w ≤ xL·y + yH·x − xL·yH
    builder.realRow(cols, doubleArrayOf(1.0, -xH, -yL), LinearOp.LE, -xH * yL)
    builder.realRow(cols, doubleArrayOf(1.0, -xL, -yH), LinearOp.LE, -xL * yH)
}

private fun Product.emitContinuousLpRelaxation(builder: RelaxationBuilder) {
    val choices = finiteChoices ?: return
    if (!choices.hasGuards && choices.size != 1) return
    if (choices.hasGuards) {
        val literals = IntArray(choices.size) { choices.literalAt(it) }
        builder.boolRow(literals, null, LinearOp.GE, 1L)
    }
    val other = if (choices.operand == a) b else a
    for (index in 0 until choices.size) {
        val premises = if (choices.hasGuards) {
            val literal = choices.literalAt(index)
            val truth = builder.liveBool(Lit.variable(literal)) ?: continue
            if (!Lit.evaluate(literal, truth)) continue
            intArrayOf(literal)
        } else emptyIntArray()
        val operandColumn = builder.realColumn(choices.operand)
        val resultColumn = builder.realColumn(result)
        val otherColumn = builder.realColumn(other)
        if (operandColumn < 0 || resultColumn < 0 || otherColumn < 0) continue
        val value = choices.valueAt(index)
        builder.realRow(intArrayOf(operandColumn), doubleArrayOf(1.0), LinearOp.EQ, value,
            premiseLits = premises)
        if (resultColumn == otherColumn) {
            val exact = BigFraction.ONE - requireNotNull(BigFraction.ofDouble(value))
            val coefficient = exact.toDoubleExactOrNull() ?: continue
            builder.realRow(intArrayOf(resultColumn), doubleArrayOf(coefficient), LinearOp.EQ, 0.0,
                premiseLits = premises)
        } else {
            builder.realRow(intArrayOf(resultColumn, otherColumn), doubleArrayOf(1.0, -value), LinearOp.EQ, 0.0,
                premiseLits = premises)
        }
    }
}

@InternalKlauseApi
fun Product.hasCompleteLpCompletion(): Boolean {
    if (kind != Product.Kind.REAL) return false
    val choices = finiteChoices ?: return false
    if (!choices.hasGuards && choices.size != 1) return false
    val other = if (choices.operand == a) b else a
    if (other != result) return true
    return (0 until choices.size).all { index ->
        val coefficient = BigFraction.ONE - requireNotNull(BigFraction.ofDouble(choices.valueAt(index)))
        coefficient.toDoubleExactOrNull() != null
    }
}
