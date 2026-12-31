package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
fun <T> minMaxEncoding(
    factor: ArrayMinMax,
    cancellation: ExecutionControl,
    row: (LinearRow) -> T,
    all: (List<T>) -> T,
    any: (List<T>) -> T,
): T {
    val bounds = ArrayList<T>(factor.xs.size)
    val equalities = ArrayList<T>(factor.xs.size)
    val boundOp = if (factor.max) LinearOp.GE else LinearOp.LE
    val realConstants = if (factor.isReal) {
        RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(1.0, -1.0)), 0.0, strict = false)
    } else null
    for (operand in factor.xs) {
        selectionCheckpoint(cancellation)
        val variables = intArrayOf(factor.result, operand)
        if (realConstants != null) {
            bounds += row(LinearRow.ofColumns(intArrayOf(), variables, realConstants, boundOp))
            equalities += row(LinearRow.ofColumns(intArrayOf(), variables, realConstants, LinearOp.EQ))
        } else {
            bounds += row(LinearRow.ofInts(variables, longArrayOf(1, -1), boundOp, 0))
            equalities += row(LinearRow.ofInts(variables, longArrayOf(1, -1), LinearOp.EQ, 0))
        }
    }
    factor.realConstant?.let { value ->
        selectionCheckpoint(cancellation)
        val constants = RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(1.0)), value, false)
        val result = intArrayOf(factor.result)
        bounds += row(LinearRow.ofColumns(intArrayOf(), result, constants, boundOp))
        equalities += row(LinearRow.ofColumns(intArrayOf(), result, constants, LinearOp.EQ))
    }
    return all(bounds + any(equalities))
}

@InternalKlauseApi
fun <T> elementEncoding(
    factor: Element,
    cancellation: ExecutionControl,
    row: (LinearRow) -> T,
    all: (List<T>) -> T,
    any: (List<T>) -> T,
    affineBinary: Boolean = false,
): T {
    val index = intArrayOf(factor.idx)
    val offset = factor.indexOffset.toLong()
    val relations = arrayListOf(
        row(LinearRow.ofInts(index, longArrayOf(1), LinearOp.GE, offset)),
        row(LinearRow.ofInts(index, longArrayOf(1), LinearOp.LE, offset + factor.size - 1)),
    )
    if (!factor.isReal && affineBinary && !factor.arrIsVars && factor.arr.size == 2) {
        // Two consecutive integer indexes make affine interpolation an exact selection relation.
        selectionCheckpoint(cancellation)
        selectionCheckpoint(cancellation)
        return all(relations + row(binaryElementRow(factor)))
    }
    for (position in 0 until factor.size) {
        selectionCheckpoint(cancellation)
        val guard = row(LinearRow.ofInts(index, longArrayOf(1), LinearOp.NE, offset + position))
        val equality = if (factor.isReal) {
            val variables = if (factor.arrIsVars) intArrayOf(factor.result, factor.realEntries[position])
            else intArrayOf(factor.result)
            val coefficients = if (factor.arrIsVars) doubleArrayOf(1.0, -1.0) else doubleArrayOf(1.0)
            val bound = if (factor.arrIsVars) 0.0 else factor.realConstants[position]
            LinearRow.ofColumns(
                intArrayOf(), variables,
                RealConstants(RealConsts(doubleArrayOf()), RealConsts(coefficients), bound, strict = false),
                LinearOp.EQ,
            )
        } else {
            val value = factor.arr[position]
            if (factor.arrIsVars) {
                LinearRow.ofInts(intArrayOf(factor.result, value.toInt()), longArrayOf(1, -1), LinearOp.EQ, 0)
            } else {
                LinearRow.ofInts(intArrayOf(factor.result), longArrayOf(1), LinearOp.EQ, value)
            }
        }
        relations += any(listOf(guard, row(equality)))
    }
    return all(relations)
}

private fun binaryElementRow(factor: Element): LinearRow {
    val offset = factor.indexOffset.toLong()
    val delta = bigIntOf(factor.arr[1]) - bigIntOf(factor.arr[0])
    val bound = bigIntOf(factor.arr[0]) - delta * bigIntOf(offset)
    val coefficients = arrayOf(BIG_ONE, -delta)
    val variables = intArrayOf(factor.result, factor.idx)
    return if (coefficients.all { it.fitsLong() } && bound.fitsLong()) {
        LinearRow.ofInts(
            variables, LongArray(2) { coefficients[it].toLongExact() },
            LinearOp.EQ, bound.toLongExact(),
        )
    } else LinearRow.ofColumns(variables, intArrayOf(), WideConstants(WideConsts(coefficients), bound), LinearOp.EQ)
}

private fun selectionCheckpoint(cancellation: ExecutionControl) {
    if (cancellation.stoppedAfter()) throw SelectionEncodingInterrupted()
}

@InternalKlauseApi
class SelectionEncodingInterrupted : RuntimeException("selection encoding interrupted")
