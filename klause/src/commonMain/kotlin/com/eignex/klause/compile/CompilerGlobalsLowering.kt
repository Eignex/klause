package com.eignex.klause.compile

import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.model.CostMddExpr
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.MddExpr
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

/*
 * Layered-automaton globals (MDD, cost_mdd, cost_regular) lower directly to the native [Mdd] factor,
 * which carries propagation, local-search invariants, and LP relaxations without duplicating state
 * variables or exploded per-layer tables. They are unsupported in reified contexts.
 */

private fun Lowering.assertFalse() = factors.postContradiction(newBoolVar())

private fun Lowering.materializeBoundedMddTerm(expr: IntExpr, minBound: Long, maxBound: Long): Int {
    val lifted = lift(expr)
    if (canMaterializeFiniteIntTerm(lifted)) return materializeIntVar(lifted)
    val aux = newIntVar(IntDomain(minBound, maxBound))
    assertExpr(IntCompare(IntColumn(aux), IntCmpOp.EQ, lifted))
    return aux
}

@Suppress("CyclomaticComplexMethod", "LongParameterList")
private fun Lowering.postNativeMdd(
    seqExpr: List<IntExpr>,
    numStatesPerLayer: IntArray,
    layerStarts: IntArray,
    transitions: LongArray,
    initial: Int,
    accepting: IntArray,
    recordStride: Int,
    costExpr: IntExpr? = null,
) {
    val seqIds = IntArray(seqExpr.size) { layer ->
        var minSym = Long.MAX_VALUE
        var maxSym = Long.MIN_VALUE
        var p = layerStarts[layer]
        val end = layerStarts[layer + 1]
        while (p < end) {
            val sym = transitions[p + 1]
            if (sym < minSym) minSym = sym
            if (sym > maxSym) maxSym = sym
            p += recordStride
        }
        materializeBoundedMddTerm(seqExpr[layer], minSym, maxSym)
    }
    val costId = if (costExpr == null) {
        -1
    } else {
        var minTotal = BIG_ZERO
        var maxTotal = BIG_ZERO
        for (layer in seqExpr.indices) {
            var layerMin = Long.MAX_VALUE
            var layerMax = Long.MIN_VALUE
            var p = layerStarts[layer]
            val end = layerStarts[layer + 1]
            while (p < end) {
                val w = transitions[p + 3]
                if (w < layerMin) layerMin = w
                if (w > layerMax) layerMax = w
                p += recordStride
            }
            minTotal += bigIntOf(layerMin)
            maxTotal += bigIntOf(layerMax)
        }
        materializeBoundedMddTerm(costExpr, minTotal.toLongExact(), maxTotal.toLongExact())
    }
    factors += Mdd(
        seq = seqIds,
        numStatesPerLayer = numStatesPerLayer,
        layerStarts = layerStarts,
        transitions = transitions,
        initial = initial,
        accepting = accepting,
        recordStride = recordStride,
        cost = costId,
    )
}

internal fun Lowering.assertMdd(expr: MddExpr) {
    val n = expr.seq.size
    for (i in 0..n) require(expr.numStatesPerLayer[i] >= 1) { "mdd: numStatesPerLayer[$i] must be ≥ 1" }
    if (n == 0) {
        if (expr.initial !in expr.accepting) assertFalse()
        return
    }
    if (expr.accepting.isEmpty() || (0 until n).any { expr.layerStarts[it] >= expr.layerStarts[it + 1] }) {
        assertFalse()
        return
    }
    postNativeMdd(
        seqExpr = expr.seq,
        numStatesPerLayer = expr.numStatesPerLayer.toIntArray(),
        layerStarts = expr.layerStarts.toIntArray(),
        transitions = LongArray(expr.transitions.size) { expr.transitions[it].toLong() },
        initial = expr.initial,
        accepting = expr.accepting.toIntArray(),
        recordStride = 3,
    )
}

internal fun Lowering.assertCostMdd(expr: CostMddExpr) {
    val n = expr.seq.size
    for (i in 0..n) require(expr.numStatesPerLayer[i] >= 1) { "cost_mdd: numStatesPerLayer[$i] must be ≥ 1" }
    if (n == 0) {
        if (expr.initial !in expr.accepting) assertFalse()
        else assertExpr(IntCompare(expr.cost, IntCmpOp.EQ, IntLit(0)))
        return
    }
    if (expr.accepting.isEmpty() || (0 until n).any { expr.layerStarts[it] >= expr.layerStarts[it + 1] }) {
        assertFalse()
        return
    }
    postNativeMdd(
        seqExpr = expr.seq,
        numStatesPerLayer = expr.numStatesPerLayer.toIntArray(),
        layerStarts = expr.layerStarts.toIntArray(),
        transitions = LongArray(expr.transitions.size) { expr.transitions[it].toLong() },
        initial = expr.initial,
        accepting = expr.accepting.toIntArray(),
        recordStride = 4,
        costExpr = expr.cost,
    )
}

internal fun Lowering.assertCostRegular(expr: CostRegularExpr) {
    val n = expr.seq.size
    val numStates = expr.numStates
    val numSymbols = expr.numSymbols
    val off = expr.symbolOffset.toLong()
    require(numStates >= 1) { "cost_regular: numStates must be ≥ 1" }
    require(expr.initial in 1..numStates) {
        "cost_regular: initial (${expr.initial}) out of [1, $numStates]"
    }
    if (n == 0) {
        if (expr.initial !in expr.accepting) assertFalse()
        else assertExpr(IntCompare(expr.cost, IntCmpOp.EQ, IntLit(0)))
        return
    }
    val layer = LongArrayList()
    for (q in 0 until numStates) {
        for (s in 0 until numSymbols) {
            val dst = expr.transitions[q * numSymbols + s]
            if (dst == 0) continue // FlatZinc `regular` convention: 0 means no transition
            require(dst in 1..numStates) {
                "cost_regular: transition target ($dst) out of [0, $numStates]"
            }
            layer.add(q.toLong())
            layer.add(s.toLong() + off)
            layer.add((dst - 1).toLong())
            layer.add(expr.weights[q * numSymbols + s].toLong())
        }
    }
    val accepting = expr.accepting.filter { it in 1..numStates }.map { it - 1 }.distinct().toIntArray()
    if (accepting.isEmpty() || layer.isEmpty()) {
        assertFalse()
        return
    }
    val layerArr = layer.toLongArray()
    val layerSize = layerArr.size
    postNativeMdd(
        seqExpr = expr.seq,
        numStatesPerLayer = IntArray(n + 1) { numStates },
        layerStarts = IntArray(n + 1) { it * layerSize },
        transitions = LongArray(n * layerSize) { layerArr[it % layerSize] },
        initial = expr.initial - 1,
        accepting = accepting,
        recordStride = 4,
        costExpr = expr.cost,
    )
}
