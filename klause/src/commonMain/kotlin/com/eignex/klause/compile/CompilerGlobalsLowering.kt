package com.eignex.klause.compile

import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.lowering.postContradiction
import com.eignex.klause.model.CostMddExpr
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.MddExpr
import com.eignex.util.collections.LongArrayList

/*
 * Layered-automaton globals (MDD, cost_mdd, cost_regular) lower directly to the native [Mdd] factor,
 * which carries propagation, local-search invariants, and LP relaxations without duplicating state
 * variables or exploded per-layer tables. They are unsupported in reified contexts.
 */

private fun Lowering.assertFalse() = factors.postContradiction(newBoolVar())

private fun Lowering.postNativeMdd(
    seqExpr: List<IntExpr>,
    numStatesPerLayer: IntArray,
    layerStarts: IntArray,
    transitions: LongArray,
    initial: Int,
    accepting: IntArray,
    recordStride: Int,
    costId: Int = -1,
) {
    val seqIds = IntArray(seqExpr.size) { varIdOfLifted(seqExpr[it]) }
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
        costId = varIdOfLifted(expr.cost),
    )
}

internal fun Lowering.assertCostRegular(expr: CostRegularExpr) {
    val n = expr.seq.size
    val numStates = expr.numStates
    val numSymbols = expr.numSymbols
    val off = expr.symbolOffset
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
            layer.add(q.toLong())
            layer.add((s + off).toLong())
            layer.add((dst - 1).toLong())
            layer.add(expr.weights[q * numSymbols + s].toLong())
        }
    }
    if (expr.accepting.isEmpty() || layer.isEmpty()) {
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
        initial = expr.initial,
        accepting = expr.accepting.toIntArray(),
        recordStride = 4,
        costId = varIdOfLifted(expr.cost),
    )
}
