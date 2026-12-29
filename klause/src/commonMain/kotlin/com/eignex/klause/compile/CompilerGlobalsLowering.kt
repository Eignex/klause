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

private fun Lowering.materializeBoundedMddTerm(expr: IntExpr, bounds: IntDomain): Int {
    val lifted = lift(expr)
    if (canMaterializeFiniteIntTerm(lifted)) return materializeIntVar(lifted)
    val aux = newIntVar(bounds)
    assertExpr(IntCompare(IntColumn(aux), IntCmpOp.EQ, lifted))
    return aux
}

@Suppress("LongParameterList")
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
    // The least and greatest entry a nonempty layer holds at [offset] of its records.
    fun layerRange(layer: Int, offset: Int): IntDomain {
        var least = Long.MAX_VALUE
        var most = Long.MIN_VALUE
        for (p in layerStarts[layer] until layerStarts[layer + 1] step recordStride) {
            val value = transitions[p + offset]
            if (value < least) least = value
            if (value > most) most = value
        }
        return IntDomain(least, most)
    }
    val shared = layerStarts.size == 2
    val symbols = if (shared) layerRange(0, 1) else null
    val seqIds = IntArray(seqExpr.size) { materializeBoundedMddTerm(seqExpr[it], symbols ?: layerRange(it, 1)) }
    val costId = if (costExpr == null) {
        -1
    } else if (shared) {
        // Both weights and the sequence length fit in Int, so these products fit in Long.
        val weights = layerRange(0, 3)
        materializeBoundedMddTerm(costExpr, IntDomain(weights.min * seqExpr.size, weights.max * seqExpr.size))
    } else {
        var minTotal = BIG_ZERO
        var maxTotal = BIG_ZERO
        for (layer in seqExpr.indices) {
            val weights = layerRange(layer, 3)
            minTotal += bigIntOf(weights.min)
            maxTotal += bigIntOf(weights.max)
        }
        materializeBoundedMddTerm(costExpr, IntDomain(minTotal.toLongExact(), maxTotal.toLongExact()))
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

internal fun Lowering.assertMdd(expr: MddExpr) = assertLayered(
    "mdd", expr.seq, expr.numStatesPerLayer, expr.layerStarts, expr.transitions, expr.initial, expr.accepting,
    recordStride = 3,
)

internal fun Lowering.assertCostMdd(expr: CostMddExpr) = assertLayered(
    "cost_mdd", expr.seq, expr.numStatesPerLayer, expr.layerStarts, expr.transitions, expr.initial, expr.accepting,
    recordStride = 4, costExpr = expr.cost,
)

@Suppress("LongParameterList")
private fun Lowering.assertLayered(
    name: String,
    seq: List<IntExpr>,
    numStatesPerLayer: List<Int>,
    layerStarts: List<Int>,
    transitions: List<Int>,
    initial: Int,
    accepting: List<Int>,
    recordStride: Int,
    costExpr: IntExpr? = null,
) {
    for (i in 0..seq.size) require(numStatesPerLayer[i] >= 1) { "$name: numStatesPerLayer[$i] must be ≥ 1" }
    if (accepting.isEmpty() || seq.indices.any { layerStarts[it] >= layerStarts[it + 1] }) {
        assertFalse()
        return
    }
    postNativeMdd(
        seqExpr = seq,
        numStatesPerLayer = numStatesPerLayer.toIntArray(),
        layerStarts = layerStarts.toIntArray(),
        transitions = LongArray(transitions.size) { transitions[it].toLong() },
        initial = initial,
        accepting = accepting.toIntArray(),
        recordStride = recordStride,
        costExpr = costExpr,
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
    postNativeMdd(
        seqExpr = expr.seq,
        numStatesPerLayer = IntArray(n + 1) { numStates },
        layerStarts = intArrayOf(0, layerArr.size),
        transitions = layerArr,
        initial = expr.initial - 1,
        accepting = accepting,
        recordStride = 4,
        costExpr = expr.cost,
    )
}
