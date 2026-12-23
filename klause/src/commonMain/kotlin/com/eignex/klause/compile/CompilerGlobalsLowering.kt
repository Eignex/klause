package com.eignex.klause.compile

import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.model.CostMddExpr
import com.eignex.klause.model.CostRegularExpr
import com.eignex.klause.model.IntCmpOp
import com.eignex.klause.model.IntColumn
import com.eignex.klause.model.IntCompare
import com.eignex.klause.model.IntExpr
import com.eignex.klause.model.IntLit
import com.eignex.klause.model.IntScale
import com.eignex.klause.model.IntSum
import com.eignex.klause.model.MddExpr
import com.eignex.klause.model.Or
import com.eignex.klause.model.TableConstraint
import com.eignex.util.collections.IntArrayList

/*
 * Layered-automaton globals (MDD, cost_mdd, cost_regular). Each posts the native [Mdd] factor when its
 * sequence is all bare variables, and always also posts a decomposition over per-layer state variables
 * so pipelines that skip the propagation-only factor still see primitive Table + Linear constraints.
 * They are unsupported in reified contexts.
 */

internal fun Lowering.assertMddNative(
    seqExpr: List<IntExpr>,
    numStatesPerLayer: List<Int>,
    layerStarts: List<Int>,
    transitions: IntArray,
    initial: Int,
    accepting: List<Int>,
    recordStride: Int,
    costRef: IntColumn? = null,
) {
    val lifted = seqExpr.map { lift(it) }
    if (lifted.all { it is IntColumn }) {
        val seqIds = IntArray(lifted.size) { (lifted[it] as IntColumn).id }
        val costId = costRef?.id ?: -1
        factors += Mdd(
            seq = seqIds,
            numStatesPerLayer = numStatesPerLayer.toIntArray(),
            layerStarts = layerStarts.toIntArray(),
            transitions = LongArray(transitions.size) { transitions[it].toLong() },
            initial = initial,
            accepting = accepting.toIntArray(),
            recordStride = recordStride,
            cost = costId,
        )
    }
}

internal fun Lowering.assertMdd(expr: MddExpr) {
    assertMddNative(
        expr.seq,
        expr.numStatesPerLayer,
        expr.layerStarts,
        expr.transitions.toIntArray(),
        expr.initial,
        expr.accepting,
        recordStride = 3,
    )
    assertMddDecomposed(expr)
}

internal fun Lowering.assertMddDecomposed(expr: MddExpr) {
    val n = expr.seq.size
    for (i in 0..n) require(expr.numStatesPerLayer[i] >= 1) { "mdd: numStatesPerLayer[$i] must be ≥ 1" }
    val stateRefs = layerStates(n, expr.initial, expr.accepting) { expr.numStatesPerLayer[it] }

    // Per-layer transitions as table((state(i), seq(i), state(i+1)), allowed).
    for (i in 0 until n) {
        val tuples = (expr.layerStarts[i] until expr.layerStarts[i + 1] step 3)
            .map { expr.transitions.slice(it until it + 3) }
        if (tuples.isEmpty()) {
            assertFalse()
        } else {
            assertExpr(TableConstraint(terms = listOf(stateRefs[i], expr.seq[i], stateRefs[i + 1]), tuples = tuples))
        }
    }
}

// State variables from the initial state to an accepting one, one between each pair of layers.
private fun Lowering.layerStates(
    n: Int,
    initial: Int,
    accepting: List<Int>,
    statesAt: (Int) -> Int,
): Array<IntColumn> {
    val stateRefs = Array(n + 1) { IntColumn(newIntVar(IntDomain(0L, (statesAt(it) - 1).toLong()))) }
    assertExpr(IntCompare(stateRefs[0], IntCmpOp.EQ, IntLit(initial)))
    if (accepting.isEmpty()) {
        assertFalse()
    } else {
        assertExpr(Or(accepting.map { a -> IntCompare(stateRefs[n], IntCmpOp.EQ, IntLit(a)) }))
    }
    return stateRefs
}

private fun Lowering.assertFalse() = assertExpr(IntCompare(IntLit(0), IntCmpOp.EQ, IntLit(1)))

// Each layer allows its (source, symbol, target, weight) tuples, and the weights sum to [cost].
private fun Lowering.assertWeightedLayers(
    seq: List<IntExpr>,
    cost: IntExpr,
    stateRefs: Array<IntColumn>,
    weights: List<Int>,
    tuplesAt: (Int) -> List<List<Int>>,
) {
    val domain = IntDomain((weights.minOrNull() ?: 0).toLong(), (weights.maxOrNull() ?: 0).toLong())
    val weightRefs = List(seq.size) { IntColumn(newIntVar(domain)) }
    for (i in seq.indices) {
        val tuples = tuplesAt(i)
        if (tuples.isEmpty()) return assertFalse()
        assertExpr(
            TableConstraint(terms = listOf(stateRefs[i], seq[i], stateRefs[i + 1], weightRefs[i]), tuples = tuples),
        )
    }
    assertExpr(IntCompare(IntSum(weightRefs + IntScale(-1, cost)), IntCmpOp.EQ, IntLit(0)))
}

internal fun Lowering.assertCostMdd(expr: CostMddExpr) {
    val liftedCost = lift(expr.cost)
    if (liftedCost is IntColumn) {
        assertMddNative(
            expr.seq,
            expr.numStatesPerLayer,
            expr.layerStarts,
            expr.transitions.toIntArray(),
            expr.initial,
            expr.accepting,
            recordStride = 4,
            costRef = liftedCost,
        )
    }
    assertCostMddDecomposed(expr)
}

internal fun Lowering.assertCostMddDecomposed(expr: CostMddExpr) {
    val stateRefs = layerStates(expr.seq.size, expr.initial, expr.accepting) { expr.numStatesPerLayer[it] }
    if (expr.accepting.isEmpty()) return
    val weights = (3 until expr.transitions.size step 4).map { expr.transitions[it] }
    assertWeightedLayers(expr.seq, expr.cost, stateRefs, weights) { i ->
        (expr.layerStarts[i] until expr.layerStarts[i + 1] step 4).map { expr.transitions.slice(it until it + 4) }
    }
}

internal fun Lowering.assertCostRegular(expr: CostRegularExpr) {
    val n = expr.seq.size
    val numStates = expr.numStates
    val numSymbols = expr.numSymbols
    val off = expr.symbolOffset

    // The native MDD path expands the uniform DFA transitions into identical per-layer tables.
    val liftedSeq = expr.seq.map { lift(it) }
    val liftedCost = lift(expr.cost)
    if (liftedSeq.all { it is IntColumn } && liftedCost is IntColumn) {
        val baseRows = IntArrayList()
        for (q in 0 until numStates) {
            for (s in 0 until numSymbols) {
                val dst = expr.transitions[q * numSymbols + s]
                if (dst == 0) continue
                baseRows.add(q)
                baseRows.add(s + off)
                baseRows.add(dst - 1)
                baseRows.add(expr.weights[q * numSymbols + s])
            }
        }
        if (!baseRows.isEmpty()) {
            val flatTrans = IntArrayList()
            val starts = IntArray(n + 1)
            for (i in 0 until n) {
                starts[i] = flatTrans.size
                baseRows.forEach { flatTrans.add(it) }
            }
            starts[n] = flatTrans.size
            assertMddNative(
                expr.seq,
                List(n + 1) { numStates },
                starts.toList(),
                flatTrans.toIntArray(),
                expr.initial,
                expr.accepting,
                recordStride = 4,
                costRef = liftedCost,
            )
        }
    }

    val stateRefs = layerStates(n, expr.initial, expr.accepting) { numStates }
    if (expr.accepting.isEmpty()) return

    // Tuples (src, sym, dst, weight), the same for every layer.
    val tuples = mutableListOf<List<Int>>()
    for (q in 0 until numStates) {
        for (s in 0 until numSymbols) {
            val dst = expr.transitions[q * numSymbols + s]
            if (dst == 0) continue // FlatZinc `regular` convention: 0 means no transition
            tuples += listOf(q, s + off, dst - 1, expr.weights[q * numSymbols + s])
        }
    }
    assertWeightedLayers(expr.seq, expr.cost, stateRefs, tuples.map { it[3] }) { tuples }
}
