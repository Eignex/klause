package com.eignex.klause.factor.table

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.OrderedKeySink
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StreamingKeySink
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet

/**
 * Acceptance by a layered multi-valued decision diagram with `seq.size + 1` state layers. Layer `i` of
 * [transitions] spans `layerStarts(i) until layerStarts(i+1)`. When [recordStride] is 4, each record carries a
 * weight and the weights along the accepted path sum to [cost]. When [symbolHi] is non-null, record `r` accepts
 * any integer in `[transitions(r * recordStride + 1), symbolHi(r)]`.
 *
 * Propagation follows Cheng and Yap, "An MDD-based generalized arc consistency algorithm for positive and
 * negative table constraints and some global constraints", Constraints 15(2), 2010,
 * https://doi.org/10.1007/s10601-009-9087-y: forward and backward reachability sweeps prune values with no
 * transition between live states, and the cost variant bounds [cost] by the min/max weighted live path.
 */
@Suppress("LongParameterList")
class Mdd(
    /** Sequence variable ids, one per layer. */
    val seq: IntArray,
    /** Number of states in each layer (length `seq.size + 1`). */
    val numStatesPerLayer: IntArray,
    /** Prefix-sum index into [transitions] per layer. */
    val layerStarts: IntArray,
    /** Flat records `(src, symbol, dst[, weight])` of stride [recordStride]; all but the symbol fit [Int]. */
    val transitions: LongArray,
    /** Start state. */
    val initial: Int,
    /** Accepting states at the final layer. */
    val accepting: IntArray,
    /** Ints per transition record: 3 for plain MDD, 4 for cost MDD. */
    val recordStride: Int,
    /** Cost variable id, or -1 for a plain (non-cost) MDD. */
    val cost: Int = -1,
    /** Optional per-record inclusive symbol upper bounds aligned with transition records; `null` for point labels. */
    val symbolHi: LongArray? = null,
) : Factor {

    init {
        require(seq.isNotEmpty()) { "Mdd: empty seq" }
        require(numStatesPerLayer.size == seq.size + 1) { "Mdd: numStatesPerLayer must be seq.size+1" }
        require(layerStarts.size == seq.size + 1) { "Mdd: layerStarts must be seq.size+1" }
        require(recordStride == 3 || recordStride == 4) { "Mdd: stride must be 3 or 4" }
        require(transitions.size % recordStride == 0) { "Mdd: transitions length not a multiple of stride" }
        if (recordStride == 4) require(cost >= 0) { "Mdd: cost-MDD requires cost var" }
        if (symbolHi != null) {
            val records = transitions.size / recordStride
            require(symbolHi.size == records) { "Mdd: symbolHi length must match transition count" }
            for (r in 0 until records) {
                require(symbolHi[r] >= transitions[r * recordStride + 1]) {
                    "Mdd: symbolHi($r) must be >= symbolLo($r)"
                }
            }
        }
    }

    // True when every `(layer, src, symbol)` has at most one outgoing transition, so every accepted word has a unique
    // path weight. Thread-safe because an immutable Mdd can be shared across portfolio workers.
    internal val isDeterministic: Boolean by lazy(LazyThreadSafetyMode.PUBLICATION) { computeDeterministic() }

    private fun computeDeterministic(): Boolean {
        if (symbolHi != null) return false
        for (layer in seq.indices) {
            val seenByState = arrayOfNulls<LongHashSet>(numStatesPerLayer[layer])
            var p = layerStarts[layer]
            val end = layerStarts[layer + 1]
            while (p < end) {
                val src = transitions[p].toInt()
                if (src in seenByState.indices) {
                    val set = seenByState[src] ?: LongHashSet().also { seenByState[src] = it }
                    if (!set.add(transitions[p + 1])) return false
                }
                p += recordStride
            }
        }
        return true
    }

    internal fun recordSymbolHi(p: Int): Long = symbolHi?.get(p / recordStride) ?: transitions[p + 1]

    override fun remap(mapping: VarRemap): Factor = Mdd(
        mapping.ints(seq),
        numStatesPerLayer,
        layerStarts,
        transitions,
        initial,
        accepting,
        recordStride,
        if (cost >= 0) mapping.int(cost) else cost,
        symbolHi,
    )

    // Four scalar words and five (or six with symbolHi) array lengths precede or separate the payloads.
    private val keySize: Int get() = structuralKeyWeight + 9 + if (symbolHi != null) 1 else 0

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.MDD, keySize, ::buildKey)

    internal fun writeStructuralKey(sink: StreamingKeySink) {
        sink.header(FactorKind.MDD, keySize)
        buildKey(sink)
    }

    // The key splices the whole diagram, so the arity-derived default would badly under-size the builder.
    override val structuralKeyWeight: Int
        get() = seq.size + numStatesPerLayer.size + layerStarts.size + transitions.size +
            (symbolHi?.size ?: 0) + accepting.size

    override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(FactorKind.MDD, mapping, ::buildKey)

    private fun buildKey(sink: OrderedKeySink) {
        sink.int(initial)
        sink.int(recordStride)
        sink.intVarOrSelf(cost)
        sink.int(if (symbolHi != null) 1 else 0)
        sink.constInts(numStatesPerLayer)
        sink.constInts(layerStarts)
        sink.constLongs(transitions)
        if (symbolHi != null) sink.constLongs(symbolHi)
        sink.constInts(accepting)
        sink.intVars(seq)
    }

    // Records carry the symbol explicitly, so any map yields a valid diagram for point-labeled diagrams and the
    // verifier's key comparison decides whether it is a symmetry. Interval labels decline value swaps.
    override fun remapValues(valueMap: (Long) -> Long): Factor? {
        if (symbolHi != null) return null
        val newTransitions = transitions.copyOf()
        var p = 0
        while (p < newTransitions.size) {
            newTransitions[p + 1] = valueMap(newTransitions[p + 1])
            p += recordStride
        }
        return Mdd(seq, numStatesPerLayer, layerStarts, newTransitions, initial, accepting, recordStride, cost)
    }

    override val variables: VarList = SpanIntVars(if (cost >= 0) seq + intArrayOf(cost) else seq.copyOf())

    private fun recordMatches(d: IntDomain, p: Int): Boolean {
        val lo = transitions[p + 1]
        val hi = recordSymbolHi(p)
        return if (lo == hi) lo in d else d.overlapsRange(lo, hi)
    }

    private inline fun forEachRecord(
        layer: Int,
        scan: ScanMeter,
        visit: (p: Int, src: Int, dst: Int) -> Unit,
    ): Boolean {
        var p = layerStarts[layer]
        val end = layerStarts[layer + 1]
        var pending = 0L
        while (p < end) {
            visit(p, transitions[p].toInt(), transitions[p + 2].toInt())
            p += recordStride
            if (++pending == 256L) {
                if (!scan.visit(pending)) return false
                pending = 0L
            }
        }
        return pending == 0L || scan.visit(pending)
    }

    // Drops states that are not both reachable and co-reachable under `domains` and renumbers the survivors
    // densely, baking in once what propagation would redo for the whole solve. An emptied layer is left to the
    // propagator to refute.
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction =
        structuralReduce(domains, ExecutionControl.Never)

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "LongMethod", "ReturnCount")
    internal fun structuralReduce(domains: Array<IntDomain>, control: ExecutionControl): FactorReduction {
        val records = transitions.size / recordStride
        if (records == 0 || initial !in 0 until numStatesPerLayer[0]) {
            return Unchanged
        }
        val n = seq.size
        return ScanMeter(control).use { scan ->
            val fwd = Array(n + 1) { l ->
                if (!scan.visit(numStatesPerLayer[l].toLong().coerceAtLeast(1L))) return@use Unchanged
                BooleanArray(numStatesPerLayer[l])
            }
            fwd[0][initial] = true
            for (i in 0 until n) {
                val d = domains[seq[i]]
                val ok = forEachRecord(i, scan) { p, src, dst ->
                    if (src in fwd[i].indices && fwd[i][src] && recordMatches(d, p) && dst in fwd[i + 1].indices) {
                        fwd[i + 1][dst] = true
                    }
                }
                if (!ok) return@use Unchanged
            }
            val bwd = Array(n + 1) { l ->
                if (!scan.visit(numStatesPerLayer[l].toLong().coerceAtLeast(1L))) return@use Unchanged
                BooleanArray(numStatesPerLayer[l])
            }
            for (a in accepting) if (a in 0 until numStatesPerLayer[n] && fwd[n][a]) bwd[n][a] = true
            for (i in n - 1 downTo 0) {
                val d = domains[seq[i]]
                val ok = forEachRecord(i, scan) { p, src, dst ->
                    if (src in fwd[i].indices && fwd[i][src] && recordMatches(d, p) &&
                        dst in bwd[i + 1].indices && bwd[i + 1][dst]
                    ) {
                        bwd[i][src] = true
                    }
                }
                if (!ok) return@use Unchanged
            }
            val liveId = Array(n + 1) { l ->
                if (!scan.visit(numStatesPerLayer[l].toLong().coerceAtLeast(1L))) return@use Unchanged
                IntArray(numStatesPerLayer[l]) { -1 }
            }
            val newCounts = IntArray(n + 1)
            for (l in 0..n) {
                var id = 0
                for (s in 0 until numStatesPerLayer[l]) if (fwd[l][s] && bwd[l][s]) liveId[l][s] = id++
                if (id == 0) return@use Unchanged
                newCounts[l] = id
            }
            if (newCounts.contentEquals(numStatesPerLayer)) return@use Unchanged
            val newTransitions = LongArrayList()
            val newSymbolHi = if (symbolHi != null) LongArrayList() else null
            var anyInterval = false
            val newStarts = IntArray(n + 1)
            for (i in 0 until n) {
                newStarts[i] = newTransitions.size
                val d = domains[seq[i]]
                val ok = forEachRecord(i, scan) { p, src, dst ->
                    if (src in liveId[i].indices && liveId[i][src] >= 0 && dst in liveId[i + 1].indices &&
                        liveId[i + 1][dst] >= 0 && recordMatches(d, p)
                    ) {
                        val lo = transitions[p + 1]
                        newTransitions.add(liveId[i][src].toLong())
                        newTransitions.add(lo)
                        newTransitions.add(liveId[i + 1][dst].toLong())
                        if (recordStride == 4) newTransitions.add(transitions[p + 3])
                        if (newSymbolHi != null) {
                            val hi = recordSymbolHi(p)
                            if (hi > lo) anyInterval = true
                            newSymbolHi.add(hi)
                        }
                    }
                }
                if (!ok) return@use Unchanged
            }
            newStarts[n] = newTransitions.size
            val newAccepting = IntArrayList()
            for (a in accepting) {
                if (a in 0 until numStatesPerLayer[n] && fwd[n][a] && bwd[n][a]) newAccepting.add(liveId[n][a])
            }
            Rewrite(
                listOf(
                    Mdd(
                        seq,
                        newCounts,
                        newStarts,
                        newTransitions.toLongArray(),
                        liveId[0][initial],
                        newAccepting.toIntArray(),
                        recordStride,
                        cost,
                        if (anyInterval) requireNotNull(newSymbolHi).toLongArray() else null,
                    ),
                ),
            )
        }
    }
}
