package com.eignex.klause.factor.table

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.arrays.argsortBy

/**
 * [seq] is accepted by a deterministic finite automaton given by its sparse transition list
 * `(srcStates(k), symbols(k), dstStates(k))`, with 1-based state ids in `1..numStates`, arbitrary
 * 64-bit integer transition symbols, initial state [q0], and accepting states [accepting].
 *
 * Unlike [Regular], storage is proportional to the written transitions rather than the product of
 * states and distinct symbols, and original sequence variables are constrained directly without
 * symbol-index channels. Budgeted presolve may lower small dense automata onto [Regular].
 */
class SparseRegular private constructor(
    /** Input symbol sequence variable ids. */
    val seq: IntArray,
    /** Number of DFA states (`1..numStates`). */
    val numStates: Int,
    /** 1-based source state id for each transition. */
    val srcStates: IntArray,
    /** 64-bit integer symbol label for each transition. */
    val symbols: LongArray,
    /** 1-based destination state id for each transition. */
    val dstStates: IntArray,
    /** Initial state id (`1..numStates`). */
    val q0: Int,
    /** Accepting state ids (`1..numStates`). */
    val accepting: IntArray,
    validated: Boolean,
) : Factor {

    /** Construct a deterministic sparse automaton constraint over [seq]. */
    constructor(
        seq: IntArray,
        numStates: Int,
        srcStates: IntArray,
        symbols: LongArray,
        dstStates: IntArray,
        q0: Int,
        accepting: IntArray,
    ) : this(seq, numStates, srcStates, symbols, dstStates, q0, accepting, validated = false)

    init {
        require(seq.isNotEmpty()) { "sparseRegular: empty seq" }
        require(numStates >= 1) { "sparseRegular: numStates must be >= 1, got $numStates" }
        require(srcStates.size == symbols.size && symbols.size == dstStates.size) {
            "sparseRegular: transition arrays must have equal length"
        }
        require(srcStates.isNotEmpty()) { "sparseRegular: at least one transition required" }
        require(q0 in 1..numStates) { "sparseRegular: q0 ($q0) out of [1, $numStates]" }
        if (!validated) {
            for (i in srcStates.indices) {
                require(srcStates[i] in 1..numStates) { "sparseRegular: srcStates($i) out of [1, $numStates]" }
                require(dstStates[i] in 1..numStates) { "sparseRegular: dstStates($i) out of [1, $numStates]" }
            }
            for (i in accepting.indices) {
                require(accepting[i] in 1..numStates) { "sparseRegular: accepting($i) out of [1, $numStates]" }
            }
            val order = argsortBy(srcStates.size) { a, b ->
                val cmpSrc = srcStates[a].compareTo(srcStates[b])
                if (cmpSrc != 0) cmpSrc else symbols[a].compareTo(symbols[b])
            }
            for (i in 1 until order.size) {
                val prev = order[i - 1]
                val cur = order[i]
                require(
                    srcStates[prev] != srcStates[cur] ||
                        symbols[prev] != symbols[cur] ||
                        dstStates[prev] == dstStates[cur],
                ) {
                    "sparseRegular: nondeterministic transition (${srcStates[cur]}, ${symbols[cur]})"
                }
            }
        }
    }

    override fun remap(mapping: VarRemap): Factor =
        SparseRegular(mapping.ints(seq), numStates, srcStates, symbols, dstStates, q0, accepting, validated = true)

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.SPARSE_REGULAR, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.SPARSE_REGULAR, mapping, ::buildKey)

    private fun buildKey(sink: KeySink) {
        sink.int(numStates)
        sink.int(q0)
        sink.constInts(accepting)
        val order = argsortBy(srcStates.size) { a, b ->
            val cmpSrc = srcStates[a].compareTo(srcStates[b])
            if (cmpSrc != 0) {
                cmpSrc
            } else {
                val cmpSym = symbols[a].compareTo(symbols[b])
                if (cmpSym != 0) cmpSym else dstStates[a].compareTo(dstStates[b])
            }
        }
        sink.int(order.size)
        for (k in order) {
            sink.int(srcStates[k])
            sink.long(symbols[k])
            sink.int(dstStates[k])
        }
        sink.intVars(seq)
    }

    override fun remapValues(valueMap: (Long) -> Long): Factor? {
        val mapped = LongArray(symbols.size) { valueMap(symbols[it]) }
        val order = argsortBy(mapped.size) { a, b ->
            val cmpSrc = srcStates[a].compareTo(srcStates[b])
            if (cmpSrc != 0) cmpSrc else mapped[a].compareTo(mapped[b])
        }
        for (i in 1 until order.size) {
            val prev = order[i - 1]
            val cur = order[i]
            if (srcStates[prev] == srcStates[cur] &&
                mapped[prev] == mapped[cur] &&
                dstStates[prev] != dstStates[cur]
            ) {
                return null
            }
        }
        return SparseRegular(seq, numStates, srcStates, mapped, dstStates, q0, accepting)
    }

    override val variables: VarList = SpanIntVars(seq)
}
