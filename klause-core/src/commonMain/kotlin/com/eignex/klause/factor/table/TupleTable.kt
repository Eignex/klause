package com.eignex.klause.factor.table

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.OrderedKeySink

/** A table over [xs] whose written rows a [Table] allows and a [ConflictTable] forbids. */
sealed class TupleTable(
    name: String,
    /** The variable ids forming each candidate tuple. */
    val xs: IntArray,
    /** The written tuples, row-major; length is a multiple of `xs.size`. */
    val tuples: LongArray,
    /** Per-cell upper bound for a short table: a cell stands for `[tuples(cell), hi(cell)]`, and a `*`
     *  wildcard is `[Long.MIN_VALUE, Long.MAX_VALUE]`. `null` for a ground table. */
    val hi: LongArray?,
    cachedTupleKey: LongArray?,
) : Factor {

    /** Number of variables per tuple. */
    val arity: Int = xs.size

    /** Number of tuples. */
    val numTuples: Int

    init {
        require(xs.isNotEmpty()) { "$name: empty xs" }
        require(tuples.size % arity == 0) { "$name: tuples length must be a multiple of xs.size" }
        numTuples = tuples.size / arity
        require(numTuples > 0) { "$name: at least one tuple required" }
        require(hi == null || hi.size == tuples.size) { "$name: hi bounds must align with tuples" }
    }

    // Invariant under a variable remap, so a remap carries it forward, keeping the row sort out of symmetry
    // refinement's per-round hot path. Carried only if already computed: forcing it would pay the O(tuples) row sort
    // on every remap, even when nothing reads the key.
    internal var cachedTupleKey: LongArray? = cachedTupleKey
        private set

    internal abstract val keyKind: FactorKind

    private fun tupleKey(): LongArray = cachedTupleKey ?: sortedTupleKey(arity, tuples, hi).also { cachedTupleKey = it }

    @InternalKlauseApi
    val keySize: Int get() = 1 + xs.size + tupleKey().size

    override fun structuralKey(): StructuralKey = materializeKey(keyKind, keySize, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(keyKind, mapping, ::buildKey)

    internal fun buildKey(sink: OrderedKeySink) {
        sink.intVars(xs)
        sink.constWords(tupleKey())
    }

    override val variables: VarList = SpanIntVars(xs)

    // Keying cost is dominated by the flat tuple count, not the arity.
    override val structuralKeyWeight: Int get() = xs.size + tuples.size
}
