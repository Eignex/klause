package com.eignex.klause.factor.table

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.OrderedKeySink
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.arrays.argsortBy

/**
 * The values of [xs] must differ from every forbidden row of [tuples], stored row-major:
 * `tuples(i, j)` is at `tuples(i * arity + j)`.
 *
 * When [hi] is non-null, cell `(i, j)` forbids the inclusive interval `[tuples(cell), hi(cell)]`,
 * with `[Long.MIN_VALUE, Long.MAX_VALUE]` denoting a wildcard `*`. Unlike complementing a negative
 * table at parse time, this factor stays linear in the written conflict tuples; budgeted presolve may
 * complement small closed tables into a positive [Table] for full STR2 propagation.
 */
class ConflictTable private constructor(
    /** The variable ids forming each candidate tuple. */
    val xs: IntArray,
    /** Forbidden tuple lower bounds, row-major; length is a multiple of `xs.size`. */
    val tuples: LongArray,
    /** Per-cell upper bounds for short-conflict tables, or `null` for ground tables. */
    val hi: LongArray?,
    cachedTupleKey: LongArray?,
) : Factor {

    /** Construct a ground forbidden-tuple table over [xs]. */
    constructor(xs: IntArray, tuples: LongArray) : this(xs, tuples, null, null)

    /** Construct a short-tuple forbidden table over [xs] with optional inclusive upper bounds [hi]. */
    constructor(xs: IntArray, tuples: LongArray, hi: LongArray?) : this(xs, tuples, hi, null)

    /** Number of variables per tuple. */
    val arity: Int = xs.size

    /** Number of forbidden tuples. */
    val numTuples: Int

    init {
        require(xs.isNotEmpty()) { "conflictTable: empty xs" }
        require(tuples.size % arity == 0) { "conflictTable: tuples length must be a multiple of xs.size" }
        numTuples = tuples.size / arity
        require(numTuples > 0) { "conflictTable: at least one tuple required" }
        require(hi == null || hi.size == tuples.size) { "conflictTable: hi bounds must align with tuples" }
        if (hi != null) {
            for (i in tuples.indices) {
                require(tuples[i] <= hi[i]) { "conflictTable: cell $i has lo ${tuples[i]} > hi ${hi[i]}" }
            }
        }
    }

    internal fun cellHi(row: Int, col: Int): Long = hi?.get(row * arity + col) ?: tuples[row * arity + col]

    private var cachedTupleKey: LongArray? = cachedTupleKey

    private fun tupleKey(): LongArray = cachedTupleKey ?: run {
        val order = argsortBy(numTuples) { r1, r2 ->
            var c = 0
            var d = 0
            while (c < arity && d == 0) {
                d = tuples[r1 * arity + c].compareTo(tuples[r2 * arity + c])
                if (d == 0 && hi != null) d = cellHi(r1, c).compareTo(cellHi(r2, c))
                c++
            }
            d
        }
        val perCell = if (hi == null) 1 else 2
        val words = LongArray(2 + numTuples * arity * perCell)
        words[0] = arity.toLong()
        words[1] = numTuples.toLong()
        var w = 2
        for (r in order) {
            val base = r * arity
            for (c in 0 until arity) {
                words[w++] = tuples[base + c]
                if (hi != null) words[w++] = cellHi(r, c)
            }
        }
        words
    }.also { cachedTupleKey = it }

    override fun remap(mapping: VarRemap): Factor = ConflictTable(
        mapping.ints(xs),
        tuples,
        hi,
        cachedTupleKey,
    )

    private val keySize: Int get() = 1 + xs.size + tupleKey().size

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.CONFLICT_TABLE, keySize, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.CONFLICT_TABLE, mapping, ::buildKey)

    private fun buildKey(sink: OrderedKeySink) {
        sink.intVars(xs)
        sink.constWords(tupleKey())
    }

    override fun remapValues(valueMap: (Long) -> Long): Factor? {
        val h = hi ?: return ConflictTable(xs, LongArray(tuples.size) { valueMap(tuples[it]) })
        for (i in tuples.indices) {
            val lo = tuples[i]
            val hiC = h[i]
            if (lo != hiC && !(lo == Long.MIN_VALUE && hiC == Long.MAX_VALUE)) return null
        }
        val newLo = LongArray(tuples.size) { i ->
            if (tuples[i] == Long.MIN_VALUE && h[i] == Long.MAX_VALUE) Long.MIN_VALUE else valueMap(tuples[i])
        }
        val newHi = LongArray(h.size) { i ->
            if (tuples[i] == Long.MIN_VALUE && h[i] == Long.MAX_VALUE) Long.MAX_VALUE else newLo[i]
        }
        return ConflictTable(xs, newLo, newHi)
    }

    override val variables: VarList = SpanIntVars(xs)
}
