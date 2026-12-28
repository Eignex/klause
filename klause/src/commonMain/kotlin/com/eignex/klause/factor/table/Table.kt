package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.OrderedKeySink
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StreamingKeySink
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.addExactOrNull

/**
 * The values of [xs] equal one row of [tuples], stored row-major: `tuples(i, j)` is at `tuples(i * arity + j)`.
 *
 * Propagation is STR2 simple tabular reduction: each `xs(j)` is tightened to the column values of the rows
 * whose every cell is still domain-feasible.
 */
class Table private constructor(
    /** The variable ids forming each candidate tuple. */
    val xs: IntArray,
    /** Allowed tuples, row-major; length is a multiple of `xs.size`. */
    val tuples: LongArray,
    /** Per-cell upper bound for a short-support table: a cell accepts `[tuples(cell), hi(cell)]`, and a `*`
     *  wildcard is `[Long.MIN_VALUE, Long.MAX_VALUE]`. `null` for a ground table. */
    val hi: LongArray?,
    cachedTupleKey: LongArray?,
) : Factor {

    constructor(xs: IntArray, tuples: LongArray) : this(xs, tuples, null, null)

    constructor(xs: IntArray, tuples: LongArray, hi: LongArray?) : this(xs, tuples, hi, null)

    /** Number of variables per tuple. */
    val arity: Int = xs.size

    /** Number of tuples. */
    val numTuples: Int

    init {
        require(xs.isNotEmpty()) { "table: empty xs" }
        require(tuples.size % arity == 0) { "table: tuples length must be a multiple of xs.size" }
        numTuples = tuples.size / arity
        require(numTuples > 0) { "table: at least one tuple required" }
        require(hi == null || hi.size == tuples.size) { "table: hi bounds must align with tuples" }
    }

    // Invariant under a variable remap, so it is carried across remaps, keeping the row sort out of symmetry
    // refinement's per-round hot path.
    private var cachedTupleKey: LongArray? = cachedTupleKey

    private fun tupleKey(): LongArray = cachedTupleKey ?: sortedTupleKey(arity, tuples, hi).also { cachedTupleKey = it }

    // Carries the tuple key forward only if already computed: forcing it would pay the O(tuples) row sort on
    // every remap, even when nothing reads the key.
    override fun remap(mapping: VarRemap): Factor = Table(
        mapping.ints(xs),
        tuples,
        hi,
        cachedTupleKey,
    )

    // Rows where `(v − offset)` is not divisible by scale can never match and drop; survivors store
    // `(v − offset) / scale`. Null when no row survives or a surviving inverse overflows Long.
    override fun substituteAffine(x: Int, scale: Int, offset: Int, replacement: Int): Factor? {
        if (!canSubstituteAffine(x, scale, offset, replacement)) return null
        val cols = xs.indices.filter { xs[it] == x }
        val newXs = IntArray(arity) { if (xs[it] == x) replacement else xs[it] }
        val newTuples = LongArray(tuples.size)
        var w = 0
        for (r in 0 until numTuples) {
            if (!invertsRow(r, cols, scale, offset)) continue
            for (c in 0 until arity) {
                val v = tuples[r * arity + c]
                newTuples[w++] = if (xs[c] == x) checkNotNull(inverseOrNull(v, scale, offset)) else v
            }
        }
        return Table(newXs, if (w == newTuples.size) newTuples else newTuples.copyOf(w))
    }

    // Allocation-free and early-exiting: the affine scan calls this per candidate, where a rewrite is O(tuples).
    override fun canSubstituteAffine(x: Int, scale: Int, offset: Int, replacement: Int): Boolean {
        // Interval and wildcard cells would need their bounds rewritten; not worth it on a rare path.
        if (hi != null || scale == 0 || x !in xs) return false
        val cols = xs.indices.filter { xs[it] == x }
        val rows = 0 until numTuples
        return if (scale == 1 || scale == -1) {
            rows.all { invertsRow(it, cols, scale, offset) }
        } else {
            rows.any { invertsRow(it, cols, scale, offset) }
        }
    }

    private fun invertsRow(row: Int, cols: List<Int>, scale: Int, offset: Int): Boolean =
        cols.all { c -> inverseOrNull(tuples[row * arity + c], scale, offset) != null }

    private fun inverseOrNull(v: Long, scale: Int, offset: Int): Long? =
        if (scale == 1 || scale == -1) unitInverseOrNull(v, scale, offset)
        else scaledInverseOrNull(v, scale.toLong(), offset.toLong())

    // Exact inverse `y` of `v = scale * y + offset` when `|scale| == 1`, or null if `y` overflows Long.
    private fun unitInverseOrNull(v: Long, scale: Int, offset: Int): Long? {
        val off = offset.toLong()
        return if (scale == 1) {
            addExactOrNull(v, -off)
        } else if (v == Long.MIN_VALUE) {
            if (off < 0L) off - v else null
        } else {
            addExactOrNull(off, -v)
        }
    }

    // For `|scale| >= 2`, `|v - offset| <= 2^63 + 2^31`, so any exact quotient `(v - offset) / scale` fits in Long.
    private fun scaledInverseOrNull(v: Long, scale: Long, offset: Long): Long? {
        val remDiff = (v % scale) - (offset % scale)
        if (remDiff % scale != 0L) return null
        return (v / scale) - (offset / scale) + (remDiff / scale)
    }

    private val keySize: Int get() = 1 + xs.size + tupleKey().size

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.TABLE, keySize, ::buildKey)

    internal fun writeStructuralKey(sink: StreamingKeySink) {
        sink.header(FactorKind.TABLE, keySize)
        buildKey(sink)
    }

    override fun remapStructuralHash(mapping: VarRemap): Int = hashRemappedKey(FactorKind.TABLE, mapping, ::buildKey)

    private fun buildKey(sink: OrderedKeySink) {
        sink.intVars(xs)
        sink.constWords(tupleKey())
    }

    override fun remapValues(valueMap: (Long) -> Long): Factor? =
        remapTupleValues(tuples, hi, valueMap) { lo, high -> Table(xs, lo, high) }

    override val variables: VarList = SpanIntVars(xs)

    // Keying cost is dominated by the flat tuple count, not the arity.
    override val structuralKeyWeight: Int get() = xs.size + tuples.size

    // Drops tuples with a cell outside its domain. A single survivor pins every variable; no survivor is left to
    // the propagator to refute. Short-support cells need the propagator's cell logic, so only ground tables.
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction =
        structuralReduce(domains, ExecutionControl.Never)

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    internal fun structuralReduce(domains: Array<IntDomain>, control: ExecutionControl): FactorReduction {
        if (hi != null) return Unchanged
        return ScanMeter(control).use { scan ->
            var survivors: LongArrayList? = null
            for (t in 0 until numTuples) {
                var alive = true
                var c = 0
                while (c < arity) {
                    if (tuples[t * arity + c] !in domains[xs[c]]) {
                        alive = false
                        break
                    }
                    c++
                }
                if (!scan.visit((c + if (alive) 0 else 1).toLong().coerceAtLeast(1L))) return@use Unchanged
                if (alive) {
                    survivors?.let { kept ->
                        for (k in 0 until arity) kept.add(tuples[t * arity + k])
                    }
                } else if (survivors == null) {
                    if (t > 0 && !scan.visit(t.toLong() * arity)) return@use Unchanged
                    survivors = LongArrayList(t * arity)
                    for (k in 0 until t * arity) survivors.add(tuples[k])
                }
            }
            val kept = survivors ?: return@use Unchanged
            val survivorCount = kept.size / arity
            when {
                survivorCount == 0 -> Unchanged

                survivorCount == 1 -> Rewrite(
                    List(arity) { c -> Linear(longArrayOf(1L), intArrayOf(xs[c]), LinearOp.EQ, kept[c]) },
                )

                else -> {
                    if (!scan.visit(kept.size.toLong())) return@use Unchanged
                    Rewrite(listOf(Table(xs, kept.toLongArray())))
                }
            }
        }
    }
}
